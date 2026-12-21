from fractions import Fraction
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


limit = 2707
eligible = [n for n in range(7, limit + 1, 3) if prime(n)]
assert len(eligible) == 192 and eligible[-1] == limit
factors = [Fraction(p * p + p + 1, p * p) for p in eligible]
bound = prod(factors[:-1])
assert bound < 2 < bound * factors[-1]
print("191st prime:", eligible[-2])
print("192nd prime:", eligible[-1])
print("191-factor bound below 2:", bound < 2)
print("192-factor bound above 2:", bound * factors[-1] > 2)
