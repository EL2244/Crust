"""The lack of the pooled pick under the plain rule, bounded for all keys and all spectra of cheaters: 65, 7 of 10; 65, 17 of 17.

Run: python3 pooled_pick_bound_1.py   (about fifteen minutes on two cores)
Controls: at nine tenths of the line the part of high must rise by five bits or more, and the line must be longer than the first of the two models of _pooled_pick.py asks with no ranking."""
from _pooled_bound import run

if __name__ == "__main__":
    run((("65, 7 of 10", 49, 7, 4, 0.052, 16, 2.25, 38), ("65, 17 of 17", 49, 17, 1, 0.141, 32, 2.9, 125),))      # name, tau, T, N - T + 1, v, K, L, R
