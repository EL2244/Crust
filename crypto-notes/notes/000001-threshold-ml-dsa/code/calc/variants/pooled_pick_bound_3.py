"""The lack of the pooled pick under the plain rule, bounded for all keys and all spectra of cheaters: 87, 17 of 25.

Run: python3 pooled_pick_bound_3.py   (about fifteen minutes on two cores)
Controls: at nine tenths of the line the part of high must rise by five bits or more, and the line must be longer than the first of the two models of _pooled_pick.py asks with no ranking."""
from _pooled_bound import run

if __name__ == "__main__":
    run((("87, 17 of 25", 60, 17, 9, 0.090, 32, 2.9, 79),))      # name, tau, T, N - T + 1, v, K, L, R
