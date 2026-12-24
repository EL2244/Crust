#!/usr/bin/env python3
"""Two details of the Tripwire's rule (Appendix B): a trigger that is too loose, and the notice that a delay gives."""

import sys
from hashlib import sha256
from itertools import count, product

sys.path[:0] = ["../schnorr"]
from schnorr import G, N, P521, tagged_hash

# A key made by hashing to an x coordinate.
for i in count():
    wide = b"".join(tagged_hash(f"example/{j}", bytes([i])) for j in range(3))
    if H := P521.lift(int.from_bytes(wide) % 2**521, 0):
        break


def ecdsa_verify(key, digest, r, s):
    if not (0 < r < N and 0 < s < N):
        return False
    point = P521.add(P521.mul(digest * pow(s, -1, N), G), P521.mul(r * pow(s, -1, N), key))
    return point is not None and point[0] % N == r


for u, v in (2, 3), (0, 3):
    r = P521.add(P521.mul(u, G), P521.mul(v, H))[0] % N
    s = r * pow(v, -1, N) % N
    digest = u * s % N
    assert ecdsa_verify(H, digest, r, s) and (digest == 0) == (u == 0)
    assert not ecdsa_verify(H, digest, r, s + N)
    assert not ecdsa_verify(H, int.from_bytes(sha256(digest.to_bytes(66)).digest()), r, s)
print("ECDSA under the hashed key passes on a digest that the spender chose, and fails once the verifier hashes it.")


def lateness(D, r, m, delta, stale_blocks_hold_it=True, replace=False, mined_late=True, t=50):
    """The most blocks by which a spend can land after its usual bound, when the final chain fires at t.

    At height n the party's chain may have left the final one up to r blocks back. Past that fork it may
    show no firing or another one, and it may show the spend as mined. The party uses the PQC leaf once its
    chain has fired. It sends an ECC spend again once its chain lacks it and says that such spends are no
    longer relayed, which works only once nodes have dropped the ECC version. With replace, it may do so as
    soon as its chain has fired. With mined_late, a block may hold the spend for as long as it is valid.
    """
    last = t + D - m - 1  # the last height up to which ECC spends are relayed and confirm
    held = D - 1 if mined_late else D - m - 1  # blocks after the firing that may hold them

    def views(n):
        """Pairs of the last height shared with the final chain, and the firing seen."""
        for fork in range(n - r, n + 1):
            for seen in [t] if t <= fork else [None, *range(fork + 1, n + 1)]:
                yield fork, seen

    def sends_again(n, sent, fork, seen):
        if seen is None or (not replace and n < seen + D - m - 1):
            return False
        return not (stale_blocks_hold_it and max(fork, sent) < min(n, seen + held))

    worst = 0
    for sent in range(t - 2 * delta - r, t + D + r + 1):
        if all(seen is not None for _, seen in views(sent)) or sent + delta <= last:
            continue
        again = next(n for n in count(sent) if all(sends_again(n, sent, *view) for view in views(n)))
        worst = max(worst, again - sent)
    return worst


cases = 0
for D, r, delta in product(range(1, 16), range(6), range(1, 8)):
    for m in range(D):
        late = lateness(D, r, m, delta)
        assert (late == 0) == (D - r - m >= delta), (D, r, m, delta)
        for worst, most in (late, delta + r - 1 + (r and m)), (lateness(D, r, m, delta, mined_late=False), delta + r - 1):
            assert worst <= most and (worst == (late and most) or delta == 1), (D, r, m, delta)
        summed = late and r + delta - (D - m)
        assert lateness(D, r, m, delta, False, True) == summed or delta == 1, (D, r, m, delta)
        assert lateness(D, r, m, delta, True, True) == (late if r else summed), (D, r, m, delta)
        cases += 1
print(f"\nIn all {cases} cases, no spend is late exactly when D - r - m >= delta.")
print("Otherwise the worst lateness is at most delta + r + m - 1, and equal to it if delta >= 2 and r >= 1.")
print("If r = 0, or no block holds an ECC spend once relay has stopped, delta + r - 1 takes its place.")
print(
    "If PQC witnesses replace ECC ones, it is delta + r + m - 1 again for r >= 1. It is r + delta - (D - m) if no replaced block holds the spend and delta >= 2."
)

assert lateness(7, 5, 0, 3, stale_blocks_hold_it=False) == 2
print("Control: if no replaced block could hold the spend, D = 7, r = 5, m = 0, delta = 3 would need 2 blocks, not 7.")

print("\nBlocks to spare that a contract needs, for r = 5 and delta = 3")
print(f"{'D':>4}{'m = 0':>8}{'m = 2':>8}{'m = D - 1':>11}")
for D in 1, 3, 7, 8, 9, 10:
    cells = [lateness(D, 5, m, 3) if m < D else "" for m in (0, 2, D - 1)]
    print(f"{D:4}{cells[0]:8}{cells[1]:8}{cells[2]:11}")
