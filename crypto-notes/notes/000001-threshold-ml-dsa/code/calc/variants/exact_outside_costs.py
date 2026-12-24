"""Costs of the exact signer run by outside servers (proofs/exact-outside.md): bytes and rounds per signature.

Run:  python3 exact_outside_costs.py              (under a minute)
The servers' counts are those of exact_seeds_costs.py, and on slots of exact_slots_costs.py. An ask takes the place of the round of approval, and Top goes by panels where the online set is fixed.
"""
import sys
from math import comb

import exact_seeds_costs as XC
import exact_slots_costs as XS

check, a = XC.check, XC.wave(1)[0]
ASK = lambda r, n: 64 * r + 32 + 64 + 64 + -(-n // 8) + 32      # batches, ticket, mu, digest, the set of signers, the sum of MACs


def servers(M, f, T=None, slots=1, k=1, r=2, n=25):
    T = T or M
    fixed = T == M
    x = XC.row(M, f, T, slots, k=k, approve=fixed) if slots == 1 else XS.Row(M, f, slots, T).later(k, approve=fixed)      # with an approval, Top goes by panels or packed, in one more round
    return dict(up=x["up"] - 0.032 * (T - 1) * fixed, down=x["down"] - 0.032 * fixed + ASK(r, n) / 1e3, post=x["post"] - 0.032 * (T - 1) * fixed, rounds=x["rounds"] + (not fixed), secs=x["secs"], ahead=x["ahead"])


if __name__ == "__main__":
    print("Controls")
    check("three holders who all send Top take %.0f kB in %.1f rounds (printed 146 and 33.5)" % (XC.row(3, 1)["up"], XC.row(3, 1)["rounds"]), round(XC.row(3, 1)["up"]) == 146 and round(XC.row(3, 1)["rounds"], 1) == 33.5)
    x = XC.row(4, 1, slots=2, approve=True)
    check("four on two slots take %.0f kB in %.1f rounds (printed 77 and 22.7), and not 146" % (x["up"], x["rounds"]), round(x["up"]) == 77 and round(x["rounds"], 1) == 22.7)
    gain = XC.row(3, 1)["up"] - servers(3, 1)["up"]
    check("panels of two save a third of 768 bytes in %.2f attempts: %.2f kB" % (a, gain), abs(gain - a * 0.256) < 1e-9)

    print("\nservers, corrupt, online, slots | kB sent; received | of it after the message | rounds with the approval | eight at once | rounds of a batch | core-seconds | a signer sends, bytes; once for channels, kB")
    for M, f, T, s in ((3, 1, 3, 1), (4, 1, 3, 1), (4, 1, 4, 1), (5, 2, 5, 1), (7, 2, 7, 1), (9, 4, 9, 1), (13, 4, 13, 1), (17, 8, 17, 1), (25, 8, 17, 1), (25, 8, 25, 1), (4, 1, 3, 2), (4, 1, 4, 2), (7, 2, 7, 3), (13, 4, 13, 5), (25, 8, 17, 9), (25, 8, 25, 9)):
        x, y = servers(M, f, T, s), servers(M, f, T, s, 8)
        print((M, f, T, s), "%.0f; %.0f | %.1f | %.1f | %.0f in %.1f | %d | %.2g | %d; %.1f" % (x["up"], x["down"], x["post"], x["rounds"], y["up"], y["rounds"], x["ahead"], x["secs"], 32 * M, M * (64 + 1568 + 32) / 1e3))

    miss = 1 - 1 / a
    print("\nan ask on one batch of 32 runs out before its signature with chance %.3f, in the mean over a stream of signatures, and an ask on two with chance under %.4f" % (miss * a / 32, miss ** 32))
    short = lambda k, r: sum(comb(n, x) * (1 - miss) ** x * miss ** (n - x) * (k - x) / k for n in range(32 * r - 31, 32 * r + 1) for x in range(k)) / 32
    print("share of asks that run out with 1, 4, 8 and 12 side by side, on two batches:", ["%.4f" % short(k, 2) for k in (1, 4, 8, 12)], "and on three:", ["%.4f" % short(k, 3) for k in (1, 4, 8, 12)])
    upto = lambda n, k: sum(comb(n, x) * (1 - miss) ** x * miss ** (n - x) for x in range(min(n, k) + 1))      # at most k signatures in n attempts
    print("an ask on two batches is lost if 1, 3, 5 or 8 signatures pass before it is taken, with ledgers dropped at once:", ["%.2f" % (sum(upto(n - 1, k - 1) for n in range(1, 33)) / 32) for k in (1, 3, 5, 8)], "and kept:", ["%.3f" % (sum(upto(n + 32, k) for n in range(1, 33)) / 32) for k in (1, 3, 5, 8)])
    print("two batches of 32 with all parts new, MB sent, and key generation, kB:", {(M, f): "%.1f; %.0f" % (XC.filling(M, f, 1) / 500, XC.keygen(M, f, 1)[0]) for M, f in ((3, 1), (4, 1), (5, 2), (7, 2), (13, 4), (17, 8), (25, 8))})
    print("a server receives %d bytes for an ask among 25 signers, %d more with 17 MACs apart, and %.1f kB more with 17 signatures" % (ASK(2, 25), 32 * 16, (17 * 3309 - 32) / 1e3))
    print("a signer receives %d bytes beside the message, and at enrolment among 3 and 25 servers %.1f and %.1f kB, or %.0f and %.0f with signatures" % (64 + 128 + 32, *[(64 + 1952 + e * n) / 1e3 for e in (32, 3309) for n in (3, 25)]))
    sys.exit(1 if XC.bad else 0)
