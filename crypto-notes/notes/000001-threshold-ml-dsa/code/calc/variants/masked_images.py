"""The all-live signer and Rime on a ramp with masked commitments and a centred row (ideas/test-split/masked-images.md).

Run:  python3 masked_images.py

The model of attempts is that of _ramp.py. Each row of sections 2 and 3 is priced at the B and slope of a table that
local_cores_tables.py judges, and these tables lose 0.9 to 1.3 bits. Masks add an offer of 64 bytes to a session, and one round before the
message. Sessions are the cheapest within 4.7, 7, 9.7 and 16 rounds after the message, and some hold fewer attempts than the
signers' proofs count. The last entry is a session with 2K + 3 > N, or with K > T on the ramp. Section 4 takes a fall of the slope with the count of honest signers that is fitted.
"""
import sys
from math import log

from _all_live import FIT, PRINTED
from _local_tables import TABLES
from _ramp import price, session, within
from _ramp_rows import ATTEMPTS, CENTRED_ATTEMPTS

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def line(name, row, masked=False, least=12):
    print("   %s: %.1f attempts, B %.4f, gamma %.3f, %d bits, fit %.2f |" % (name, row[0], row[1], row[4], row[2], row[3]),
          "; ".join("%.0f kB in %.1f (K %d)" % within(row, r, 64 * masked) for r in (4.7, 7, 9.7, 16)), "| K %d: %.0f kB in %.1f" % (least, *session(row[0], row[2], row[3], least, 64 * masked)))


RAMP = dict(N=25, T=17, energy=0.1394, one_piece=False)      # the energy of a rest, from rime_wider_ramp.py
print("1. Controls")
a, b = price(**RAMP, slope=4.9375), price(**RAMP, slope=4.9375, centred=True)
check("the ramp at its printed slope takes %.1f attempts, and %.1f with a centred row (%.1f and %.1f in rime_wider_costs.out, the first at the B of its table)" % (a[0], b[0], ATTEMPTS[17], CENTRED_ATTEMPTS[17]),
      abs(a[0] - ATTEMPTS[17]) < 0.3 and abs(b[0] - CENTRED_ATTEMPTS[17]) < 0.3)
tries, sent, rounds = PRINTED["narrow", 17]
check(f"the count of a session returns {sent:,} kB and {rounds} rounds at {tries} attempts", [round(x, 2 * i) for i, x in enumerate(session(tries, 11, FIT["narrow", 17], 374))] == [sent, rounds])
a, b = price(25, 25, 1 / 9, 4.8125), price(25, 25, 1 / 9, 4.8125, key=(7.15, 1.452))
check("the all-live signer at 16 corrupt takes %.0f attempts on the ramp's key and %.0f on its own, which is within 5%% of the printed %.0f" % (a[0], b[0], tries), abs(b[0] / tries - 1) < 0.05)
check("control: on the ramp's key the model misses the printed row by more than 15%", a[0] < tries * 0.85)
row = lambda name, share, centred, **k: price(slope=TABLES[name]["slope"], table=TABLES[name]["B"], share=share, centred=centred, **k)
print("\n2. All 25 sign, 12 corrupt, on the ramp's key")
for name, share, centred in (("all-live", 1, False), ("all-live, masked", 13, False), ("all-live, centred", 1, True), ("all-live, both", 13, True)):
    line(name, row(name, share, centred, N=25, T=25, energy=1 / 13), share > 1)
for slope, note in ((4.5, "a table that loses 1.3 bits"), (4.59, "a fitted slope"), (4.9375, "the table for nine")):
    line(f"no masks, slope {slope}, {note}", price(25, 25, 1 / 13, slope))
    line("   centred", price(25, 25, 1 / 13, slope, True))
for key, note in (((7.15, 1.452), "the all-live signer's own key"), ((6.83, 1.361), "a key near 181 bits")):
    for share, centred, slope in ((1, False, 4.5625), (13, False, 4.625), (13, True, 4.5625)):
        line(f"{note}, {'masked' if share > 1 else 'plain'}{', centred' if centred else ''}", price(25, 25, 1 / 13, slope, centred, share, key), share > 1)
print("   16 corrupt")
for key in ((7.04, 1.403), (7.15, 1.452)):
    line(f"widths {key}, slope 4.8125", price(25, 25, 1 / 9, 4.8125, key=key))
    line("   masked, slope 4.9375", price(25, 25, 1 / 9, 4.9375, share=9, key=key), True)
print("\n3. A ramp, 17 of 25, 8 corrupt")
for name, share, centred in (("ramp", 1, False), ("ramp, masked", 9, False), ("ramp, centred", 1, True), ("ramp, both", 9, True)):
    line(name, row(name, share, centred, **RAMP), share > 1, 18)
line("printed slope 4.9375", price(**RAMP, slope=4.9375), least=18)
line("   centred", price(**RAMP, slope=4.9375, centred=True), least=18)
line("a key near 181 bits, masked and centred", price(**RAMP, slope=4.9375, centred=True, share=9, key=(6.83, 1.361)), True, 18)
print("\n4. All sign, fewer than half corrupt")
for N in (29, 33, 37, 41):
    h = N - N // 2
    line(f"{N} parties, masked", price(N, N, 1 / h, 4.625 - 0.55 * log(h / 13), share=h), True, N // 2)
    line("   and centred", price(N, N, 1 / h, 4.5625 - 0.55 * log(h / 13), True, h), True, N // 2)
print("\n5. MB of hash output for masks (15,360 bytes for each peer and attempt) and kB of handles received (64 bytes for each signer and session), within 4.7, 9.7 and 16 rounds")
for name, T, x in (("25 sign, 12 corrupt", 25, row("all-live, masked", 13, False, N=25, T=25, energy=1 / 13)), ("25 sign, 16 corrupt", 25, price(25, 25, 1 / 9, 4.9375, share=9)), ("ramp", 17, row("ramp, masked", 9, False, **RAMP))):
    runs = [(K, r / (3 - (1 - 1 / (x[0] * x[3])) ** K)) for _, r, K in (within(x, r, 64) for r in (4.7, 9.7, 16))]      # attempts of a session, and sessions
    print(f"   {name}:", "; ".join("%.0f MB, %.1f kB" % (n * K * (T - 1) * 15360 / 1e6, n * T * 64 / 1e3) for K, n in runs))
sys.exit(1 if bad else 0)
