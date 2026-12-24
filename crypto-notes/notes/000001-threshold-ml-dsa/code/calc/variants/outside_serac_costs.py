"""Serac for outside signers (proofs/outside-serac.md): bytes, rounds and work per signature.

Run:  python3 outside_serac_costs.py

A helper's bytes are the mean over helpers, whose roles turn inside one pool. Batches are counted as for Serac, top bits as for helpers
on cores. The search takes the least sum of a helper's bytes and twice a signer's. With the hand-off and the locks of the sketched form
the same counts must return the figures printed for it. Rounds are those after the message, with batches of attempts, nonces and kits
made ahead. The servers of part 4 take the count of moulin_cores_costs.py, with 256 kits a batch and rounds after the approval. Work is a count at the rates of that script,
whose section 7 shows that Serac's stored runs took about half of such a count or less for a signature.
"""
import contextlib
import copy
import io
import sys
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
from _local_cores import hints

HERE, Q, P, bad = Path(__file__).resolve().parent, CO.Q, 330 * 2 ** 17 * CO.Q + 1, []
OJ = {"__file__": str(HERE / "seed_outside_costs.py"), "__name__": "outside"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_outside_costs.py").read_text().split('print("1. Cores')[0], OJ)
SC, SV, Slots, seeds, Seeds = OJ["SC"], OJ["SV"], OJ["Slots"], OJ["seeds"], OJ["SE"]["Cores"]
SV["PLAN"].update({(3, 1): ((23,), 0), (17, 1): ((23,), 0)})
LOW, RESP, F, K, R1 = 4416, 3680, 11 * 23 / 8, 33, 49 / 8      # six and five polynomials; an element of F, of K, and a residue modulo P


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def price(e, T, stages, blocks, ahead=0, early=0, size=128, nonces=36, kits=128, tops=("binary", "ring"), form="tokens", start=None, only=None, v=RESP, blind=4, fixed=False, packed=True, shared=False):
    """form: tokens (the file), sketch (the sketched form, with its own hand-off and locks), direct (a blind for each maker and no round Open). start: first or fill."""
    h, M, key, out, n = e.f, e.M, SC["STOCK"], [], e.f + 1
    one, two, old, slots = *((1, 1) if fixed else (n / M, (2 * h + 1) / M)), form == "sketch", round(1 / e.show)
    wide, wires, prods = (1 / (M - h), (h + slots) / slots / M, (2 * h + slots) / slots / M) if packed else (n / M, n / M, (2 * h + 1) / M)      # rows for one value, in the mean over helpers
    for top in ("binary",) if old else tops:
        for b in (17, 18, 19):
            m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
            for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
                for pre, low, masks in e.digits(r2):
                    core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                    joint = comb(M, h) * 255 / 12 / 256 if top == "ring" else 0
                    spread, lost = sqrt(n * 1200 ** 2 + CO.noise(n, r, r2) ** 2 + joint), core["cut"] + 16
                    window, hint = (1 - (32 * 196 + lost) / Q) ** 1536, hints(round(spread, -2), round(196 + lost / 32, -1))[0]
                    bits, miss, wrong = SV["coarse"](T, round(1 - window ** (1 / 1536), 6), *SV["PLAN"][T, stages])
                    alive, ran, last = 1.0, 0.0, 1.0
                    for _ in range(blocks):
                        ran, last, alive = ran + alive, alive, alive * (1 - miss) ** (1536 / blocks)
                    for k in key["scales"]:
                        profile = (top, b, r, r2, pre, low, k)
                        if only and profile != only:
                            continue
                        step = k * Q / 2 ** 17
                        sigma, B, circle = sqrt(step ** 2 * (9 + n * SC["SD2"]) + n * 32 * 1183 ** 2), key["nu"] / (3 * step), 2 ** 17 / (9 * step)
                        test, fit = exp(-SC["LEVEL"] * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                        a = 1 / (0.985 * window * (1 - wrong) ** 1536 * test * fit)
                        goes, calls, tries = a * 0.985 * alive, 1 / (test * fit), (a + ahead) / (1 - n * 1536 / Q)
                        opened, no = a * 0.985 * ran / blocks, SC["nonce"](e, 17)
                        masked = a * 0.985 * last if early else goes
                        cores, per, made, used, nb, kb, count = opened + tries - a - ahead, tries / size, calls, masked * (8 / 7 if old else 1), nonces, kits, size
                        if start == "fill":
                            tries = cores = size      # nonces and kits fill whole rows of slots
                            made, per, used = ceil(size / slots) * slots, 1, ceil(kits / slots) * slots
                            kb, nb = used, made / ceil(made / nb)      # a whole number of batches of nonces
                        if start == "first":      # six attempts on new cores and nonces, and four kits; nonces and kits fill whole rows of slots
                            tries = cores = count = 6
                            made = nb = ceil(6 / slots) * slots
                            per, used = 1, ceil(4 / slots) * slots
                            kb = used
                        fx = e.batch(1536 * (core["rows"] * cores + att["rows"] * tries) / per, 1536 * core["leaves"] * cores / per, (top == "ring") * 1536 * (3 * cores + tries) / per)
                        stock, pool = SC["batch"](e, 1280 * no["rows"] * nb, 17, 1280 * (6 * nb + 1)), SC["batch"](e, SC["KIT"]["gates"] * kb, 41, 41 * kb)
                        kit, f = (SC["KIT"]["gates"] + SC["KIT"]["lifts"]) / 8, copy.copy(e)
                        f.T = M
                        up, down, secs = f.total([(core, cores, 1536), (dict(att, signer=r * one), tries, 1536), (no, made, 1280)], 0, fx, per)
                        up += (made / nb * stock["sent"] + used * (kit * e.show * e.win / M + pool["sent"] / kb)) / 1e3
                        down += (made / nb * stock["down"] + used * (kit + pool["down"] / kb)) / 1e3
                        batches, seed = per + made / nb + used / kb, 32 * n
                        staged = opened * 192 * bits + goes * 192 * (23 - bits) + masked * 7
                        if old:
                            drawn = 70 * (T + 1)
                            hand = one * (cores * LOW + tries * (768 + RESP) + made * 1568 + used * (7 + 70 * (T + 1) + 784 / kb)) \
                                + two * (tries * T * SV["PAIR"] + made * 256 * 37 + used * (64 * 33 + 37 + 70 * T + 130 * 37 / kb)) + per * (64 + 32 * T) * 3
                            sent = tries * (seed + (64 + 32 * M) * 2 / size) + staged + calls * (70 + T * (70 + SV["PAIR"]) + seed)
                            got = tries * (105 + 768 + 64) + opened * 192 * (stages - 1) + calls * (LOW + 1920 + 200)
                        else:
                            if form == "direct":      # maker i has its own keys K_i, lambda_i in six residues and lambda'_i, so products are handed for each maker
                                drawn, kit1, kit2, non2, att2, locks = 0, R1, n * (6 * R1 + 64 * K), n * 256 * 6 * R1, n * F, n * (F + 6 * R1 + K)
                            else:
                                drawn = F + blind * R1 + K + n * (F + 2 * blind * R1 + K)
                                kit1, kit2, non2, att2, locks = R1 + drawn, blind * R1 + 64 * K + n * (F + 6 * R1 + K), 256 * blind * R1, F, F + blind * R1 + K + n * (F + 6 * R1 + K)
                            hand = cores * LOW * wide * (not shared) + one * tries * (768 + 64 + v + n * K) + wires * (made * 256 * R1 + used * kit1 * (not shared)) + two * tries * att2 + prods * (made * non2 + used * kit2) + batches * 32 * T
                            down += batches * (64 + 32) * T / 1e3
                            sent = tries * seed + batches * (64 + 32 * M) + staged + calls * locks
                            got = tries * (105 + 768 * (1 + (top == "binary")) + 96 * n) + batches * (32 + 64 * (M + T) + 600) + opened * 192 * (stages - 1) + calls * (LOW + 7 + F + blind * R1 + K)
                        secs += (used * (SC["KIT"]["gates"] + SC["KIT"]["drawn"] + 8 * drawn) * e.keys + made / nb * stock["stream"] + used / kb * pool["stream"] + (not old) * (80 * T * hand + packed * cores * 1536 * 23 * e.keys)) / CO.AES
                        rounds = (1 + 0.015 * a if ahead else a) + opened * blocks * stages + (0 if early and stages == 1 else goes) + (1 if form == "direct" else 2) * calls
                        out.append(dict(up=up + hand / 1e3, sent=sent / 1e3, rounds=rounds, down=down, secs=secs, got=got / 1e3, hand=hand / 1e3, a=a, cores=cores, calls=calls, kits=masked,
                                        profile=profile))
    return min(out, key=lambda x: x["up"] + 2 * x["sent"])


ENG = [("3; 1, seeds", seeds(3, 1), 36), ("4; 1, two slots", Slots(4, 1, 2, 2), 36), ("5; 2, seeds", seeds(5, 2), 36), ("7; 2, three slots", Slots(7, 2, 3, 3), 36), ("10; 3, four slots", Slots(10, 3, 4, 4), 36),
       ("13; 4, five slots", Slots(13, 4, 5, 5), 35), ("13; 6, seeds", seeds(13, 6), 36), ("17; 8, seeds", seeds(17, 8), 36), ("25; 8, nine slots", Slots(25, 8, 9, 9), 36), ("25; 12, seeds", seeds(25, 12), 36)]
FOUR = [ENG[i] for i in (0, 1, 5, 8)]
four = lambda *a, **k: [price(e, 17, *a, **dict(dict(nonces=n), **k)) for _, e, n in FOUR]
print("1. Controls")
x = four(2, 1, form="sketch")
check("the sketched form returns: helpers %s are 108, 67, 53 and 47 kB, signers %s are 11.2, 11.2, 12.0 and 13.0" % ([round(y["up"]) for y in x], ["%.1f" % y["sent"] for y in x]),
      [round(y["up"]) for y in x] == [108, 67, 53, 47] and ["%.1f" % y["sent"] for y in x] == ["11.2", "11.2", "12.0", "13.0"])
check("control: with the rows of V dropped a helper's figure moves by over 3 kB", all(y["up"] - z["up"] > 3 for y, z in zip(four(2, 1), four(2, 1, v=0))))
print("2. Schedules: helper sent/received, of it the hand-off, core-seconds; signer sent at T = 3 and 17, received, rounds; attempts, cores, nonces, kits; top, b, r, r2, groups, k")
PLANS = (("whole, one ahead, Mask with it", dict(stages=1, blocks=1, ahead=1, early=1)), ("whole, one ahead", dict(stages=1, blocks=1, ahead=1)), ("two stages, one ahead", dict(stages=2, blocks=1, ahead=1)),
         ("two stages", dict(stages=2, blocks=1)), ("two stages, two blocks", dict(stages=2, blocks=2)), ("three stages, three blocks", dict(stages=3, blocks=3)))
for name, e, n in ENG:
    for plan, k in PLANS:
        x, y = price(e, 3, nonces=n, **k), price(e, 17, nonces=n, **k)
        print("  ", name, "|", plan, "| %.0f/%.0f, %.0f, %.2g s; %.1f, %.1f, %.0f, %.1f; %.2f, %.2f, %.2f, %.2f;" % (y["up"], y["down"], y["hand"], y["secs"], x["sent"], y["sent"], y["got"], y["rounds"], y["a"], y["cores"], y["calls"], y["kits"]),
              y["profile"], flush=True)
show = lambda xs: ["%.0f; %.1f, %.1f" % (x["up"], x["sent"], x["rounds"]) for x in xs]
base = four(2, 1)
print("3. Two stages, 17 signers, beside 3; 1, 4; 1, 13; 4 and 25; 8: helper; signer, rounds")
print("   the file:", show(base))
print("   bundles of one value:", show(four(2, 1, packed=False)))
print("   a blind of six residues:", show(four(2, 1, blind=6)))
print("   the binary top only:", show(four(2, 1, tops=("binary",))))
print("   batches of 32:", show([price(e, 17, 2, 1, size=32, nonces=nb, kits=kb) for (_, e, _), nb, kb in zip(FOUR, (10, 10, 10, 9), (32, 32, 35, 36))]))      # nonces and kits fill whole rows of slots
print("   one fixed set of makers, a member:", show(four(2, 1, fixed=True)))
print("   lever, a blind of three residues:", show(four(2, 1, blind=3)))
print("   lever, seeds that helpers share with each signer, so that drawn values need no row:", show(four(2, 1, shared=True)), "; keys at a signer", [comb(e.M, e.f) for _, e, _ in FOUR])
print("   lever, V on 20 bits under the binary top:", show(four(2, 1, tops=("binary",), v=3200)))
print("   lever, keys for each maker and no round Open:", show(four(2, 1, form="direct")))
for start in ("first", "fill"):
    print("  ", start, "batch, MB sent/received by a helper, core-minutes:", ["%.2f/%.2f, %.1f" % (z["up"] / 1e3, z["down"] / 1e3, z["secs"] / 60) for z in (price(e, 17, 2, 1, nonces=n, start=start, only=y["profile"]) for (_, e, n), y in zip(FOUR, base))])
wire, prod = RESP + 128 * R1 + 256 * F + 4 * R1 + K, 256 * F + 128 * 4 * R1
print("   enrolment of one list, kB: from each of h + 1 helpers %.1f, from each of 2h + 1 %.1f; mean" % (wire / 1e3, prod / 1e3), ["%.0f" % (((e.f + 1) * wire + (2 * e.f + 1) * prod) / e.M / 1e3) for _, e, _ in FOUR],
      "; streams that a signer expands for it, kB:", ["%.0f" % (((e.f + 1) * wire + (2 * e.f + 1) * prod) / 1e3) for _, e, _ in FOUR])
print("4. Servers that hold the key and run Serac on approvals, mean over servers: within 6.2, 8.2 and 13.5 rounds")
for name, e, n in (("3; 1", Seeds(3, 1, 3), 32), ("4; 1", Slots(4, 1, 3, 2), 32), ("5; 2", Seeds(5, 2, 5), 32), ("7; 2", Slots(7, 2, 5, 3), 36), ("10; 3", Slots(10, 3, 7, 4), 36), ("13; 4", Slots(13, 4, 9, 5), 35), ("13; 6", Seeds(13, 6, 13), 32),
                   ("17; 8", Seeds(17, 8, 17), 32), ("25; 8", Slots(25, 8, 17, 9), 36), ("25; 12", Seeds(25, 12, 25), 32)):
    rows = SC["rows"](e, False, nonces=n)
    print("  ", name, ["%.0f at %.1f" % (1e3 * x["all"] / e.M, x["rounds"]) for x in (min((x for x in rows if x["rounds"] <= at), key=lambda x: x["all"]) for at in (6.2, 8.2, 13.5))], flush=True)
print("5. Terms of the layer at 2^128 calls, 2^67 attempts, as many kits and 2^80 tested MACs, log2")
QH, QS = 2.0 ** 128, 2.0 ** 68
terms = dict(calls=QH / Q ** 11, commitments=QH * (2 * QH + 12 * QS) * 2.0 ** -512, low=QS / Q ** 11, number=QS / P ** 4, verdict=QS * 2.0 ** -256, macs=2.0 ** (80 - 256), noise=2.0 ** 67 * 13 * 2.0 ** -89)
print("  ", {k: round(log2(x), 1) for k, x in terms.items()})
check("a blind of three residues would give 2^%.0f, above the far end 2^-99, and four stay under it" % log2(QS / P ** 3), QS / P ** 3 > 2.0 ** -99 > terms["number"])
sys.exit(1 if bad else 0)
