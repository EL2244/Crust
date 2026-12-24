"""Prices of the signers with sealed batches and of the secret rounding on circulant codes (proofs/cores-circulant.md).

Run:  python3 cores_circulant_costs.py              (about three minutes)
      python3 cores_circulant_costs.py --heavier    the control: gives each code two more additions; the second check must then fail

The counts and searches are those of each signer's own script. Only the code changes. An entry gives kB sent by the busiest party / kB received
for a later signature, as printed -> on the code named. Groups run over the new blocks of a batch, or keep to one attempt of the rounding.
Both sides keep the limits on rounds of the signer's script.
"""
import contextlib
import io
import sys
from pathlib import Path

import _circulant as CI
import _cores as CO
import _rounding_costs as RC

HERE, ALL, bad = Path(__file__).resolve().parent, "--all" in sys.argv, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    CI.patch(space)
    return space


def best(e, work, cost, binary=False, **state):
    """The printed row, and the row on the code with the least cost."""
    new = [(CI.under(None if binary else m, work, **dict(state, code=m if binary else None)), m["name"]) for m in CI.usable(e, binary) if ALL or m["name"] in PICK or binary]
    if ALL:
        print("        ", [(n, round(cost(x), 1)) for x, n in new])
    return (work(),) + min(new, key=lambda x: cost(x[0]), default=(None, "none"))


PICK = {"7,3:2,4,5b", "9,4:1,2,3", "9,4:4,9,11", "13,4:3,5,8b", "13,6:3,7,10", "17,8:4,9,15", "19,8:3,6,11", "21,8:3,6,11", "23,8:3,5,11", "25,8:3,5,11", "25,8:2,3,7", "21,10:3,7,13", "25,12:2,5,9"}
V = part("moulin_variants_costs.py", '\nprint("1. Controls")')
S, slots, rows, pick, PK = V["Seeds"], V["slots"], V["rows"], V["pick"], V["PK"]
SE, DE, A, B = PK["SE"], PK["DE"], (7.3, 9.4, 12.4, 15.5), (6.2, 8.2, 10.5, 13.5)
if "--heavier" in sys.argv:
    CI.columns = (lambda old: lambda m, *a: old(dict(m, inner=m["inner"] + [[0, 0]] * 2 * m["outs"]), *a))(CI.columns)
cell = lambda x: "%.0f/%.0f" % (x["kB"], x["down"]) if x else "-"
got, short = {}, {}


def serac(name, e, alone, opt={}, kit={}, at=None, old=None, **k):
    at = at or (A if alone else B)
    run = lambda x=e, **o: V["under"](opt, kit, lambda: rows(x, alone, **dict(k, **o)))
    x, y, code = best(e, lambda: run(old if old and not CI.STATE["only"] else e), lambda r: (lambda p: p["kB"] + p["down"] / 10)(pick(r, at[1])) if pick(r, at[0]) else 1e9, wide=True, new=100)
    if y is None:
        return print("  ", name, "| no code saves")
    p, q, m = pick(x, at[1]), pick(y, at[1]), CI.matrix(next(c for c in CI.CODES if c["name"] == code))
    first = [(pick(run(old or e, first=w, only=p["profile"]), 99), CI.under(m, lambda: pick(run(first=w, only=q["profile"]), 99), wide=True, new=n)) for w, n in ((True, 6), ("fill", 128))]
    got[name] = [[pick(z, r)["kB"] for r in at[1:]] for z in (x, y)]
    short[name] = pick(x, at[0])["rounds"], pick(y, at[0])["rounds"]
    print("  ", name, "|", code, "|", ", ".join("%s -> %s" % (cell(pick(x, r)), cell(pick(y, r))) for r in at), "| %.2g -> %.2g s | helper %.0f -> %.0f | first %s -> %s | fill %.1f/%.1f -> %.1f/%.1f MB |" % (
        p["secs"], q["secs"], p["helper"], q["helper"], *map(cell, first[0]), *(z[key] / 1e3 for z in first[1] for key in ("kB", "down"))), q["at"].split(", k")[0], "; rounds %.1f;" % q["rounds"], q["at"].split("; ")[-1], flush=True)


print("1. Serac, batches of 128: within 7.3, 9.4, 12.4 and 15.5 rounds alone, and 6.2, 8.2, 10.5 and 13.5 else")
for f in (3, 4, 6, 8, 10, 12):
    serac(f"{f + 1} of {2 * f + 1} alone", S(2 * f + 1, f, f + 1), True)
for f in (4, 8, 12):
    serac(f"{2 * f + 1} sign", S(2 * f + 1, f, 2 * f + 1), False)
serac("9 of 13, five slots", V["Slots"](13, 4, 9, 5), False, nonces=35)
serac("17 of 25, nine slots", V["Slots"](25, 8, 17, 9), False, nonces=36)
serac("nine of 25 alone, nine slots", V["Slots"](25, 8, 9, 9), True, nonces=36, tops=("binary",))
check("with the switch off the printed rows return", [round(got[n][0][0]) for n in ("5 of 9 alone", "9 of 17 alone", "13 of 25 alone", "17 sign", "25 sign", "9 of 13, five slots", "17 of 25, nine slots")] == [118, 152, 182, 134, 156, 42, 38])
check("each row falls", all(y < x for a, b in got.values() for x, y in zip(a, b)))
if "--heavier" in sys.argv:
    sys.exit(len(bad) != 1)
print("2. Serac on fewer preparers, 8 corrupt")
for M, k in ((23, 7), (22, 6), (21, 5), (20, 4), (19, 3)):
    serac(f"{M} prepare, 17 sign", slots(M, 8, 17, k), False, nonces=4 * k)
    serac(f"{M} prepare, nine alone", slots(M, 8, 9, k), True, nonces=4 * k, tops=("binary",))
print("3. Serac with the number modulo 2^62 on dealt values: within 9.1, 11.2, 13.5 and 17 rounds")
for name, make, old, gs, k in (("17 of 25, five packed", lambda g: V["Packed"](25, 8, 17, g, 5), lambda g: V["OneBlock"](25, 8, 17, g, 5), (2, 3, 5), dict(nonces=30, tops=("binary",))), ("17 sign", lambda g: V["Dealt"](17, 8, 17, g), None, (2, 3, 5), {}),
                               ("25 sign", lambda g: V["Dealt"](25, 12, 25, g), None, (2, 3, 5, 7), {}), ("9 sign", lambda g: V["Dealt"](9, 4, 9, g), None, (2, 3), {})):
    for g in gs:
        if old:
            k = dict(k); tops = k.pop("tops", None)
            keep = V["any_rows"]; V["any_rows"] = lambda *a, **o: keep(*a, **dict(o, tops=("binary",)))
        serac(f"{name}, keys of {g}", make(g), False, V["ONE"], V["RING"], (9.1, 11.2, 13.5, 17), old and old(g), kits=255, **k)
        if old:
            V["any_rows"] = keep
print("   rounds in the first column, as printed -> on the code:", "; ".join("%s %.2f -> %.2f" % (n, *r) for n, r in short.items() if "keys of" in n))
check("with the switch off the printed rows of the variants return", [round(got[n][0][0]) for n in ("23 prepare, 17 sign", "21 prepare, 17 sign", "19 prepare, nine alone", "17 of 25, five packed, keys of 2", "17 of 25, five packed, keys of 5", "17 sign, keys of 3", "25 sign, keys of 7")] == [43, 50, 80, 167, 98, 244, 201])
plan = lambda e, alone, name, p, **k: CI.under(CI.MATRIX[name], lambda: min(x["kB"] for x in rows(e, alone, only=p, **k)), wide=True, new=100)
THREE = ((S(17, 8, 9), True, {}), (S(25, 12, 13), True, {}), (V["Slots"](25, 8, 17, 9), False, dict(nonces=36)))
print("   three stages, one attempt ahead:", ["%.0f" % plan(e, a, n, (3, 1), **k) for (e, a, k), n in zip(THREE, ("17,8:4,9,15", "25,12:2,5,9", "25,8:2,3,7"))],
      "; two stages on codes with one output:", ["%.1f" % plan(e, a, n, (2, 1), **k) for (e, a, k), n in zip(THREE, ("17,8:1,3,4", "25,12:1,3,5", "25,8:1,2,4"))])


class Loose(V["Packed"]):
    """Groups run over blocks, so only the last wire of an item has fill: 103 wires of 15 places, as on the codes."""

    def _fill(s, m, n):
        w = 3 * s.k
        s.attfill = -(-1536 // w) * w / 1536
        return -(-n // w) * w / n


loose = [Loose(25, 8, 17, g, 5) for g in (2, 3, 5)]
print("   packed keys of 2, 3, 5 with groups over blocks on the printed matrices:", [cell(pick(V["under"](V["ONE"], V["RING"], lambda: V["any_rows"](e, False, kits=255, nonces=30, tops=("binary",))), 11.2)) for e in loose])
print("4. Local tests, ring top, batches of 128: within 9.7 and 16 rounds")
LC = part("local_cores_costs.py", 'print("1. Controls")')
for name, e, key, z in [("25 sign, seeds", S(25, 12, 25), "ALL", 20)] + [(f"25 sign, keys of {g}", DE["Dealt"](25, 12, 25, g), "ALL", 20) for g in (7, 5, 3, 2)] + [("ramp, 17 prepare, seeds", SE["variant"](S, 17, 8, 17, blinds=True), "RAMP", 23), ("ramp, nine slots", V["Slots"](25, 8, 17, 9), "RAMP", 23)] + [(f"ramp, packed keys of {g}", V["Packed"](25, 8, 17, g, 5), "RAMP", 23) for g in (5, 3, 2)]:
    work = lambda: [x for x in LC["table"](e, LC[key], "ring", 128, zbits=z) if e.show > 0.2 or x[3][1:3] == (11, 9)]
    x, y, code = best(e, work, lambda r: (lambda p: p[0] + p[1] / 10)(LC["pick"](r, 16)[0]), wide=True, new=24)
    got.setdefault("local", []).append(round(LC["pick"](x, 16)[0][0]))
    print("  ", name, "|", code, "|", ", ".join("%.0f/%.0f -> %.0f/%.0f" % (*LC["pick"](x, r)[0][:2], *LC["pick"](y, r)[0][:2]) for r in (9.7, 16)), "| %.2g -> %.2g s" % (LC["pick"](x, 16)[0][2], LC["pick"](y, 16)[0][2]), flush=True)
check("with the switch off the printed rows return: 124, 156, 172, 222, 320, 104, 46, 84, 98, 128", got["local"] == [124, 156, 172, 222, 320, 104, 46, 84, 98, 128])

print("5. The capped window at the margins 196 and 119, and one coarse attempt, batches of 32: with late inputs; sent with a public operand; seconds; a batch of eight (ten on packed keys, whose residues fill slots over five attempts); no stages")
src = (HERE / "seed_dealt_costs.py").read_text()
exec(src[src.index("class Round("):src.index('print("\\n5. The secret')].replace("23 * (s.f + 1)) * 192", "23 * SENDERS(s)) * 192").replace("down = (sh", "down = LISTS(s, w, b) + (sh"), DE)
DE["LISTS"] = lambda s, w, b: 192 * (b + 4 + w * DE["low"](23 - b)) * (s.M - 1) / s.M if CI.STATE["code"] and CI.STATE["late"] else 0      # all read the lists of late inputs
DE["SENDERS"] = lambda s: CI.STATE["code"]["cols"][0][1] / CI.STATE["code"]["k"] if CI.STATE["code"] else s.f + 1


class SlotRounding(PK["SlotRounding"]):
    def ahead(s, form, b, r, K):      # each attempt is spread over all slots
        return [(x[0] / s.slots,) + x[1:6] + (x[6] + 8 * (s.slots - 1) * s.M * s.keys * 32 / RC.AES / K,) + x[7:] for x in SE["Rounding"].ahead(s, form, b, r, K)] if CI.STATE["code"] else super().ahead(form, b, r, K)


src = (HERE / "seed_packed_costs.py").read_text()
exec(src[src.index("class PackedRounding("):src.index("def table_row")].replace("k = ceil(1536", "k = 1 if CODE() else ceil(1536"), PK)      # net() has paid for sets that are not full
PK["CODE"], PackedRounding = lambda: CI.STATE["code"], PK["PackedRounding"]
R = lambda *a: SE["variant"](SE["Rounding"], *a)
for name, e, lanes, K in [(f"{f + 1} of {2 * f + 1}, seeds", R(2 * f + 1, f, f + 1), 1, 32) for f in (3, 4, 6, 8, 12)] + [("17 of 17, seeds", R(17, 8, 17), 1, 32)] + [(f"{T} of {M}, {k} slots", SlotRounding(M, f, T, k), k, 32) for M, f, T, k in ((7, 2, 5, 3), (13, 4, 9, 5), (25, 8, 17, 9))] \
        + [(f"13 of 25, keys of {g}", DE["Round"](25, 12, 13, "keys", g), 3, 32) for g in (7, 3, 2)] + [(f"17 of 25, packed keys of {g}", PackedRounding(g), 15, 30) for g in (3, 2)]:
    work = lambda: (RC.window(e, 196, K=K), RC.window(e, 119, K=K), RC.coarse_eng(e, 7, K), RC.window(e, 196, K=8 if lanes < 15 else 10), RC.window(e, 196, K=K, lean=False))
    x, y, code = best(e, work, lambda r: r[0]["kB"] + r[0]["down"] / 10, True, late=lanes < 15, lanes=lanes)
    z = CI.under(None, work, code=CI.matrix(next(c for c in CI.CODES if c["name"] == code)), late=False, lanes=lanes)
    got[name] = x[0]["kB"]
    print("  ", name, "|", code, "| %s -> %s, %.0f -> %.0f, %.1f -> %.1f | %.0f, %.0f, %.1f | %.2g -> %.2g s | %.0f -> %.0f | %.0f -> %.0f | b %d, cut %.0f" % (
        cell(x[0]), cell(y[0]), x[1]["kB"], y[1]["kB"], x[2]["kB"], y[2]["kB"], z[0]["kB"], z[1]["kB"], z[2]["kB"], x[0]["secs"], y[0]["secs"], x[3]["first"], y[3]["first"], x[4]["kB"], y[4]["kB"], y[0]["b"], y[0]["cut"]), flush=True)
print("   13 of 25 on seeds, on the code with one output: %.0f" % CI.under(None, lambda: RC.window(R(25, 12, 13), 196)["kB"], code=CI.MATRIX["25,12:1,4,6b"], late=True, lanes=1))
check("with the switch off the printed rows return: 112, 151, 32, 34, 35, 189, 294, 453, 83, 101", [round(got[n]) for n in ("9 of 17, seeds", "13 of 25, seeds", "5 of 7, 3 slots", "9 of 13, 5 slots", "17 of 25, 9 slots", "13 of 25, keys of 7", "13 of 25, keys of 3", "13 of 25, keys of 2", "17 of 25, packed keys of 3", "17 of 25, packed keys of 2")] == [112, 151, 32, 34, 35, 189, 294, 453, 83, 101])
sys.exit(1 if bad else 0)
