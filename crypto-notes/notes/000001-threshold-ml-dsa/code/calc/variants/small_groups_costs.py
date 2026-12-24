"""The cells of ideas/across/small-groups.md that no other program prints: Rime alone and in turns beside one cheater, with the levers, shaped nonces, and Frazil for a named set.

Run: python3 small_groups_costs.py              (under a minute)
     python3 small_groups_costs.py --controls   lengthens every shift by 15%; the four checks of part 1 must then fail
kB sent by the busiest party per signature, in the mean over turns, and in the last line of part 2 also kB received, for ideas/test-hidden/ogive.md. Levers: p packed response, g grid, c centred row. With no p a response takes 20 bits.
Rounds count from the message on, and those of local tests take it that spare commitments wait for the repeats of failed sessions.
From 3.2 rounds on a cell mixes schedules with accept bits first and schedules in two rounds, but for share estimates, which no theorem covers in two rounds.
"""
import contextlib
import io
import json

from _packed import *

STRETCH, TWO, MORE, failed = (1.15 if "--controls" in sys.argv else 1.0), (2.15, 2.25), (3.2, 5), []
TABLE = rime("_table")
num = lambda x: "-" if x is None else f"{x:.0f}" if x >= 99.5 else f"{x:.1f}"
show = lambda pts, at: "; ".join(num(at_rounds(pts, r)) for r in at)
energy = lambda t, n: rime("_keycheck").energy(t, n) / rime("_keycheck").denominator(t, n)**2
SUITES = {"stock": ("STOCK_65", STOCK, "stock"), "Gaussian": ("MASKED_65", G5, "gauss"), "estimates": ("ESTIMATES_65", KEPT, "gauss")}

HERE = Path(__file__).absolute().parent
SHAPED = {tuple(x["line"][:2]): (x["line"][6] / 2**30, x["line"][4]) for x in json.loads((HERE.parent / "rime" / "_rows_shaped.json").read_text()) if x["set"] == 65}


def form(T, t, N, load, kind, levers, response=PLAIN20, teams=None):
    """T take part, and t of them work on a key of Rime for t of N. With no turns a session has more than t attempts, as Rime's proof asks."""
    d, least = rime("_keycheck").denominator(t, N), t + 1 if T == t else 1
    if kind == "shaped":   # bound sessions: 80 bytes for each co-worker and session
        return local(T, t - 1, t, load, energy(t, N), STOCK, "stock", 20, levers, d, stretch=STRETCH * fitted(t, energy(t, N), STOCK, "stock", *SHAPED[t, N]), response=response, extra=0.08 * (t - 1) * load, least=least)
    suite, key, test = SUITES[kind]
    m, r = (rest(t, t, N, t - 1, (1, 2)) if kind == "estimates" else energy(t, N)), TABLE.row(suite, t, N)
    if kind == "Gaussian":
        key = (r.var[0]**.5, r.var[1]**.5)
    return local(T, t - 1, t, load, m, key, test, 20, levers, d, stretch=STRETCH * fitted(t, m, key, test, log(r.M), r.V), response=response, teams=teams, least=least)


def check(name, found, printed, room=None):
    ok = abs(found - printed) <= (room or 0.05 * printed)
    print("ok  " if ok else "FAIL", name, round(found, 2), "printed", printed)
    failed.extend([] if ok else [name])


print("1. The model beside printed figures (rime-in-turns.md, at 23 bits)")
check("turns, 3 of 5, stock, four rounds", at_rounds(form(3, 2, 5, 2 / 3, "stock", "", 3.68)[1], 4), 10.3)
check("turns, 3 of 3, Gaussian, four rounds", at_rounds(form(3, 2, 3, 2 / 3, "Gaussian", "", 3.68)[1], 4), 6.5)
check("turns, 4 of 4 on two teams, stock, 2.25 rounds", at_rounds(form(4, 2, 2, 1 / 2, "stock", "", 3.68)[0], 2.25), 11.5)
check("Rime alone, 3 of 5, stock, four rounds", at_rounds(form(3, 3, 5, 1, "stock", "", 3.68)[1], 4), 50.7)
if STRETCH > 1:
    sys.exit(len(failed) != 4)
print("\n2. Local tests at", TWO, "|", MORE, "rounds: none || grid || packed and grid || with a centred row")
for name, T, t, N, load, kinds in (("2 of 3, two alone", 2, 2, 3, 1, ("stock", "shaped", "Gaussian")), ("3 of 5, three alone beside two", 3, 3, 5, 1, ("stock", "shaped", "Gaussian", "estimates")),
                                   ("three take part, N = 3", 3, 2, 3, 2 / 3, ("stock", "Gaussian")), ("three take part, N = 4", 3, 2, 4, 2 / 3, ("stock", "Gaussian")),
                                   ("three take part, N = 5", 3, 2, 5, 2 / 3, ("stock", "Gaussian")), ("four take part, two teams", 4, 2, 2, 1 / 2, ("stock", "Gaussian")),
                                   ("five take part, teams of three and two", 5, 2, 2, 1 / 2, ("stock", "Gaussian")), ("five take part, three teams", 5, 2, 3, 2 / 5, ("stock", "Gaussian")),
                                   ("any four of five, three teams", 4, 2, 3, 1 / 2, ("stock", "Gaussian"))):
    for kind in kinds:
        levers = ("", "g", "pg", "pgc") if T > t else ("", "g", "g", "gc")
        print(f"{name}, {kind} || " + " || ".join(show(x[0], TWO) + " | " + show(x[1] + x[0] * (kind != "estimates"), MORE) for x in (form(T, t, N, load, kind, l, teams=(1, 1) if "three and two" in name else None) for l in levers)), flush=True)
both = lambda pts: f"{num(at_rounds(pts, 3.2))}; {num(received(pts, 3.2))}"
turns = {(N, kind): form(3, 2, N, 2 / 3, kind, "pg") for N in (3, 4, 5) for kind in ("stock", "Gaussian")}
print("three take part, packed and grid, kB sent; received at 3.2 rounds, on the mix above | with accept bits first alone || " + " || ".join(f"N = {N}, {kind}: {both(x[0] + x[1])} | {both(x[1])}" for (N, kind), x in turns.items()))

print("\n3. Frazil at 2.15, 3.2 and 5 rounds if all prepare: for any T | for a named set, with panels and garblers moved to those who do not sign | received")
text = (HERE / "frazil_levers_costs.py").read_text().split('\nPROVED = "DHAYI"')[0]
pad = " " * 32
text = text.replace(pad + "out.append(dict(any=", pad + 'cap = (kits * (tab + 784 + G * (f + 1) * E) if two else 0) + a * (ybytes + 192 * r)\n' + pad + "x_ = min(cap, (move + T * online) / M) if M > T else 0\n"
                    + pad + "out.append(dict(named=max(base + online + (move - (M - T) * x_) / T, base + x_) / 1e3, any=").replace('min([x["any"] for x in keep[p]', "min([x[KEY] for x in keep[p]").replace('r, "any") for two, r in at]', "r, KEY) for two, r in at]")
F = {"__file__": str(HERE / "frazil_levers_costs.py"), "__name__": "levers"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(text, F)
found = {}
for key in ("any", "named"):
    F["KEY"] = key
    F["rows"].cache_clear()
    for i in (1, 3, 6, 9, 12):
        for on in ("", "DHAYI"):
            found[key, i, on] = F["line"](F["CELLS"][i], on, ((1, 2.15), (0, 3.2), (0, 5)))
for i in (1, 3, 6, 9, 12):
    for on in ("", "DHAYI"):
        print(F["CELLS"][i][0], "five levers" if on else "as printed", "|", " | ".join("; ".join(num(x[k]) for x in found[key, i, on]) for key, k in (("any", "any"), ("named", "named"), ("any", "down"))))
check("a named three of five, no lever, 3.2 rounds (frazil.md)", found["named", 3, ""][1]["named"], 56, 0.55)
other = found["any", 3, ""][1]["any"]
print("ok  " if abs(other - 56) > 0.55 else "FAIL", "control: the price for any three misses it,", round(other, 2))
failed.extend([] if abs(other - 56) > 0.55 else ["control"])
sys.exit(bool(failed))
