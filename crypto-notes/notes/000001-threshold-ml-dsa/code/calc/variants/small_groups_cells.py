"""Two lines of ideas/across/small-groups.md: Rime in turns on four blocks with Gaussian pieces (Table 1, 3 of 5 beside two cheaters, all five take part),
and Ogive among three in turns over the sets of four or five parties (the item on C among four and five; ideas/across/frontier.md quotes it).

Run: python3 small_groups_cells.py              (under a minute)
     python3 small_groups_cells.py --controls   lengthens every shift by 15%; the three checks of part 1 must then fail
kB sent by the busiest party per signature, in the mean over turns, with spare commitments ready. These are counts on models.
Part 2 takes the model of packed_responses_costs.py (_packed.py), fitted to the row of Table 2 in proofs/rime-in-turns.md, with widths chosen for bytes. Levers: p packed response, g grid, j second listings.
Part 3 takes the printed rows, as ogive_on_rows.py prices them. A party works in the share 3/N of all turns and sends nothing in the others. Each set needs a stock of its own, and a first stock is left out.
"""
from _packed import *

HERE, STRETCH, failed = Path(__file__).absolute().parent, (1.15 if "--controls" in sys.argv else 1.0), []
TURNS = rime("_rime_turns")
KINDS = ("stock", STOCK, "stock"), ("Gaussian", ((16377 / 256)**.5, (599 / 256)**.5), "gauss")   # the Gaussian pieces of Table 2


def blocks(key, test, levers, **k):
    r, d = (TURNS.ROWS if key == STOCK else TURNS.GAUSS_ROWS)["four blocks"], TURNS.shares(TURNS.FAMILIES["four blocks"])[1]
    return local(5, 2, 3, 2 / 3, 1.25, key, test, 18, levers, d, stretch=STRETCH * fitted(3, 1.25, key, test, r[2] / (64 * d * d * r[1]), r[1]), **k)


def check(name, ok):
    print("ok  " if ok else "FAIL", name)
    failed.extend([] if ok else [name])


print("1. The model beside stored figures on four blocks")
fixed = [float(x.split(" | ")[5]) for x in (HERE / "rime_turns_costs.out").read_text().splitlines() if x.startswith("5 of 5, 2, four blocks")]
for (name, key, test), other in zip(KINDS, fixed):
    found = at_rounds(blocks(key, test, "", response=3.68)[1], 4)
    check(f"{name}, four rounds, responses of 23 bits: {found:.1f} on free widths and with calls in stages, under a tenth below the {other} of rime_turns_costs.py on the widths of the row", 0.9 * other < found < other)
two, more = blocks(STOCK, "stock", "pgj")
stored = (HERE / "packed_responses_costs.out").read_text().split("turns, four blocks; ln M")[1].split("   pgj | ")[1]
check("stock, all levers: the figures of packed_responses_costs.py", stored.startswith(f"{at_rounds(two, 2.15):.1f}; {at_rounds(two, 2.25):.1f} | {at_rounds(more, 3.1):.1f}; {at_rounds(more, 3.2):.1f};"))
if STRETCH > 1:
    sys.exit(len(failed) != 3)

print("\n2. Four blocks: pieces, levers | 2.15 rounds, attempts in a session (the row has", TURNS.ROWS["four blocks"][0], "on stock and", TURNS.GAUSS_ROWS["four blocks"][0],
      "on Gaussian pieces) | 3.2 with accept bits first; mixed with two rounds | 5")
for name, key, test in KINDS:
    for levers in ("", "g", "pg", "pgj"):
        two, more = blocks(key, test, levers)
        print(f"{name}, {levers or 'none'} | {at_rounds(two, 2.15):.1f}, {' and '.join(map(str, sorted({x[4]['K'] for x in mixed(two, 2.15)[:2]})))} | "
              f"{at_rounds(more, 3.2):.1f}; {at_rounds(two + more, 3.2):.1f} | {at_rounds(more, 5):.1f}", flush=True)

print("\n3. Ogive among three on a grid: pieces, N | a signer at 3.2; 5 rounds | in turns over all sets of three")
C = {"__file__": str(HERE / "ogive_on_rows.py"), "__name__": "ogive"}
exec((HERE / "ogive_on_rows.py").read_text().split('print("pieces, N')[0], C)
for name, dist in (("stock", None), ("Gaussian", C["GAUSS"])):
    for n in (4, 5):
        pts = C["hull"]([x[:2] for x in C["fit"](C["bound"](dist, n - 3, 3 * comb(n, 3), 20000)[0], True)[-2]])
        print(f"{name}, {n} | " + " | ".join("; ".join(f"{share * at_rounds(pts, r):.2f}" for r in (3.2, 5)) for share in (1, 3 / n)), flush=True)
sys.exit(bool(failed))
