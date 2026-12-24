"""Serac with the number in a ring, on tables of inputs (proofs/serac-variants-joined.md, Tables D and E, and the rows of Tables B and C that stand in the ring).

Run:  python3 serac_ring_inputs.py            (about a minute)
      python3 serac_ring_inputs.py RULE ...   plays these rows only

Holders and a dealer take messages only. Runs for pair keys, the programs of key generation and batches are ideal parts on values, whose outputs are dealt as points at full size.
Their values go to the adversary only if its view fixes a real supply behind them: keys as the set-ups make them, and one wedge deal of each preparer in a small field.
A play that computes s1 or gets a barred release ends in a signature that the stock verifier takes.
Top, stages, Mask, the lists of Check under the binary top, steps 4b and 4c, pads, MACs, masks, records and marks are real. Each row plays one move under all rules, where it must fail, and with its rule dropped.
In TABLE the move then does harm. In ALONG the honest holders then go along, and we found nothing that the move gains here. In IDLE it still fails, and the row names the other rules that stop it.
"""
import re

from _serac_ring_plays import *

KEY, ALL, S2_, OUT_, REF, VD, TT, TWO, FORGE = ("the key", "all values of a batch", "(c - c')s2 on a block", "a response outside the window", "a response on a refusal", "a verdict on a false D",
                                                "a difference of two numbers T'", "two releases on one nonce", "a signature on a message that is not approved")
WRAP, EMPTY = "a false Gamma is stored among 31, at f = 8 if all known pieces are at their largest and at f = 9 on uniform pieces", ", where a deal holds no sharing and each source is 0"
row = lambda i, rule, what, *plays: (rule, "%s, %s: %s" % (i, rule, what), list(plays))
TABLE = [
    row("D1", "second kind", REF + ", and " + VD, play(bend, "cheat", False, T=2), play(bend, "cheat", True, T=2)),
    row("D2", "points", KEY, play(dealt, "slot")), row("D1, D2 and the engine", "sizes, group size, a whole panel, enough preparers", KEY + ", from a run among f + 1 holders, where a deal runs through the streams of its f receivers alone", play(known_key, "pair")), row("D2 and the engine", "roles, a role once", "c s2 on a block", play(known_core)),
    row("D3", "window formed", OUT_, play(outside, "margin")), row("D3", "level", REF, play(refused, 30, level=-8)), row("D3", "widths", "c s1 and so the key from one release, with no noise", play(quiet)),
    row("D4", "seeds bound", WRAP, play(false_key, "wrap"), play(false_key, "wrap", 9)), row("D4, dealt values and step 2", "line dealers, enough dealers, dealers send the sum", KEY + ", from a rule that names one dealer", play(shown, "lines")),
    row("D5", "all holders join", KEY + ", on seeds with one more party", play(known_key, "more")), row("D5", "dealt terms", KEY + ", on dealt seeds with one more party", play(known_key, "more dealt")),
    row("D6, D7, dealt values and step 2", "key kind, program of the way, enough dealers, dealers send the sum", KEY + ", from a run under the way of seeds and a rule that names one dealer", play(shown, "kind")), row("D7", "profile in the name", S2_, play(two_turns)),
    row("D5, D6 and D7", "setup kind, key kind, program of the way", WRAP, play(false_key, "own seeds"), play(false_key, "own seeds", 9)), row("D5, D6 and D7", "dealt kind, key kind, program of the way", WRAP, play(false_key, "dealt seeds"), play(false_key, "dealt seeds", 9)),
    row("D5 and D7", "dealt kind, dealt terms, g formed", KEY + ", from a deal that calls itself a run" + EMPTY, play(known_key, "dealt run")),
    row("D6", "key admitted", KEY, play(known_key, "dealt")), row("D6", "key terms", KEY + " (second profile, with a smaller f, on seeds)", play(known_key, "seeds")),
    row("D6", "key holders", KEY + " (a run on another list)", play(known_key, "stranger")),
    row("A16, in D6", "admitted origin", KEY, play(known_key, "origin")), row("A16, in E1", "admitted origin, later dealer", ALL + ", on a dealt set-up that the caller takes for an own one", play(all_values, "origin")),
    row("A16, in E1", "admitted key", ALL + ", on a word that comes before the key is stored", play(all_values, "early")),
    row("A16, by (S1)", "later dealer", ALL + ", on a later set-up of a dealer that neither key nor profile names", play(all_values, "later"), play(all_values, "first")),
    row("D16 and A17", "none in kid, key admitted", ALL + ", on a later set-up of a dealer whose set-up the request names", play(all_values, "none")),
    row("A16, in D6", "admitted run", KEY + ", from an own set-up on pair keys that a stranger dealt", play(known_key, "other run")), row("A16, in E1", "admitted run, later dealer", ALL + ", from such a set-up", play(all_values, "other run")),
    row("D7", "positions of r'", "128 differences of Gamma and s1", play(shown, "pieces")), row("D7", "a number for each line", "differences of lines", play(shown, "numbers")),
    row("D7", "sources of the test", "Y1 - Y2 modulo 2^15", play(shown, "test")), row("D8", "rows of the move", "a false Gamma is stored", play(false_key, "move")),
    row("D9 and D10", "tie", "forms that disagree are stored", play(false_key, "tie")),
    row("D10", "range of D'", "forms that disagree are stored, from a reply of 31 bits", play(false_key, "over q")),
    row("Table D", "replies once", KEY + ", from four false replies to the sums before the true one", play(twice_key)), row("D13", "product", "a key that fails the test is stored", play(false_key, "wide")),
    row("D14", "rows of rho and t", "a key of the adversary is stored", play(own_key)),
    row("D15", "key pass", "a key of the adversary, a key that the spoil of the ideal program has shown, and a key that fails the test are stored", play(own_key), play(known_key, "fail"), play(false_key, "told")), row("D16", "whole ring", KEY, play(dealt, "ring")),
    row("E1", "batch admitted", ALL, play(all_values, "dealt")), row("E1, E2 and B13", "batch kind, batch terms, g admitted, program of a batch", ALL + " (second profile, with a smaller f, on seeds)", play(all_values, "seeds")),
    row("E1", "batch holders", ALL + " (a run on another list)", play(all_values, "stranger")), row("E2", "g of the request", ALL + EMPTY, play(all_values, "wide")),
    row("E4", "rows of the domain", VD + ", and " + REF, play(false_D, "b1"), play(refused, lie="b2")),
    row("E5", "blinds of its own", "the whole difference of two values of omega_1", play(twice_kit, "blinds")), row("E5", "fill", "T'(c), if the factors that a lane of fill lacks read as 0", play(odd_kit, "fill")),
    row("E6", "kit free", TT, play(twice_kit, "again")), row("E6", "kit mark", TT, play(twice_kit, "again")), row("E6", "kit S, as signer", TT, play(twice_kit, "sets")),
    row("E6", "kit kid", "a release under the coin of another scale", play(odd_kit, "kid")), row("E6", "kit in d", TT, play(twice_kit, "swap")),
    row("E7", "constant from memory", VD, play(false_D, "const")), row("E7", "lane from memory", REF, play(refused, 20, mask=dict(lane=1))), row("E7", "blind b1", "the squared shift", play(bare, True)),
    row("E7", "blind b2", "cells of two other kits, six times", play(bare, False)), row("E7", "pad of 62 bits", "a second trace of omega_1", play(odd_kit, "pad")),
    row("E9", "nonce mark", TWO, play(twice_nonce, "again")), row("E9", "nonce bound, close the set", TWO, play(twice_nonce, "open")), row("E9", "mark at the call", "two verdicts on one nonce", play(twice_nonce, "verdicts")),
    row("E10", "echo", TT, play(split, "none")), row("E10 and E14", "ends in order", TT + ", and " + REF, play(split, "reflect"), play(bend, "reflect", False)),
    row("E11", "list MACs", VD, play(bend, "own", True)), row("E11", "degree", VD, play(bend, "cheat", True)), row("E11", "top list", "a release on a false top", play(false_top)),
    row("E11", "low list", OUT_, play(outside, "moved")), row("E11", "weights from d", OUT_, play(outside, "weights")), row("E11", "number list", VD, play(false_D, "shift")),
    row("E11 and E14", "own point", VD + ", and " + REF, play(bend, "others", True), play(bend, "others", False)),
    row("E11 and E14", "points under the MAC", VD + ", and " + REF, play(bend, "own", True), play(bend, "own", False)),
    row("E13", "4b on true", VD, play(false_D, "shift")), row("E13", "j0 from d", REF, play(refused, D=True)),
    row("E14", "verdict MACs", REF, play(bend, "own", False)), row("E14", "degree in 4c", REF, play(bend, "cheat", False)), row("E14", "trace 1", REF, play(refused)),
    row("B6, E11 and E14", "signers, all lists", REF, play(bend, "two", False)), row("B10, the base, B16 and C6", "block once, an item once, still locked, block bound", S2_, play(twice_block, "once")),
    row("B10 and the base", "block once, an item once, block places, block openers", "differences of c s2 between two positions", play(twice_block, "places")), row("B10", "block S, block openers", S2_, play(two_sets)),
    row("B10", "block kid, block setup", "c s2 on a block of a second key, whose set-up the adversary dealt", play(foreign, "blk", "both")), row("B11", "nonce kid", "a release under the u of another key", play(foreign, "non", "kid")),
    row("B11 and B12", "nonce S, as signer", TWO, play(twice_nonce, "sets")), row("B12 and (I1)", "free or bound, final at lock and pass", TWO + ", and " + S2_, play(twice_nonce, "again"), play(twice_block, "closed")),
    row("B12, B16 and (I1)", "lock, still locked, final at lock and pass", TWO + ", and " + S2_, play(twice_nonce, "side"), play(twice_block, "side")),
    row("B12 and C6", "close at join, block bound", S2_, play(twice_block, "open")), row("B13 and the base", "indexes, an item once", TT, play(twice_kit, "index")), row("B13", "nonce in rid", "<c, u - u'> for two nonces", play(split, "nonce")),
    row("B15 and E4", "J on its grid", "a release on a false lift", play(off_grid)), row("B15", "fresh noise", "(c - c')s1 and so the key from two releases", play(same_noise)), row("B16", "own pass", REF + ", and a release under a false u", play(refused, 12, lie="cells"), play(false_u)),
    row("B19", "final at a close", TWO + ", and " + S2_, play(twice_nonce, "again"), play(twice_block, "closed")),
    row("C2", "J from memory", OUT_, play(outside, "J")), row("C2", "openers", S2_, play(twice_block, "openers")), row("Table C", "order", REF + ", and " + OUT_, play(second_top, "refused"), play(second_top, "outside")),
    row("C4", "message in d", TT, play(split, "message")), row("C2", "W in d", TT, play(split, "top")), row("C2", "low in d", OUT_, play(outside, "line")),
    row("C3", "ready", "8 chosen bits of the challenge hash in one attempt, on a message picked after the top", play(unsigned, "again")), row("C3", "approval", FORGE, play(unsigned, "none")), row("C3", "approval kid", FORGE, play(unsigned, "kid")),
    row("C3", "approval S", FORGE + " for this set", play(unsigned, "S"), play(unsigned, "apart")), row("C1", "context", FORGE, play(unsigned, "context")), row("C4", "M' formed", FORGE, play(unsigned, "raw")), row("C4", "mu formed", FORGE, play(unsigned, "mu")),
    row("C5", "c formed", "a signature under a chosen challenge, on a message that is not approved", play(unsigned, "ct")), row("C5", "admitted challenge", "a signature under another one", play(unsigned, "admitted")),
    row("C6", "block mark", S2_, play(twice_block, "closed")), row("C7 and E9", "window", OUT_, play(outside, "window")),
]
along = lambda i, rule, what, *plays: row(i, rule, what + ", with no gain found", *plays)
ALONG = [
    along("D5", "terms in the name", "one name for two sizes of groups", play(along_key, "terms")), along("D6", "key run", "a key on a run that lists one more party", play(along_key, "more")),
    along("D8", "range of e'", "a key with its true Gamma, from replies above P", play(along_key, "over")), along("D10", "range of D'", "a key with true forms, from replies of 24 bits", play(along_key, "over q")),
    along("D16", "way is a dealer", "a deal under another way", play(along_key, "way")), along("E1", "batch run", "a batch on a run that lists one more party", play(along_batch, "more")),
    along("E2", "run at 2", "g = 2 under the name of a set-up of groups", play(along_batch, "two")), along("E2", "g admitted, run at 2", "the same, where 2 is not admitted", play(along_batch, "g")),
    along("E2", "g in rid, run at 2", "one batch under two values of g", play(along_batch, "split")), along("E5", "first signer", "a nonce moved by its public constant", play(along_batch, "first")),
    along("E6", "kit preparers", "a release on a kit of other preparers", play(along_batch, "prep kit")), along("B11", "nonce preparers", "a release on a nonce of other preparers", play(along_batch, "prep non")),
    along("E8 and C5", "reply form", "a release on replies above their modulus", play(along_batch, "D"), play(along_batch, "top")), along("B9", "block of the profile", "a block for no position", play(along_batch, "range")),
    along("B13", "places in rid", "one block under two positions", play(along_batch, "places")), along("B11", "m0", "a release on a nonce of four attempts", play(along_batch, "many")),
    along("B16", "void closes", "a release on a void attempt, whose lift is true here", play(along_batch, "void")), along("B16", "fail drops", "a release on the nonce of a failed batch", play(along_batch, "failed")),
    along("B19", "drop of a pool", "a release on its kit", play(along_batch, "pool")), along("B19", "drop of a batch", "a release from it", play(along_batch, "batch")),
]
idle = lambda i, rule, stop, *plays: (rule, "%s, %s (stopped by %s)" % (i, rule, stop or "a value that is not held"), list(plays), stop)
IDLE = [
    idle("D1", "sizes", "group size, a whole panel, enough preparers", play(known_key, "pair")), idle("D2", "group size", "sizes, a whole panel, enough preparers, g of the request", play(known_key, "pair"), play(all_values, "groups")),
    idle("D2 and B13", "a whole panel", "sizes, group size, enough preparers, preparers, signers, g of the request", play(known_key, "pair"), play(two_prepare)),
    idle("the engine", "enough preparers", "sizes, group size, a whole panel, preparers, signers, g of the request", play(known_key, "pair"), play(two_prepare)),
    idle("D2", "roles", "a role once, enough dealers", play(known_core), play(known_core, "lone")), idle("the engine", "a role once", "roles", play(known_core)),
    idle("cores and dealt values", "enough dealers", "roles, line dealers, key kind, program of the way, dealers send the sum", play(known_core, "lone"), play(shown, "lines"), play(shown, "kind")),
    idle("step 2", "dealers send the sum", "line dealers, key kind, program of the way, enough dealers", play(shown, "lines"), play(shown, "kind")), idle("D4", "line dealers", "enough dealers, dealers send the sum", play(shown, "lines")),
    idle("D6", "key kind", "program of the way, enough dealers, dealers send the sum, setup kind, dealt kind", play(shown, "kind"), play(false_key, "own seeds"), play(false_key, "dealt seeds")),
    idle("D7", "program of the way", "key kind, enough dealers, dealers send the sum, setup kind, dealt kind", play(shown, "kind"), play(false_key, "own seeds"), play(false_key, "dealt seeds")),
    idle("D16", "none in kid", "key admitted", play(all_values, "none")),
    idle("D5", "setup kind", "key kind, program of the way", play(false_key, "own seeds")), idle("D5", "dealt kind", "key kind, program of the way, dealt terms, g formed", play(false_key, "dealt seeds"), play(known_key, "dealt run")),
    idle("D7", "g formed", "dealt kind, dealt terms", play(known_key, "dealt run")),
    idle("D9", "g at key generation", "key terms, g admitted", play(known_key, "groups")), idle("E1", "batch kind", "batch terms, g admitted, program of a batch", play(all_values, "seeds")),
    idle("B13", "program of a batch", "batch kind, batch terms, g admitted", play(all_values, "seeds")),
    idle("E1", "batch terms", "batch kind, g admitted, program of a batch, g of the request", play(all_values, "seeds"), play(all_values, "terms")),
    idle("D9 and E2", "g admitted", "key terms, g at key generation, batch kind, batch terms, program of a batch, g of the request", play(known_key, "groups"), play(all_values, "seeds"), play(all_values, "terms")),
    idle("E2", "g of the setup", None, play(along_batch, "three")), idle("B5", "preparers", "g of the request", play(few)),
    idle("E6", "kit setup", "kit kid", play(foreign, "kit", "both")), idle("E6", "kit S", "as signer", play(twice_kit, "sets")), idle("E6, B10, B11", "kind", None, play(odd_kit, "kind")),
    idle("E9", "nonce bound", "close the set", play(twice_nonce, "open")), idle("E9", "close the set", "nonce bound", play(twice_nonce, "open")), idle("E10", "D in d", "number list", play(false_D, "split")),
    idle("E11 and E14", "all lists", "list MACs, verdict MACs, signers", play(bend, "few", True), play(bend, "few", False), play(bend, "two", False)),
    idle("E14", "masks read d", "echo, 4b on true, verdict MACs", play(split, "masks")),
    idle("B6", "signers", "all lists", play(bend, "two", False)), idle("B13", "indexes", "an item once", play(twice_kit, "index")),
    idle("the base", "an item once", "indexes, block once, block places, block openers, still locked, block bound", play(twice_kit, "index"), play(twice_block, "places"), play(twice_block, "once")),
    idle("B10", "block once", "an item once, block places, block openers, still locked, block bound", play(twice_block, "places"), play(twice_block, "once")), idle("B10", "block places", "block once, an item once, block openers", play(twice_block, "places")),
    idle("B10", "block S", "block openers", play(two_sets)), idle("B10", "block openers", "block S, block once, an item once, block places", play(two_sets), play(twice_block, "places")), idle("B10", "block kid", "block setup", play(foreign, "blk", "both")), idle("B10", "block setup", "block kid", play(foreign, "blk", "both")),
    idle("B10", "block preparers", None, play(along_batch, "prep blk")), idle("B11", "nonce setup", "nonce kid", play(foreign, "non", "both")), idle("B11", "nonce S", "as signer", play(twice_nonce, "sets")),
    idle("B12", "as signer", "nonce S, block S, block openers, kit S", play(twice_nonce, "sets"), play(twice_block, "sets"), play(twice_kit, "sets")),
    idle("B12", "free or bound", "final at lock and pass", play(twice_nonce, "again"), play(twice_block, "closed")),
    idle("(I1)", "final at lock and pass", "free or bound", play(twice_nonce, "again"), play(twice_block, "closed")), idle("(I1)", "final at lock and pass", "lock, still locked", play(twice_nonce, "side"), play(twice_block, "side")),
    idle("B12", "lock", "still locked, final at lock and pass", play(twice_nonce, "side"), play(twice_block, "side")), idle("B12", "close at join", "block bound", play(twice_block, "open")),
    idle("B12 and B16", "lock, still locked", "close the set, nonce bound, block bound", play(twice_nonce, "side", True), play(twice_block, "side", True)),
    idle("B16", "still locked", "lock, final at lock and pass, block once, an item once, block bound", play(twice_nonce, "side"), play(twice_block, "side"), play(twice_block, "once")),
    idle("C6", "block bound", "close at join, block once, an item once, still locked", play(twice_block, "open"), play(twice_block, "once")),
]
good = []
def check(text, ok):
    m = re.search(r": (\d+) of (\d+), and", text); ok = ok and (not m or m[1] == m[2])      # each play of a row must work
    print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
def stopped(rows):
    """An idle play must work once the rules that stop it are dropped too, and must fail if only these are dropped. Each named rule must stop some play of its row while the others are dropped.
    Where no rule is named, an honest holder must lack a value."""
    def holds(rule, stop, p, i):
        if stop: return p(Net(i, [*rule.split(", "), *stop.split(", ")])) and not p(Net(i, stop.split(", ")))
        n = Net(i, [rule]); return not p(n) and n.refused[-1][2] == "not held" and n.refused[-1][0] <= 3
    bad = [rule for rule, _, plays, stop in rows if not all(holds(rule, stop, p, i) for i, p in enumerate(plays))]
    check("each idle play is stopped by what its row names%s" % "".join(" [%s]" % x for x in bad), not bad)
    spare = ["%s: %s" % (rule, x) for rule, _, plays, stop in rows if stop for d in [stop.split(", ")] for x in d if len(d) > 1 and all(p(Net(i, {*rule.split(", "), *d} - {x})) for i, p in enumerate(plays))]
    check("each rule that an idle row names stops one of its plays%s" % "".join(" [%s]" % x for x in spare), not spare)
def joint(rows):
    bad = [rules for rules, _, plays in rows for d in [rules.split(", ")] if len(d) > 1 and any(p(Net(i, set(d) - {x})) for x in d for i, p in enumerate(plays))]
    check("each play of a joint row fails while one of its rules is kept%s" % "".join(" [%s]" % x for x in bad), not bad)
if __name__ == "__main__":
    only = sys.argv[1:]; table, along, idle = ([x for x in rows if not only or x[0] in only] for rows in (TABLE, ALONG, IDLE)); count = lambda rows: sum(len(x[2]) for x in rows)
    controls(lambda text, ok: only and text.startswith("each rule of the code") or check(text, ok), table + along, [x[:3] for x in idle],
             [] if only else [signs(40, bad=0), signs(40, restart=True, way="run"), signs(30, N=5, f=2, T=5, g=3, bad=2, way="groups"), signs(30, N=7, f=2, T=5, M=6, g=3, bad=2, way="seeds", k=384),
                              signs(10, N=17, f=8, T=17, bad=8, restart=True)], Net)
    stopped(idle); joint(table + along)
    if not only:
        cases = [dict(way="run"), dict(g=3, way="groups"), dict(N=5, f=2, T=5, g=3, bad=2, way="groups"), dict(N=7, f=2, T=5, M=6, g=3, bad=2, way="seeds"), dict(N=7, f=2, T=5, M=6, g=4, bad=2)]
        check("under all rules the view fixes the deals of the cheaters and no sum of drawn values, on %d supplies" % len(cases), all(hidden(Net(i), **x) for i, x in enumerate(cases)))
        n = [dropped(Net(i)) for i in range(3)]; check("under all rules 4 chosen bits of the challenge hash took %d, %d and %d attempts, the others dropped after Top" % tuple(n), min(n) > 1)
        n = reflected(Net(0, ["ends in order"]), 40); check("with ends in no order, %d of 80 constant lists on refusals have the trace 1" % n, 25 < n < 55)
    if only: check("each name picks a row", set(only) <= {x[0] for x in table + along + idle})
    print("%d plays in %d rows that work, on %d rules; %d rows with %d plays where the holders go along and no gain was found; %d idle rows with %d plays"
          % (count(table), len(table), len({y for x in table for y in x[0].split(", ")}), len(along), count(along), len(idle), count(idle)))
    print("no play: Table A but for the stored key, run, origins and later dealers in A16; in D1 kappa, M = N, n_rho and degrees; in D2 families, other panels, lanes and unpacking; in D3 forms, k, g', code, ranges, chains and m0; in D9 all but the tie and two tests on g; D11; D12; in D15 the own key and the erasure; in D16 the kept kid; E3; in E4 all but the domain, J and entries; in E5 the ring top; in E7 the copy of cells; leave in E9 and B14; in E11 slots and fill; E12; E15; B1, B3, B4 and B7; in B5 all but the count; in B6 the admitted sets; in B15 own voids; take back in C1; C15 to C17")
    sys.exit(0 if all(good) else 1)
