"""Frazil for large groups with absent holders (proofs/tables-large-absent.md), as messages between places that make the tests of Tables A to D and of the refresh.

Run:  python3 tables_absent_inputs.py          (about two minutes)

Part 1 takes one key at full size through absences, a seat, a refresh, a signed report and erasure, under a stock verifier.
Part 2 plays one move for each rule at small size, under all rules and with the rule dropped.
Real: the tests of the tables, dealing from pair keys, pads, MACs, lists, repairs, moves and erasure. Ideal: hashes, ML-KEM, links, the check of rows,
the values of attempts, kits and a generated key, and at small size the verifier. The ideal check passes wherever the honest points do not fix a wire,
which carries the rows on M > 2f' and on slots of turns. tables_absent_toy.py runs small sets on the real check.
"""
import sys

from _absent_moves import *

check = AR.check


def life(net, N, f, T, chain, count, C=()):
    """Gives the signatures of each stage, and whether the honest places store the key after it."""
    A, out = born(net, profile(N, f, T, chain=chain), C, 1, (2,)), []
    def stage(K, L, kz, set_=None, load=None):
        k = (len(L) + 1 - 2 * f) // 2
        set_ = set_ or turns(K, L, k, kz)
        sigs = [sign(K, L, L[i % 2 * (len(L) - T):][:T], k, kz, set_, b"A%d" % i, load, count=chain) for i in range(count)]
        out.append((sum(bool(x) and K.S.verify(K.key.t, b"A%d" % i, x) for i, x in enumerate(sigs)), K.true()))
    every, seat = A.all, N // 2
    marks(A, every)
    msg, sig = trigger(A, every)
    key = Outsider(net, A.desc, "dealt", N).publish(key=A.every(every[:f + 1], lambda p: p.tell_key(kid=A.kid))[0], by=every[:f + 1], msg=msg, sig=sig)
    out.append((int(net.S.verify(key[3], msg, sig)), A.true()))
    stage(A, every, 2, TWO(A)), stage(A, every[1:], 2, TWO(A), attempts(A, every, (N - 2 * f) // 2, 2)[0].load), stage(A, every[:T], 2, TWO(A))
    A.reseat(seat), back(A, [j for j in every if j != seat][:2 * f + 1], [seat]), [m.restart() for m in A.m.values()]
    stage(A, every[:N - 1], 1)
    B, L = heir(A, C, stay=every[1:]), [j for j in every if j != seat][:2 * f + 2]
    Move(A, B, L[1:], L).all(), [m.restart() for m in B.m.values()], marks(B, L)
    msg, sig = trigger(B, L)
    news(A, msg, sig)
    out.append((int(net.S.verify(key[3], msg, sig)), B.true() and all(p.gone for p in A.p.values())))
    back(B, L[:2 * f + 1], [j for j in every if j not in L])
    stage(B, every, 2)
    return out


print("1. One key at full size: signatures that the stock verifier accepts, and whether all stored points hold the key")
print("   stages: the first report, all prepare, one is away (on a kept load), f are away, a repaired seat, the report after a refresh, the absent holders repaired")
for N, f, T, chain, n in ((7, 2, 5, 1, 4), (7, 2, 5, 3, 4), (13, 4, 9, 1, 2)):
    x = life(net := Forms(N + chain, (), True), N, f, T, chain, n)
    check("%d of %d%s: %s, refused %d" % (T, N, ", chains of three" * (chain > 1), x, net.bad.count("refused")), x == [(1, True)] + [(n, True)] * 4 + [(1, True), (n, True)] and "refused" not in net.bad)

print("2. Moves at small size, among seven with f = 2 unless said: plays that work with the rule dropped, and under all rules")
calm = lambda chain: lambda net: all(a and b for a, b in life(net, 7, 2, 5, chain, 2, C)) and not net.fixes()
two = lambda f, *a: [play(f, *a)] * 2
WHOLE, SUMS = [], {}


def shows(f, *a):
    """Two plays of a row that names the key. One sum on the key counts as a win, and WHOLE notes for each win whether the view fixes all four coefficients."""
    def run(net):
        if (got := play(f, *a)(net)): WHOLE.append(any(net.knows(k.parts[0]) for k in net.pubs.values() if k.parts[0][0].c.keys() - {0}))
        return got
    return [run] * 2


def some(f, *a):
    """Two plays of a row that names sums on the key. SUMS notes how many show."""
    def run(net):
        if (got := play(f, *a)(net)): SUMS.setdefault(" + ".join(sorted(net.drop)), []).append(got)
        return got
    return [run] * 2


TABLE = (
    ("meet", "A, 2T - N > f: among eight two sets answer one attempt, and the key shows", shows(twice, "sets")),
    ("slots at T", "A, slots for a mask among T: five sound holders cannot sign", two(no_slots)),
    ("order cap", "A, the cap on orders: the key moves past it", two(beyond)),
    ("late place", "A, no description below a trigger: early and late reads give the key", shows(late, "new")),
    ("rank cap", "A, the cap on ranks: ciphertexts to one key pass their cap", two(ciphertexts, "seat")),
    ("rank rises", "A, a higher rank only: no five givers repair the higher seat until it is offered again", two(ranks)),
    ("seat order", "A, the order in the label of a seat: two reads in one committee and one in the next give the key, or no five places can prepare", shows(crossed) + two(shut)),
    ("run cap", "A, the cap on runs: ciphertexts pass their cap", two(ciphertexts, "")),
    ("runs on disk", "A, the count of runs on disk: the same after a restart", two(ciphertexts, "restart")),
    ("peer keys", "A, keys of members from the record: the key shows", shows(known_keys, "strangers")),
    ("one L", "A, one L in key generation: among nine a sum on the key shows", some(generate, "L")),
    ("one k", "A, one number of slots: the same", some(generate, "k")),
    ("named dealer", "A, the dealer of the profile: a false key is stored", two(other_dealer)),
    ("empty at deal, named dealer", "A, deals under empty fields only, and this dealer: the same at the next committee", two(later_deal)),
    ("empty at deal", "A, deals under empty fields only: the dealer of the profile does the same under a key that the holders made", two(deal_on_made)),
    ("empty at gen", "A, key generation under empty fields only: a repair at the next committee stalls", two(later_gen)),
    ("one key", "A, one key at a place: among nine a trigger erases points of another key", two(both_keys)),
    ("note seed", "A, a note before the last list: among nine an early and a late read give the key", shows(stuck, "made made") + shows(stuck, "made repair")),
    ("seed once", "A, one such note: the same", shows(stuck, "made made")),
    ("noted seed", "A, no other key after it: the same", shows(stuck, "made repair")),
    ("link goes", "A, the link of the dealer goes with the first note or store: the same", shows(stuck, "dealt made") + shows(stuck, "dealt dealt") + shows(stuck, "dealt repair")),
    ("late store", "A, no store below a trigger: the same", shows(stuck, "made late") + shows(stuck, "dealt late")),
    ("seed on disk", "A, the note on disk: after a restart the same reads give a sum on the key", some(stuck, "made restart")),
    ("store stays", "A, a refusal leaves the store: the key is lost", two(erased, "replay")),
    ("size of L", "A, the size of L in a report: five honest holders can neither sign nor repair", two(frozen)),
    ("turns with deal, named dealer", "A, turns in the message of the deal only, and the dealer of the profile: a sum on the key shows", some(planted_turns)),
    ("turns with deal", "A, turns in the message of the deal only: under a key that the holders made a response opens on turns of the dealer", two(own_turns)),
    ("start erases", "A, a start repeats Erase: early and late reads give the key", shows(reads, "crash")),
    ("reports", "A, f + 1 reports: a key of the cheaters is published", two(published, "f")),
    ("distinct reports", "A, distinct reporters: the same", two(published, "again")),
    ("report key", "A, links for reports go with the place: the same, after early and late reads", two(late_reports)),
    ("kind admitted", "A, an admission names its kind: the dealer of a run reads a key that the holders make", shows(known_keys, "kind")),
    ("report marked", "A, a report follows the mark: a key that one honest holder stores is published", two(published, "few")),
    ("own salt", "B, the own salt: an attempt is made twice and the key shows, or a false shift passes", shows(twice, "salt") + two(moved_false, "salt")),
    ("set once", "B, L holds each number once: the key shows", shows(known_keys, "repeat")),
    ("size", "B, M > 2f': a false load passes the ideal check", two(false_rows, "load")),
    ("T preparers", "B, M >= T: among nine attempts pass twice the cap", two(counted, "few")),
    ("cap", "B, the cap on attempts: they pass it", two(counted, "")),
    ("count on disk", "B, the count on disk: the same after a restart", two(counted, "restart")),
    ("admitted", "B, runs admitted for this key: the key shows to the dealer of a run that is admitted for another", shows(known_keys, "dealt")),
    ("no run", "B, no pair without a run: the key shows", shows(known_keys, "none")),
    ("own runs, admitted", "B, runs of the own place, and admitted runs: early and late reads give the key", shows(reads, "swap")),
    ("kz degree", "B, the degree of the mask under the panels, on a profile that lists more slots: among nine releases leave one short key", two(short, "degree")),
    ("kz, kz degree", "B, slots of the mask from the profile, and this bound: the same", two(short, "kz")),
    ("panels", "B, panels of Commit are formed: the same", two(short, "panel")),
    ("turn slots", "B, slots of turns within those of the batch: a false set passes the ideal check", two(false_rows, "turns")),
    ("low turns", "B, turns have the degree of the mask: the key shows", shows(slots_differ, "low")),
    ("load kid", "B, a load of this key: a false u passes", two(two_keys, "load")),
    ("load slots", "B, a load on these slots: the same", two(slots_differ, "load")),
    ("join", "B, Join: a taker notes a key of the cheaters, and its repair stalls", two(false_note)),
    ("own note", "B, the own note: a taker stores a false point", two(taker, "notes")),
    ("echo", "B, the second echo: a sum on the key shows", some(known_keys, "split")),
    ("form macs", "B, the MACs of Form: a taker stores a false point", two(taker, "bent")),
    ("form point", "B, the own point in Form: the same", two(taker, "lines")),
    ("approval", "C, the approval: a message is signed with none", two(unasked)),
    ("approval", "C, the same at full size, under the stock verifier", two(unasked_full)),
    ("report domain", "C, no approval of a caller in the domain of reports: the key is lost", two(erased, "app")),
    ("free", "C, free items: the key shows", shows(twice, "again")),
    ("item kid", "C, items of this key: a response opens on a test with another key", two(two_keys, "item")),
    ("turns kid", "C, turns of this key: a response of another key opens", two(two_keys, "turns")),
    ("turns kz", "C, turns on the slots of the mask: a sum on the key shows", some(slots_differ, "list")),
    ("kz at each", "C, the same at each position", some(slots_differ, "chain")),
    ("coin blind", "C, the blind on the coin: a response leaves on a false coin", two(false_coin)),
    ("showing", "C, the showing: an absent holder tells a true guess from a false one", two(oracle)),
    ("own point", "C, the own point: a refused response opens", two(false_number, "")),
    ("each position", "C, the own point at each position: the same", two(false_number, "second")),
    ("P count", "C, f + 1 values: the same", two(false_number, "long")),
    ("P in d3", "C, all values in d_3: the same", two(false_number, "bent")),
    ("own profile", "D, the own profile: a taker stores a false point", two(taker, "profile")),
    ("givers", "D, 2f + 1 givers: the same", two(taker, "few")),
    ("givers once", "D, each giver once: the same", two(taker, "repeat")),
    ("disjoint", "D, givers and takers apart: the same", two(taker, "both")),
    ("repair key", "D, a giver tests rho and t: a taker stores under another key", two(taker, "key")),
    ("late repair", "D, no repair below a trigger: early and late reads give the key", shows(late, "seat")),
    ("note key", "D, a taker notes the key at Join: the same", shows(late, "open")),
    ("giver pass", "D, the pass of givers: the same", shows(late, "give")),
    ("giver pass, taker pass", "D, the passes of givers and takers: a taker stores a false point", two(taker, "slice")),
    ("own hash", "D, the own hash: the same", two(taker, "hash")),
    ("late weights", "D, the hashes in g_1: the same", two(taker, "early")),
    ("giver macs", "D, the MACs of all givers: the same", two(taker, "macs")),
    ("W test", "D, the test of W: the same", two(taker, "V")),
    ("not stored", "D, a stored name stays: a reader replaces a true point", two(replaced)),
    ("source", "refresh, the source is the own description: all store a false key", two(source)),
    ("order rises", "refresh, a higher order: early and late reads give the key", shows(reads, "order")),
    ("same profile", "refresh, the same profile: the same", shows(reads, "profile")),
    ("same key", "refresh, the same rho and t: the same", shows(reads, "key")),
    ("bridges, size", "refresh, 2f + 1 bridges, at both places: the same", shows(reads, "few")),
    ("bridges once, set once", "refresh, each bridge once, at both places: the same", shows(reads, "repeat")),
    ("birth", "refresh, the rule on births: a failed run shows a sum on the key", some(born_late)),
    ("F0 sums", "refresh, the old batch sums the stored wires: a planted point moves the key", two(moved_false, "sums")),
    ("F0 sums", "refresh, the same with no corrupt newcomer, through two bridges that are read after the trigger of another move", two(exposed)),
    ("both macs", "refresh, double MACs: a planted point moves the key", two(moved_false, "macs")),
    ("mac ends", "refresh, their ends in order: the same", two(moved_false, "ends")),
    ("old pass", "refresh, the pass of the old batch: the same", two(moved_false, "F0")),
    ("bridge pass", "refresh, the pass of the new batch at a bridge: a failed run and later reads give a sum on the key", some(reads, "blind")),
    ("bridge pass", "refresh, the same pass: beside two corrupt newcomers a false slice moves the key", two(sliced)),
    ("new pass, bridge pass", "refresh, the passes of all new places: a false point is stored", two(moved_false, "slice")),
    ("old pads", "refresh, old pads: early and late reads give the key", shows(reads, "")),
    ("new pads", "refresh, new pads: the same", shows(reads, "")),
    ("ring in a pad", "refresh, the ring in the label of a pad: the same reads give sums on the key", some(reads, "")),
    ("shift once", "refresh, the shift once: a false shift passes", two(moved_false, "twice")),
    ("blind", "refresh, the blind: the same", two(moved_false, "bare")),
    ("e once", "refresh, the last sum once: the same", two(moved_false, "again")),
    ("e in g2", "refresh, the last sum in g_2: the same", two(moved_false, "split")),
    ("last macs", "refresh, the MACs of the last list: the same", two(moved_false, "bent")),
    ("last point", "refresh, the own point in the last list: the same", two(last_point)),
    ("zero", "refresh, the test for zero: the same", two(moved_false, "zero")),
    ("write first", "refresh, the write before the echo: under T sound places store", two(erased, "write")),
    ("mark L", "refresh, the set from the store: the same", two(erased, "L")),
    ("mark macs", "refresh, the MACs of the mark: the same", two(erased, "macs")),
    ("marked", "refresh, a report needs the mark: the same", two(erased, "unmarked")),
    ("trigger key", "refresh, the key of a trigger is formed: the key is lost", two(erased, "key")),
    ("trigger domain", "refresh, the domain of a trigger: the same", two(erased, "domain")),
    ("signed order", "refresh, the order from the report: the same", two(erased, "order")),
    ("own key only", "refresh, a trigger erases places of its key only: another key is lost", two(erased, "other")),
    ("erase runs", "refresh, pair keys go: early and late reads give the key", shows(reads, "")),
    ("erase moves", "refresh, a move goes with its old place: the same", shows(reads, "failed")),
    ("erase arrivals", "refresh, a move goes with its new place: one read beside two corrupt newcomers gives the key", shows(abandoned)),
    ("abandon", "refresh, no erasure on a word after the echo: the key is lost", two(erased, "abandon")),
    ("keep repair", "refresh, nor after a repair: under T sound places store", two(erased, "seat")))
IDLE = (
    ("one list", "one list of runs in key generation", two(generate, "runs")), ("rank read", "the rank of a run that is read", two(known_keys, "rank")),
    ("own runs", "runs of the own place alone", two(reads, "swap")), ("kz", "slots of the mask from the profile alone", two(short, "kz") + two(unlisted)),
    ("load holders", "L inside the holders of a load", two(slots_differ, "holders")), ("turn degree", "the degree of a set of turns under T", two(slots_differ, "degree")),
    ("turns in d1", "the set of turns in d_1", two(names_in_d1, "turns")), ("runs in d1", "the list of runs in d_1", two(names_in_d1, "runs")),
    ("V once", "V once", two(taker, "old hash") + two(taker, "new hash")), ("taker pass", "the pass of takers alone", two(taker, "slice") + two(taker, "held")),
    ("bridges", "the count of bridges alone", two(reads, "few")), ("new pass", "the pass of a place outside O alone", two(moved_false, "slice")),
    ("erase run", "the erasure at the end of the last step", two(reads, "")), ("T stored", "T places in the set of a report", two(erased, "small")))
controls(check, TABLE, IDLE, (calm(1), calm(3), play(generate, "whole")), Forms)
half = [bool(p(Forms(i, [r]))) for rules, _, plays in TABLE if ", " in rules for r in rules.split(", ") for i, p in enumerate(plays)]
check("plays of rows with two rules that work with only one of them dropped: %d of %d" % (sum(half), len(half)), not any(half))
check("wins of rows that name the key in which the view fixes all four coefficients: %d of %d" % (sum(WHOLE), len(WHOLE)), WHOLE and all(WHOLE))
print("   sums on the key, of five, in rows that name sums: " + ", ".join("%s %s" % x for x in SUMS.items()))
print("   %d rows with plays, and %d with no play found" % (len(TABLE), len(IDLE)))
sys.exit(1 if AR.bad else 0)
