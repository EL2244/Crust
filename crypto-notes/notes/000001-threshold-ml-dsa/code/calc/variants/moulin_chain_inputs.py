"""Majority Moulin on a chain (proofs/adaptive-moulin-majority-ahead.md, section 10): parties that take messages, at small size, and plays for the rows of Tables A to C.

Run:  python3 moulin_chain_inputs.py   (about two minutes)

The plays are the moves of Table 4 in section 12 of that file, and one on vote keys that are read late. Each runs under all rules, where it must fail, and with the rules of its row dropped, where a line counts the plays that work.
Real: places, operators, clients and coordinators (modules _moulin_chain_*.py) take messages and make the named tests, on views, lists, names, words, requests, answers, claims, repair and erasure.
Ideal: key generation, resharing, signing, Comb, hashes, the KEM, signatures and the channels between operators. Votes are signed and counted, with no consensus behind them.
Left out: forms in bytes, clocks, the late digest, the sorting of lines, malformed keys, Table D but for the rates of answers, and section 10 of specs/moulin-majority-ahead.md.
Channels serve only the plays on blame. There the coordinator runs one round, and the name of a channel holds no fresh bytes of the place.
Shares and rows are linear forms over a small field, one value stands for the key, and the rank of the view decides whether a key shows. An epoch has 8 blocks and the gap is 2.
A play has lists of four with at most one fallen place each, or of seven with two, unless it says otherwise. The adversary also picks the lists that the chain names, and restarts places.
The key is lost if no sharing has f + 1 true rows at places that have not fallen and keep their keys.
A forgery is a valid signature under an entered key on a string that is no final block at a due height, or a false header that a client accepts.
The idle rows hold plays that fail even with their rule dropped, since another test or the bound on fallen places stops them.
"""
import sys

from _moulin_chain_more import *

P = lambda f, *a: lambda net: f(net, *a)
KEY, LOST, TWO, FORGED, STUCK, NAMED, LATE = "the key shows", "the key is lost", "two keys are entered", "a forgery", "the key cannot move", "an honest place is named", "a sound place gets no row"
LISTED = "a place that was listed by the rules gets no row"
TABLE = (
    ("quorum of votes", "A", KEY, [P(false_last, "few")]),
    ("distinct voters", "A", KEY, [P(false_last, "again")]),
    ("voters from the view", "A", KEY, [P(false_last, "keys")]),
    ("digest of a block", "A", KEY, [P(false_last, "digest")]),
    ("genesis digest", "A", KEY, [P(false_last, "genesis")]),
    ("last blocks by height", "A", KEY, [P(false_last, "height")]),
    ("a copy counts as fallen", "A", KEY, [replaced_next]),
    ("votes that finalize", "A", FORGED, [notarized]),
    ("parent digest", "A", FORGED, [P(false_parent, "parent")]),
    ("height from the bytes", "A", FORGED, [P(false_parent, "height")]),
    ("no gap", "A", LOST, [P(returns, True)]),
    ("first vote", "A", LOST, [P(returns, False)]),
    ("a committee", "A", LOST, [short_list]),
    ("list in the view", "A", STUCK, [false_list]),
    ("the name is sought with the keys", "A", LISTED, [copied]),
    ("the first list", "A", LISTED, [late_view]),
    ("one list", "A", LATE, [twin]),
    ("one list, the first list", "A", LOST, [carried]),
    ("setting of the keys", "A", STUCK, [P(second_chain, K2)]),
    ("one list, setting of the keys", "A", LOST, [P(second_chain, K1)]),
    ("the launch", "A", TWO, [early]),
    ("one name", "A", TWO, [P(names, "twice")]),
    ("names of the first committee", "A", TWO, [P(names, "other")]),
    ("T names", "A", TWO, [P(names, "few")]),
    ("T of the first committee", "A", TWO, [smaller]),
    ("distinct operators", "A", TWO, [P(names, "again"), P(words, "again")]),
    ("the operator of the line", "A", TWO, [P(names, "lines"), P(words, "lines")]),
    ("lines with keys", "A", TWO, [fillers]),
    ("kind of a word", "A", TWO, [P(words, "kind")]),
    ("a word holds the entered value", "A", TWO, [P(words, "early")]),
    ("f + 1 words", "A", TWO, [P(words, "one")]),
    ("words of one committee", "A", TWO, [P(words, "pooled")]),
    ("the committee in a word", "A", TWO, [P(names, "other"), P(words, "pooled")]),
    ("f of the committee of the words", "A", TWO, [P(words, "sizes")]),
    ("words from the view", "A", TWO, [P(words, "strangers")]),
    ("established at an entry on names", "A", FORGED, [P(planted, "")]),
    ("carried from a place that has not fallen", "A", FORGED, [carry]),
    ("carried on one setting", "A", FORGED, [P(across, "carry")]),
    ("the setting of the client", "A", FORGED, [P(across, "client")]),
    ("the key gives tr", "A", FORGED, [P(client, "key")]),
    ("a client forms the digest", "A", FORGED, [P(client, "digest")]),
    ("the bound on lists of genesis", "A", "a forgery; the key is lost", [P(genesis, "words"), P(genesis, "old")]),
    ("vote keys of past voters stay secret", "(V)", KEY, [old_votes]),
    ("own list, key generation on the target", "B", KEY, [P(false_keygen, "")]),
    ("batch under tr", "B", "a second key signs", [second_signs]),
    ("target", "B", KEY, [P(to_strangers, 0), P(to_strangers, 1)]),
    ("old side", "B", "the key is lost; a forgery", [from_strangers, P(planted, "old side")]),
    ("task under tr, erasure under tr", "B", LOST, [stray_moves]),
    ("final", "B", FORGED, [P(unsigned, "final")]),
    ("due", "B", FORGED, [P(unsigned, "due")]),
    ("message formed", "B", FORGED, [P(unsigned, "context"), P(unsigned, "digest")]),
    ("asks older committees", "B", LATE, [P(starved, "older")]),
    ("the link proves the asker", "B", LATE, [P(starved, "link")]),
    ("a request comes once", "B", "a sound place has no row after three rounds", [repeated]),
    ("a request comes once, no request after a newer one", "B", LATE, [P(starved, "replay")]),
    ("no request after a newer one", "B", "a sound place has no row after six rounds, on six rounds of held requests", [P(starved, "late", True, 6)]),
    ("once is counted by asker", "B", LATE, [P(starved, "copy")]),
    ("an answer names its asker", "B", LATE, [P(starved, "turned")]),
    ("an old party tests the key of its share", "B", LOST, [false_key]),
    ("rates by place", "B", LATE, [P(starved, "place")]),
    ("rates for each own place", "B", LATE, [P(starved, "machine")]),
    ("claims follow the latest request", "B", "a sound place has no row after six rounds, on six rounds of held answers", [reordered]),
    ("cells are kept", "B", LATE, [staggered]),
    ("one cell for each line", "B", LATE, [P(third, 6)]),
    ("cells go to a line of the own list", "B", KEY, [foreign_cell]),
    ("claims from the disk", "B", LOST, [P(unwritten, "shares"), P(unwritten, "rows")]),
    ("the link proves the holder", "B", LATE, [P(starved, "junk")]),
    ("claims count for the asked line", "B", LOST, [P(few, "old")]),
    ("claims serve the asker", "B", LOST, [shared]),
    ("T claims", "B", LOST, [P(few, "")]),
    ("T of the claimed committee", "B", LOST, [P(few, "sizes")]),
    ("distinct claimers, older claims go", "B", LOST, [P(few, "again")]),
    ("claims on one name", "B", LOST, [P(few, "names")]),
    ("claims on one tr", "B", FORGED, [P(planted, "claim")]),
    ("a sheet hashes to its name", "B", "a false share is stored", [P(false_sheet, "name")]),
    ("own committee has voted", "B", LOST, [P(before_vote, "own")]),
    ("the other has voted", "B", "the key is lost if the replaced list stops; it cannot move if this list stays", [P(before_vote, "other"), P(before_vote, "stays")]),
    ("a leaver erases as others do", "B", LOST, [P(leaver, 0)]),
    ("a place stays", "B", LOST, [P(leaver, 1)]),
    ("the note", "B", "a row outlives its committee", [P(left_over, "crash")]),
    ("the note goes last", "B", "a row outlives its committee", [P(left_over, "crash")]),
    ("no write after an erasure", "B", "a row outlives its committee", [P(left_over, "late")]),
    ("the link key of the coordinator", "B", NAMED, [P(blamed, "invitation"), P(blamed, "reply"), P(blamed, "old party")]),
    ("a channel names its coordinator", "B", NAMED, [P(blamed, "rank"), P(blamed, "own rank")]),
    ("a refusal sends nothing", "B", NAMED, [P(blamed, "refusal")]),
    ("the link key of the line", "C", NAMED, [P(blamed, "link")]),
    ("a channel for each run", "C", NAMED, [P(blamed, "run")]),
    ("a channel for each number", "C", NAMED, [P(blamed, "number")]),
    ("no finding from outside", "C", NAMED, [P(blamed, "outside")]),
    ("findings by place", "C", NAMED, [P(stale, "name")]),
    ("a number is read on its side", "C", NAMED, [P(blamed, "side")]),
    ("a place that is left out lowers no threshold", "C", NAMED, [P(stale, "out")]),
)
IDLE = [(r, r, p) for r, p in (
    ("no return as next", [P(again, "returns")]),
    ("both keys", [foreign_link]),
    ("words from voters", [P(words, "next")]),
    ("established at an entry on words", [later_planted]),
    ("one entry", [P(words, "second")]),
    ("an entry erases shares in memory", [P(again, "entry")]),
    ("own list", [P(false_keygen, ""), P(to_strangers, 1)]),
    ("key generation on the target", [P(false_keygen, ""), P(false_keygen, "next")]),
    ("key generation before tr", [P(again, "keygen")]),
    ("newest target", [P(again, "older")]),
    ("old side has voted", [P(again, "next")]),
    ("shares in memory serve once", [P(again, "memory"), P(again, "entry")]),
    ("task under tr", [stray_moves]),
    ("erasure under tr", [stray_moves]),
    ("f + 1 claims to want", [P(false_sheet, "own")]),
    ("distinct claimers", [P(few, "again")]),
    ("older claims go", [P(few, "again")]),
)]


def honest(plan, bad=(), launch=1, how=""):
    """The key goes through the plan. One sound place misses each resharing. Each last block is signed and accepted, three rounds repair, old places erase, and no claim fails."""
    def run(net):
        w = World(net, plan, launch)
        [w.fall(*x) for x in bad]
        less = lambda k: "".join(l[0] for l in w.lists[k] if l[1])[:-1] if sum(bool(l[1]) for l in w.lists[k]) > sizes(w.lists[k])[0] else "".join(l[0] for l in w.lists[k] if l[1])
        w.launch(k := plan[launch], less(k))
        name, ok, signed, held = w.name, True, 0, [k]
        for e in range(launch, len(plan) - 1):
            for h in range(e * E + 1, e * E + 4):
                w.see(h), w.asks(w.honest())
            ok &= all(w.holds(p, name) for p in w.of(k) if not p.corrupt) and all(p.gone for x in held[:-1] for p in w.of(x) if not p.corrupt)
            new, moved = plan[e + 1], None
            if new not in held:
                if how == "carry":
                    [w.op[new, p.name].carry(w.op[k, p.name]) for p in w.of(new) if (k, p.name) in w.op]
                w.see(e * E + 4), w.join(new, k)
                moved = w.move(k, less(k), new, less(new), name, w.pk)
                ok &= bool(moved)
            if how == "restart":
                [p.start(view=False) for p in w.honest()]
            h = e * E + E - 1
            w.see(h - 1)
            for p in w.honest() if how == "votes" else ():
                p.from_peer(block=w.blocks[h], votes=w.signed(w.blocks[h], w.lists[plan[e]], less(plan[e])))
            w.see(h)
            sig = w.sign(k, less(k), name, h)
            op = next(w.op[k, p.name] for p in w.of(k) if not p.corrupt)
            signed += bool(Client(net, w.setting, op.hand(pk=w.pk, setting=w.setting)).accept(header=w.blocks[h], sig=sig))
            if moved:
                k, name, held = new, moved, held + [new]
            ok &= not w.lost()
        lead = Lead(next(p for p in w.of(k) if not p.corrupt))
        if sizes(w.lists[k])[1] == 2:
            r = lead.begin(w.desc(k))
            [lead.take(**send(p, lead, r, p.i, p.channel(**lead.invitation(r, p.i)))) for p in w.of(k)]
            ok &= all(r in p.links and p.reply(run=r, tag=(t := H("true tag", r, p.i)), sig=net.sign(lead.p.keys.sk, "reply", r, p.i, t)) is None for p in w.of(k))
            [lead.take(**m) for m in points(w, lead, r, k, k, True)], lead.decode(r)
        print("%s, fallen %d, %s: %d signatures accepted; named %s; refusals: %s" % (" ".join(plan), len(bad), how or "plain", signed, sorted(lead.named(w.desc(k))), sorted({r for _, _, r in net.refused})), flush=True)
        return ok and signed == len(plan) - 1 - launch and len(w.entered()) == 1 and not (w.shows() or w.false_row() or framed_in(w, lead, k))
    return run


def walk(seed, steps=120, drop=()):
    """Random steps of the adversary, on a chain whose first committee returns. After each step one key is entered, it is not lost, and each stored row is true.
    The walks hold one key and honest targets, so they test neither entries nor secrecy."""
    net = Net(seed, drop)
    plan = [K0, K1, K2, K1, K3]
    w, rng = begun(net, (), plan, S2="abc"), net.rng
    pick = lambda xs, n=1: [xs[i] for i in rng.choice(len(xs), min(n, len(xs)), replace=False)]
    made, held, tip, count = {K1: [w.name]}, [], 8, defaultdict(int)
    for _ in range(steps):
        act, ps = int(rng.integers(9)), pick(w.of(pick([K1, K2, K3])[0]), int(rng.integers(1, 5)))
        if act == 0:
            tip = min(tip + int(rng.integers(1, 5)), len(w.blocks) - 1)
        if act <= 1:
            w.see(tip, ps)
        if act in (2, 3):
            k, = pick(list(made))
            held += w.asks(ps, [k], lambda p, q, m: w.claim(q, p, m, [(dsc(w.desc(k)), n, tr_of(w.pk)) for n in made[k]]) if rng.random() < 0.8 else None, hold=True)
        if act == 4:
            w.hand([held.pop(int(rng.integers(len(held)))) for _ in range(min(len(held), 12))])
        if act == 5:
            old, new = pick(list(made))[0], K2 if tip < 23 else K3
            if len(made.get(new, ())) < 2 and (n := w.move(old, pick(list(old), 3), new, pick(list(new), int(rng.integers(3, 5))), pick(made[old])[0], w.pk, write=False)):
                made.setdefault(new, []).append(n)
                [p.write() for p in pick(w.of(new), int(rng.integers(1, 4)))], [p.ram.clear() for p in w.of(new)]
        if act == 6:
            [w.op[k, p.name].carry(w.op[x, p.name]) for k, x in ((K2, K1), (K3, K2)) for p in w.of(k) if (x, p.name) in w.op], w.join(*pick([(K2, K1), (K3, K1), (K3, K2)])[0])
        if act == 7:
            w.fall(*pick([x for x in w.p if x[0] != K0])[0])
        if act == 8:
            [p.start(view=bool(rng.integers(2))) for p in ps[:1] if not p.corrupt]
            w.see(tip, ps[:1])
        if w.lost() or len(w.entered()) > 1 or w.false_row():
            return False, count
    count.update(moves=sum(map(len, made.values())) - 1, erased=sum(p.gone for p in w.honest()), fallen=sum(p.corrupt for p in w.p.values()))
    return not w.shows(), count


def asked(net):
    """The committees that a place of the last list asks once the key has reached it, and then after a restart, which clears its claims."""
    w = joined(net, ())
    name = w.move(K1, "abc", K2, "abce", w.name, w.pk)
    w.see(16), w.join(K3, K2), w.move(K2, "abe", K3, "abef", name, w.pk)
    w.see(24), w.asks(w.honest())
    p = w.p[K3, "f"]
    return len(p.askable()), len(p.start() or p.askable()), len(p.votes())


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    S1, S2, S3 = "abcdefg", "abcdehi", "abCdefg2"
    runs = [honest(PLAN + [K3]), honest(PLAN + [K3], ((K1, "a"), (K2, "b"), (K3, "a")), how="carry"), honest([K1, K2, K3, K3], ((K1, "b"),), 0, "votes"), honest(PLAN + [K3], ((K2, "a"),), how="restart"),
            honest([K0, K1, K2, K1, K3, K3], ((K1, "a"),), how="votes"), honest([K0, K1, S1, K2, S2, S2], ((S1, "a"), (S1, "b"), (S2, "a"), (S2, "b"))), honest([K0, S1, S3, S3], ((S3, "a"),))]
    controls(check, [(r, "%s %s: %s" % (t, r, x), p) for r, t, x, p in TABLE], IDLE, runs)
    walks = [walk(i) for i in range(100)]
    check("random walks in which no claim fails: %d of 100, with %d resharings, %d erasures and %d falls" % (sum(x for x, _ in walks), *(sum(c[k] for _, c in walks) for k in ("moves", "erased", "fallen"))), all(x for x, _ in walks))
    check("control: some walk fails without each of three rules and one pair on claims and votes", all(any(not walk(i, drop=r.split(", "))[0] for i in range(100)) for r in ("T claims", "first vote", "claims on one name", "distinct claimers, older claims go")))
    moves = (("rates by place", "place"), ("rates for each own place", "machine"), ("the link proves the asker", "link"), ("a request comes once, no request after a newer one", "replay"), ("no request after a newer one", "late"),
             ("once is counted by asker", "copy"), ("an answer names its asker", "turned"), ("the link proves the holder", "junk"))
    check("control: eight plays on requests and rates fail with the rule dropped and the move left out", not any(starved(Net(0, r.split(", ")), how, False, 3) for r, how in moves))
    for r, play in (("a request comes once", repeated), ("no request after a newer one", lambda net, n: starved(net, "late", True, n)), ("claims follow the latest request", reordered)):
        print("delay without the rule %s: the row comes in round %d, and in round %d under all rules" % (r, *(next(n for n in range(1, 9) if not play(Net(0, drop), n)) for drop in ([r], []))))
    pairs = [(r.split(", "), ps) for r, _, _, ps in TABLE if r in ("one list, the first list", "one list, setting of the keys", "a request comes once, no request after a newer one")]
    check("control: the plays of three rows on lists and requests that join two rules fail with either rule dropped alone", len(pairs) == 3 and not any(p(Net(0, [x])) for r, ps in pairs for x in r for p in ps))
    kept = [(r.split(", "), {x for _, _, x in n.refused}) for r, _, _, ps in TABLE for i, p in enumerate(ps) for n in [Net(i)] for _ in [p(n)]]
    print("under all rules the rule of the row refused in %d plays" % sum(bool(set(r) & x) for r, x in kept))
    print("honest run in which a holder lies outside the set of the resharing: all sound places hold their rows after three rounds: %s" % (not third(Net(0))))
    print("a place asks %d committee, and after a restart %d, of %d that have voted" % asked(Net(0)))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[3]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
