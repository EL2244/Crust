"""The late-binding form of Rime on a ramp, with parties that take messages (proofs/rime-wider-adaptive.md, Tables 3 to 6): honest runs for a stock verifier, one play for each part of Table 7, and the moves that the text leaves outside its premises.

Run: python3 late_ramp_inputs.py     (about four minutes)
The toy runs at 5 of 7 with two falls and four attempts in a session, on rows of its own, with B and the table of the all-live row 5 of 9. No theorem covers these rows.
Real: vectors of the sizes of ML-DSA-65, veils, pads, masks, steering, the key check, the accept test and a stock verifier.
Ideal: links, the KEM, and key generation after its second round. Pieces are integers, a rest is the whole share, SHAKE256 serves for H and rounded normals for Sample. Time is a counter, and memory is a list of what a process keeps.
The coordinator of a play is corrupt unless it says so. A play must fail under all rules and work with the rules of its line dropped.
"Waived" means that a stock verifier took a signature on the approved message, from an attempt whose release is waived.
"""
import sys
from _inputs_kit import controls
from _late_ramp_plays import *
from _late_ramp_plays import TRICKS
from _late_ramp_group import _mldsa
checks = []
def say(text, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", text, flush=True)


def honest(r, v, clock, count=21):
    """All are honest. Each set of five signs, offers are made ahead, replies to Commit are lost, for good or until they are sent again, and some sessions wait before Respond, for less than the limit of the clock."""
    def run(net):
        G, n = Group(net, r, v, C=(), clock=clock, store=True), 0
        net.refused.clear()      # a key that failed its check was made again
        again = dict(commit=lambda u, got: [G.seal(j, u.send("commit", j, q)) for j, q in u.q.items()])
        for n, S in enumerate(list(combinations(ALL, T))[:count]):
            msg = b"message %d" % n
            G.approve(msg)
            n % 5 or Run(G, G.co, S, msg, dict(commit=lambda u, got: got[1:])).all()
            ahead = [Run(G, G.lead(), S, msg) for _ in range(2 * (n % 2))]
            [u.go(1 + n % 4 // 2) for u in ahead]
            net.now += 300      # only the time from Reveal counts
            sigs = [sig for u in reversed(ahead) if (sig := u.all())]
            slow = dict(flag=lambda u, got: (setattr(net, "now", net.now + 80), got)[1])
            if not (all(_mldsa.stock_verify(ps, G.g["pk"], b"", msg, s) for s in sigs) and (sigs or signs(G, msg=msg, tries=30, S=S, hooks=again if n % 4 else slow))):
                return False
        print("     first byte %d, version %d%s: signatures on %d messages verify" % (r["name"][0], v, ", with the clock" * clock, n + 1), flush=True)
        return {x for _, _, x in net.refused} <= {"silence"} and G.co.blamed is None and not any(x[1] for x in releases(G).values())
    return run


def walk(net, how, v=2, r=PLAIN, moves=24):
    """A lying coordinator opens sessions, leads some signers to other sums or holds them back, lists digests of its own at honest places, ends states, lets parties fall where the premise allows it, and asks for one or two attempts with values that it holds or can form."""
    G, g, open_ = Group(net, r, v, C=(1, 2) if how == "start" else (1,) if net.rng.random() < 0.5 else (), clock=how == "delayed"), net.rng, []
    owed = []      # parties whose fall would close a label
    one = lambda xs: xs[g.integers(len(xs))]
    for move in range(moves):
        S = sorted(g.choice(list(ALL), T, replace=False).tolist()) if g.random() < 0.3 else S5
        u = Run(G, S=S)
        q, co = u.go(2), u.co
        made = {j: g.bytes(48) for j in S if j not in G.C and g.random() < 0.04}      # a digest of the adversary at an honest place
        if made:
            fake = lambda j: dict(cm=co.cm(G.g["gid"], j, made[j], co.tg), sw=g.bytes(len(co.total)))
            q = co.committed(replies=[G.seal(j, fake(j) if j in made else m) for j, m in u.got["commit"].items()], msg=MSG)
        odd, total = [one(S)] * (g.random() < 0.3) + [j for j in S if g.random() < 0.03], g.bytes(len(co.total))
        sid = co.ssid(r, G.g["gid"], co.mu, S, co.cms, total, co.tg, co.hds)
        u.sd, u.ms, u.odd, u.sid, u.asks = {j: dict(sd=sd, gates=g.bytes(32 * (T - 1))) for j, sd in made.items()}, {}, odd, sid, {j: q[j] | (dict(total=total) if j in odd else {}) for j in S}
        open_.append(u)
        for u in [x for x in open_ if g.random() < 0.8]:
            co, S = u.co, u.co.S
            u.sd |= {j: m for j in S if j not in u.sd and g.random() < 0.9 for m in [u.send("reveal", j, u.asks[j])] if m}
            if len(u.sd) < T:
                continue
            q = u.hear("reveal", u.sd)
            u.ms |= {j: m for j in S if j not in u.ms and g.random() < (0.6 if how == "memory" else 0.8) for m in [u.send("flag", j, q[j] | (dict(head=head(3, 0, u.sid)) if j in u.odd and j not in G.C else {}))] if m}
            ks = [k for k in range(K) if co.picked[k] and sum(not unpack(m["bits"], 1)[k] for m in u.ms.values()) <= 1]
            if len(u.ms) < T - 1 or not ks or g.random() < (0.9 if how in ("any", "delayed") and v == 2 and len(G.C) < 2 else 0.6):
                continue
            ks, ones = sorted({one(ks), one(ks)}), pack([1] * K, 1)
            toward = lambda j, l: cut(u.ms[j]["values"], 32)[[x for x in S if x != j].index(l)]
            def pair(j, l):
                if j in G.C:
                    return ones + co.value(G.p[j].keys[l], co.lb, co.tg, j, l, ones)
                if j in u.ms and unpack(u.ms[j]["bits"], 1)[ks].all():
                    return u.ms[j]["bits"] + toward(j, l)
                return one([u.ms[l]["bits"] + toward(l, j), ones + (toward(j, l) if j in u.ms else g.bytes(32))])
            done = {l for l in u.ms if l not in G.C and g.random() < (0.9 if unpack(u.ms[l]["bits"], 1)[ks].all() else 0.3) and u.send("respond", l, dict(head=head(4, 0, u.sid if l in u.odd else co.sid), ks=ks) | (dict(tags=b"".join(pair(j, l) for j in S if j != l)) if v == 2 else {}))}
            owed += list((set(S) - G.C - done) | set(u.odd)) * (len(set(S) - G.C - done - set(u.odd)) <= 1 - len(u.odd))
        net.now += 20
        for j in [one([j for j in owed if j not in G.C] or [j for u in open_ for j, x in u.ms.items() if j not in G.C and not unpack(x["bits"], 1)[:K].all()] or G.good[:5])] * (move % 8 == 7 and how != "start") + [j for j in G.named if j not in G.C]:
            for i in G.good:      # hosts drop the states that would bar the fall
                [G.p[i].drop(k[2]) for k, st in list(G.p[i].states.items()) if (how == "quiet" and i != j and k[0] > 1 and j in st["M"]) or (how == "memory" and i == j and k[0] == 2)]
            if how == "delayed" and j not in G.named:
                G.name(j)
            elif leak := G.fall(j, how):
                G.leak[j] = leak
    return G, list(releases(G).values())


def shows(G, rel):
    """The number of waived releases whose refused nonces all lie in the leaks."""
    return sum(all(G.leak.get(st["i"]) and nonce(G, G.leak[st["i"]], st["cm"], st["hds"], st["S"], k) is not None for st, k in x[3]) for x in rel if x[1])


P = lambda f, *a, **k: [lambda n: f(n, *a, **k)] * 2
E = lambda: P(waive, "true", BOUND, 3, "memory")
TABLE = (
    ("printed row", "row 2, a printed row: one response shows with no mask", P(alone)),
    ("version in the digest", "row 2, the version in the digest: all run version 1, and waived beside a quiet fall", P(waive, "bare")),
    ("whole reserve", "row 3, the whole reserve: a rest beyond the bound loads", P(long_rest)),
    ("version at the coordinator", "row 5, the version at the coordinator: an honest party is named", P(named)),
    ("no Commit of the base", "row 5, no Commit of the specification: one image shows", P(base_commit)),
    ("form of Respond", "row 5, no Respond of version 1 at version 2: waived beside a quiet fall", P(waive, "bare")),
    ("falls under all keys", "row 6, falls count under all keys: a forgery", P(ages, "keys")),
    ("one description for a seed", "row 6, one description for a seed: a forgery", P(ages, "seeds")),
    ("limit under the delay", "row 7, a limit under the delay: waived beside a delayed fall", P(late, "wait")),
    ("clock counts asleep", "row 7, the clock counts in suspension: the same", P(late, "asleep")),
    ("clock is its own", "row 7, the network cannot set the clock: the same", P(late, "skew")),
    ("link of a handle", "rows 8 and 10, the link of a handle: honest runs stall", P(resent, False)),
    ("link of a state", "row 8, the link of a state: the same", P(spoil)),
    ("handle at its place", "row 10, the own handle at its place: a difference of two images shows", P(twins, "place")),
    ("handle once", "row 10, a handle serves once: the same", P(twins, "again")),
    ("same request", "row 10, stored bytes for the same request only, beside a coordinator that lists a handle twice: signers reveal under another ssid, the session ends and nobody is named", P(stale)),
    ("cm reads the tag, pad reads the tag", "rows 11 and 14, digests and pads read the tag: after a fall each of two challenges reads the sum under the other tag, and one is answered", P(cross, 1) + P(cross, 2)),
    ("kept set", "row 12, the kept set: waived beside a quiet fall", P(swap)),
    ("clock before sd", "row 13, a reading before sd leaves: waived beside a delayed fall", P(late, "ack")),
    ("clock runs on", "row 13, no later step renews it: the same", P(late, "flag")),
    ("seeds", "row 14, seeds open their digests: bits come on a list with the true digest of a signer that has not revealed", P(early_bit)),
    ("own bit", "row 16, the own bit, at version 1: waived with no fall", P(own_bit, 1)),
    ("test of the clock", "row 17, the test of the clock: waived beside a delayed fall", P(late, "wait")),
    ("clock at arrival", "row 17, a reading once the request has arrived: the same", P(late, "wait")),
    ("test of values", "row 18, the test of values: waived beside a quiet fall", P(waive, "guess")),
    ("all values", "row 18, all T - 1 pairs: the same", P(waive, "short")),
    ("value reads lb", "row 18, a value reads lb, and not the tag alone: the same", P(other_sum, PLAIN, 2, "quiet")),
    ("value names the sender, value names the receiver", "row 18, a value names its ends: the same", P(waive, "mirror")),
    ("value reads the bits", "row 18, a value reads the bits: the same", P(waive, "raise_")),
    ("bits set", "row 18, the bits are set: the same", P(waive, "true")),
    ("each attempt", "row 18, at each listed attempt: the same", P(waive, "true", second=True)),
    ("tag at the coordinator", "row 22, seeds under the tag: an honest party is named", P(named)),
    ("values toward each signer", "row 24, the values toward each signer: honest runs stall", P(stalls)),
    ("silence names nobody", "row 25, an empty reply names nobody: an honest party is named", P(false_value)),
    ("version in the digest", "row 26, the version 3 in the digest: all run the form that erases nothing, and waived beside a read of memory after Flag", E()),
    ("source forgets", "row 27, a source that gives nothing back: waived beside a read of memory after Flag", E()),
    ("erase v, erase the bytes of Commit", "row 28, v and the bytes of Commit go: the same", E()),
    ("erase the bytes of Offer, erase the bytes of Commit", "row 28, the bytes of both steps go: the same", E()),
    ("covers, test of gates", "row 29, covers and the test of gates: the same", P(other_sum, BOUND, 3, "memory")),
    ("erase tk", "row 30, tk goes: the same", E()),
    ("erase refused nonces", "row 30, refused nonces go: the same", E()),
    ("erase both parts", "row 30, with their second parts and images: the same", E()),
    ("erase at a drop", "row 31, a state that is used up goes: the same", P(dropped, "seed")),
    ("erase at a drop", "row 31, a state that the host drops goes: the same", P(dropped, "host")),
    ("tag at the coordinator", "row 32, seeds under the tag: honest runs stall", P(stalls, BOUND, 3)),
    ("a false gate names nobody", "row 32, a seed that does not open names nobody: an honest party is named", P(false_value, BOUND, 3, "reveal", "gates")))
IDLE = (("cm reads the tag", "the tag in digests alone", P(cross, 1) + P(cross, 2)), ("pad reads the tag", "the tag in pads alone", P(cross, 1) + P(cross, 2)),
        ("own bit", "the own bit at version 2", P(own_bit, 2)),
        ("value names the sender", "the sender alone in a value", P(waive, "mirror")), ("value names the receiver", "the receiver alone in a value", P(waive, "mirror")),
        ("a failed value uses up", "one try for a state, at 300 guesses", P(waive, "guess", tries=300)),
        ("same request", "stored bytes for the same request only, for another coordinator", P(resent) + P(resent, False)),
        ("same request, link of a handle", "the same with no link, toward naming an honest party", P(resent)),
        ("erase v, erase the bytes of Offer", "the erasure of v and of the bytes of Offer", E()), ("erase the bytes of Commit", "the erasure of the bytes of Commit alone", E()),
        ("covers", "covers alone", P(other_sum, BOUND, 3, "memory")), ("test of gates", "the test of gates alone", P(other_sum, BOUND, 3, "memory")))
if __name__ == "__main__":
    controls(say, TABLE, IDLE, [honest(PLAIN, 1, False), honest(PLAIN, 2, False), honest(PLAIN, 2, True), honest(BOUND, 3, False)], World)
    print("rows with a play: %d; idle: %d" % (len(TABLE), len(IDLE)))
    count = lambda play, *a, **k: sum(bool(play(World(s), *a, **k)) for s in range(2))
    for text, n, other, m in (
            ("a fall while co-signers wait, at version 2 with the clock: waived", count(late, "loud"), "with a delayed fall", count(late, "wait")),
            ("a read of memory with no control while co-signers wait, at version 2 with the clock: waived", count(late, "read"), "with no read", count(late, "unread")),
            ("a quiet fall at version 1: waived", count(waive, "true", v=1), "at version 2", count(waive, "true")),
            ("a read of memory between Reveal and Flag, with erasure: waived", count(window), "once the host has dropped the state", count(dropped, "host")),
            ("a copy of a host between Offer and Commit: a difference of two images shows", count(twins, "copy"), "with no copy", count(twins, "again"))):
        say("outside the premises, under all rules, %s in %d of 2, and in %d %s" % (text, n, m, other), n and not m)
    say("under all rules, a false value toward one co-signer stops it alone and names nobody in %d of 2, and in %d with true values" % (n := count(singled), m := count(singled, False)), n and not m)
    for text, how, v, bad in (("Lemma 1, any falls, version 1", "any", 1, lambda o, w, x, _: not o or w != x), ("Lemma 1, any falls, version 2", "any", 2, lambda o, w, x, _: not o or w != x),
                              ("Corollary 4 (a), quiet falls", "quiet", 2, lambda o, w, x, _: w), ("Corollary 4 (b), delayed falls", "delayed", 2, lambda o, w, x, _: w),
                              ("Corollary 4 (c), falls at the start, version 1", "start", 1, lambda o, w, x, _: w)):
        got = [walk(World(s), how, v) for s in range(8)]
        rel = [x for _, xs in got for x in xs]
        one = all(len({(s["i"], s["tag"]) for s in G.net.states.values()}) == len(G.net.states) for G, _ in got)
        say("random walks, %s: the claim fails on %d of %d releases, %d waived, with %d falls" % (text, sum(bad(*x) for x in rel), len(rel), sum(x[1] for x in rel), sum(len(G.C) for G, _ in got)),
            one and rel and not any(bad(*x) for x in rel))
    got = [walk(World(s), "memory", 3, BOUND) for s in range(8)]
    live = sum(all(any(y["cm"] == st["cm"] for y in G.leak[st["i"]]["states"]) for st, _ in x[3]) for G, xs in got for x in xs if x[1])
    say("random walks with erasure, reads of memory outside the window: the refused nonces show on %d of %d waived releases (%d with the state in memory), among %d" % (
        n := sum(shows(*x) for x in got), w := sum(x[1] for _, xs in got for x in xs), live, sum(len(xs) for _, xs in got)), w and not n)
    for rule in ("erase refused nonces", "erase at a drop"):
        say("control: they show in some walk of 8 without the rule " + rule, any(shows(*walk(World(s, [rule]), "memory", 3, BOUND)) for s in range(8)))
    for rule, how, v in (("test of values", "quiet", 2), ("value reads lb", "quiet", 2), ("test of the clock", "delayed", 2), ("own bit", "start", 1)):
        say("control: some walk of 8 has a waived release without the rule " + rule, any(x[1] for s in range(8) for x in walk(World(s, [rule]), how, v)[1]))
    sys.exit(0 if all(checks) else 1)
