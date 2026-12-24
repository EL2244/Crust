# Lemma 3 of proofs/adaptive-quantum-erasure.md: all schedules of two honest parties and a network, and of three parties of which one may fall.
# Run: python3 adaptive-erasure-schedules.py
# A run draws an ephemeral key, sends a ciphertext, receives one and uses its pair key. The network orders the steps and
# delivers true or false keys and ciphertexts. A secret is tested once its coins and its decapsulation key are gone, unless a use read it before.
# No KEM runs. Keys, ciphertexts and secrets are names, signatures and tags are ideal, and the search keeps the books of section 3.
# A use is open if each secret under the key is the network's own, or still has its coins or its decapsulation key.
import sys
sys.setrecursionlimit(100000)
ADV = "adv"

def search(runs, keys_true, cts_true, halves, wait, erase_dk=True, coins_at="send", ctx_keys=True, names_both=True, task=False):
    """runs: list of (party, ordinal). halves(p) lists the halves that party p's key reads. wait(p): p uses its key only on the peer's tag.
    Returns (firm uses, loose uses, pairs of a state and a loose run with a peer that has received on an equal context,
    such pairs whose use was open, uses that meet the premise of part (a) or (b) and miss its claim), over all visited states."""
    R = range(len(runs))
    peer = lambda r: [x for x in R if runs[x][0] != runs[r][0]]
    seen, out = set(), [0, 0, 0, 0, 0]
    coins_gone = lambda s, r: s[r][0] >= (2 if coins_at == "send" else 4 if coins_at == "use" else 9)
    key_gone = lambda s, r: erase_dk and s[r][0] >= 3

    def ctx(s, r):  # (own key, peer key, own ciphertext, received ciphertext); a ciphertext is named by its run
        to, got = s[r][1], s[r][2]
        return (r, to, r, got)

    def equal(s, r, x):
        a, b = ctx(s, r), ctx(s, x)
        return a[2] == b[3] and a[3] == b[2] and (not ctx_keys or (a[0] == b[1] and a[1] == b[0]))

    def settle(s, tested, shown):
        t = set(tested)
        for r in R:
            to = s[r][1]
            if s[r][0] >= 2 and to != ADV and r not in shown and coins_gone(s, r) and key_gone(s, to):
                t.add(r)
        return frozenset(t)

    def reads(s, r):  # honest secrets under the key of run r
        got, v = s[r][2], []
        if "own" in halves(runs[r][0]) and s[r][1] != ADV:
            v.append(r)
        if "got" in halves(runs[r][0]) and got != ADV and s[got][1] == r:
            v.append(got)
        return v

    def go(s, tested, shown, loose):
        if (s, tested, shown, loose) in seen:
            return
        seen.add((s, tested, shown, loose))
        for r, is_open in loose:
            if any(s[x][0] >= 3 and equal(s, r, x) for x in peer(r)):
                out[2] += 1
                out[3] += is_open
        for r in R:
            st, to, got = s[r]
            nxt = []
            if st == 0:
                nxt = [(1, None, None)]
            elif st == 1:
                nxt = [(2, x, None) for x in peer(r) if s[x][0] >= 1] + ([] if keys_true else [(2, ADV, None)])
            elif st == 2:
                true = [x for x in peer(r) if s[x][0] >= 2]
                if cts_true:
                    nxt = [(3, to, x) for x in true if s[x][1] == r and (not names_both or x == to)]
                else:
                    nxt = [(3, to, x) for x in true] + [(3, to, ADV)]
            elif st == 3:
                if wait(runs[r][0]):  # a tag that no forger makes: the peer has received this run's own ciphertext, on the same context
                    ok = to != ADV and s[to][0] >= 3 and s[to][2] == r and (s[to][1] == r and got == to if task else equal(s, r, to))
                    if not ok:
                        continue
                nxt = [(4, to, got)]
            for n in nxt:
                s2 = s[:r] + (n,) + s[r + 1:]
                t2, sh2, l2 = settle(s2, tested, shown), shown, loose
                if n[0] == 4:
                    v = reads(s2, r)
                    if any(x in t2 for x in v):
                        out[0] += 1
                    else:
                        out[1] += 1
                        l2 = loose | {(r, all(not coins_gone(s2, x) or not key_gone(s2, s2[x][1]) for x in v))}
                    out[4] += got in v and s2[got][0] < 4 and got not in t2 or r in v and s2[to][0] >= 3 and r not in t2
                    sh2 = shown | frozenset(x for x in v if x not in t2)
                go(s2, t2, sh2, l2)

    go(tuple((0, None, None) for _ in R), frozenset(), frozenset(), frozenset())
    return tuple(out)

one, two = [("i", 0), ("j", 0)], [("i", 0), ("i", 1), ("j", 0), ("j", 1)]
both, never, always = (lambda p: ("own", "got")), (lambda p: False), (lambda p: True)
def line(name, r, want):
    ok = {"lemma": r[0] > 0 and r[2] == r[4] == 0, "lemma, none loose": r[0] > 0 and r[1] == r[4] == 0, "never equal": r[0] > 0 and r[2] == 0, "none loose": r[0] > 0 and r[1] == 0,
          "control": r[3] > 0, "control loose": r[1] > 0}[want]
    word = ("fails as wanted" if ok else "DID NOT FAIL") if want.startswith("control") else ("pass" if ok else "FAIL")
    more = "  misses of (a), (b) %2d" % r[4] if want.startswith("lemma") or r[4] and want == "control" else ""
    print("%-66s firm %6d  loose %6d  loose on equal contexts %2d, open %2d%s  %s" % ((name,) + r[:4] + (more, word)))
    assert ok
for runs, tag in ((one, "one run each"), (two, "two runs each")):
    line("A1, two halves, " + tag, search(runs, True, False, both, never), "lemma")
    line("A2, two halves, " + tag, search(runs, False, False, both, never), "lemma")
    line("A3, two halves, " + tag, search(runs, True, True, both, never), "lemma, none loose")
    echo = lambda p: ("own",) if p == "i" else ("got",)
    line("an echo in place of a half (j can be loose), " + tag, search(runs, False, False, echo, lambda p: p == "i"), "never equal")
    line("changing committees, coins kept to the task, " + tag, search(runs, True, False, both, always, coins_at="use", task=True), "none loose")
half = search(one, True, True, lambda p: ("got",) if p == "i" else ("own",), lambda p: p == "j")
line("one half, j reads on a message of i", half, "none loose")
line("control: the decapsulation key lasts", search(one, True, True, both, never, erase_dk=False), "control")
line("control: coins are kept for good", search(one, True, True, both, never, coins_at="never"), "control")
line("control: the sender pads under what it sent", search(one, True, True, lambda p: ("own",) if p == "i" else ("got",), never), "control")
line("control: coins kept to the task, no tags", search(one, True, True, both, never, coins_at="use"), "control")
line("control: A3 with no name of the sender's own key", search(two, True, True, both, never, names_both=False), "control loose")

def three(own_pair=True, tested_at=3):
    """Three parties under (A1), one run each. The network may hand a party a copy of a ciphertext in another's name, one party may fall, and two keys are used.
    Counts the states in which a loose key meets an equal context, an opened key is the receiver of a tested secret, or a firm key between
    two honest parties has only tested terms that are known, were shown or lie under a live key."""
    P, seen, bad = range(3), set(), [0, 0, 0]
    up = lambda t, i, v: t[:i] + (v,) + t[i + 1:]
    def settle(st, tested, shown, fell):
        return tested | frozenset((a, b) for a in P for b in P if a != b and st[a] >= 2 and st[b] >= tested_at and (a, b) not in shown and fell not in (a, b))
    def go(st, got, used, tested, shown, fell, leaked, loose):
        if (st, got, used, tested, shown, fell, leaked, loose) in seen:
            return
        seen.add((st, got, used, tested, shown, fell, leaked, loose))
        terms = lambda i, j: [(i, j)] + ([got[i][j]] if got[i][j] else [])
        firm = lambda i, j: any(x in tested and (not own_pair or set(x) == {i, j}) for x in terms(i, j))
        bad[0] += any(got[i][j] == (j, i) and got[j][i] == (i, j) for i, j in loose)
        bad[1] += any(x[1] == fell for x in tested & leaked)
        bad[2] += any(fell not in (i, j) and firm(i, j) and all(x in leaked or x in shown or st[x[1]] < 3 for x in terms(i, j) if x in tested) for i, j in used)
        for i in P:
            if i == fell:
                continue
            o = [j for j in P if j != i]
            if st[i] == 1:
                go(up(st, i, 2), got, used, settle(up(st, i, 2), tested, shown, fell), shown, fell, leaked, loose)
            elif st[i] == 2:
                av = [None] + [(a, i) for a in o if st[a] >= 2]
                for g in ((x, y) for x in av for y in av):
                    row = tuple(dict(zip(o, g)).get(j) for j in P)
                    go(up(st, i, 3), up(got, i, row), used, settle(up(st, i, 3), tested, shown, fell), shown, fell, leaked, loose)
            else:
                for j in o:
                    if (i, j) not in used and len(used) < 2:
                        go(st, got, used | {(i, j)}, tested, shown | frozenset(x for x in terms(i, j) if x not in tested), fell, leaked,
                           loose if j == fell or firm(i, j) else loose | {(i, j)})
            if fell is None and i == 0:  # the three parties are alike; a fall shows the secrets sent and, by the live key, those received
                sh = shown | frozenset(x for a in o for x in ((a, i), (i, a)) if x not in tested)
                go(st, got, used, tested, sh, i, frozenset([(i, j) for j in o if st[i] == 2] + [(j, i) for j in o if st[i] <= 2]), loose)
    go((1, 1, 1), ((None,) * 3,) * 3, frozenset(), frozenset(), frozenset(), None, frozenset(), frozenset())
    return len(seen), bad
n, bad = three()
assert bad == [0, 0, 0]
print("three parties, %d states: no loose key on an equal context, no opened key under a tested secret, a hidden term in each firm key: pass" % n)
for name, k, rule in (("the decapsulation key lasts, loose keys", 0, dict(tested_at=4)), ("a test before the key is erased, opened keys", 1, dict(tested_at=2)),
                      ("a test before the key is erased, firm keys", 2, dict(tested_at=2)), ("a tested secret of another pair makes a key firm", 2, dict(own_pair=False))):
    bad = three(**rule)[1][k]
    print("control: %s:" % name, "fails as wanted in %d states" % bad if bad else "DID NOT FAIL")
    assert bad
