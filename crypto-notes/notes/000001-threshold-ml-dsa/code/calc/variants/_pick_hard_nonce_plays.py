"""Plays on a nonce (with the plays that carry the claim on copies) for pick_hard_toy.py."""
from itertools import product

from _pick_hard_plays import *


def ready(net, counts=(6, 6, 3), **k):
    w = World(net, counts=counts, **k); br, _ = w.pool(); w.approve(b"m")
    return w, br


at = lambda p, n: p.p["nonce"][n]
nums = lambda w, br: (w.free(br, "search"), w.free(br, "spare") or 0)


def divide(c, d):
    """The vector x with c x = d in the small ring modulo the modulus of responses, or None."""
    n = len(c); m = [[(1 if i >= j else -1) * int(c[(i - j) % n]) % MOD for j in range(n)] + [int(d[i]) % MOD] for i in range(n)]
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i]), None)
        if p is None:
            return None
        m[i], m[p] = m[p], m[i]; t = pow(m[i][i], -1, MOD); m[i] = [x * t % MOD for x in m[i]]
        m = [r if k == i else [(x - r[i] * y) % MOD for x, y in zip(r, m[i])] for k, r in enumerate(m)]
    return ML.centre(np.array([r[-1] for r in m]), MOD)


def two_commits(same):
    def play(net):
        w, br = ready(net, SMALL); side = w.fork(br, {1}); cms, cells = w.commit(br, 0); other = w.commit(side, 0)[0]
        w.reveal(br, 0, b"m", cms, cells); w.reveal({1: side[1]}, 0, b"m", cms if same else both(cms, {1: other[1]}), cells if same else (cells + 1) % CELLS)
        return shows(w, "two seeds under one pad", "two states on one latent")
    return play


def foreign_commitment(net):
    w, br = ready(net, SMALL); cms, cells = w.commit(br, 0)
    w.reveal(br, 0, b"m", both(cms, {1: H("pad-commit", br[0].p["sid"], 1, 0, bytes(32))}), cells)
    return shows(w, "a closed content with a foreign commitment")


def two_contents(net):
    """Each standing signer binds another message. The adversary adds what it is sent and takes off its own pads."""
    w, br = ready(net, SMALL); w.approve(b"n", (2,)); cms, cells = w.commit(br, 0); side = w.fork(br, ())
    a, b = w.reveal({0: br[0], 1: br[1]}, 0, b"m", cms, cells), w.reveal({0: side[0], 2: br[2]}, 0, b"n", cms, cells)
    seeds = w.seeds({0: a[0], 1: a[1], 2: b[2]})
    return all(H("pad-commit", br[0].p["sid"], h, 0, seeds[h]) == cms[h] for h in w.S) and shows(w, "a seed on a content that is not complete")


def two_lists(net):
    """The standing signers bind lists that differ at the place of the cheater. The seeds open, and both go on with other challenges."""
    w, br = ready(net, SMALL); cms, cells = w.commit(br, 0); side, sid = w.fork(br, ()), br[0].p["sid"]
    a, b = w.reveal({0: br[0], 1: br[1]}, 0, b"m", cms, cells), w.reveal({0: side[0], 2: br[2]}, 0, b"m", both(cms, {0: H("pad-commit", sid, 0, 0, OTHER)}), cells)
    seeds = w.seeds({0: a[0], 1: a[1], 2: b[2]})
    return bool(br[1].scores(n=0, round=2, seeds=seeds)) and bool(br[2].scores(n=0, round=2, seeds=both(seeds, {0: OTHER}))) and (at(br[1], 0)["c"][0] != at(br[2], 0)["c"][0]).any()


def replay_picks(net):
    """Nobody falls. Two signers with one process each bind two messages, all seeds show, and a later start of either one on its old bytes picks the message that is signed."""
    def branch(net, who):
        w = World(net, counts=(7, 7, 7)); w.approve(b"m"); w.approve(b"n"); br = {i: w.new(i) for i in w.S}; strings = {i: p.u for i, p in br.items()}
        w.pool(br); log, side, sid, held = list(w.log), w.fork(br, ()), br[0].p["sid"], []
        for n in range(7):
            cms, cells = w.commit(br, n); side[0].commit(n=n)
            a, b = w.reveal({0: br[0], 1: br[1]}, n, b"m", cms, cells, n, n), w.reveal({0: side[0], 2: br[2]}, n, b"n", cms, cells, n, n)
            held.append((cms, cells, w.seeds({0: a[0], 1: a[1], 2: b[2]})))
        if not all(H("pad-commit", sid, h, n, x[2][h]) == x[0][h] for n, x in enumerate(held) for h in w.S):
            return False
        p = w.replay(br[who], strings, log); use, msg = ({0: side[0], 1: p, 2: br[2]}, b"n") if who == 1 else ({0: br[0], 1: br[1], 2: p}, b"m")
        for n, (cms, cells, seeds) in enumerate(held):
            p.commit(n=n); w.reveal({who: p}, n, msg, cms, cells, n, n)
            live, picked = w.rounds(use, n, {i: q.scores(n=n, round=2, seeds=seeds) for i, q in use.items()}), w.picks(sid, n, msg, cells, seeds)
            if len(live) == 3 and any(w.core.combine(w1, ct, c, w.unlock(sid, n, live) + picked[0]) for w1, ct, c, _ in picked[1]):
                return True
        return False
    state = net.rng.bit_generator.state; first = branch(net, 1); net.rng.bit_generator.state = state      # the same past, and the other choice
    return first and branch(net, 2)


def same_seed(net):
    w, br = ready(net, (2, 2, 1)); a, b = w.commit(br, 0), w.commit(br, 1); seeds = w.seeds(w.reveal(br, 0, b"m", *a))
    return all(H("pad-commit", br[0].p["sid"], h, 1, seeds[h]) == b[0][h] for h in (1, 2))


def two_veils(old):
    """Two pools with no copy and fresh bytes. If old is set, the second one is given the nonces of the first. The opened cells give the difference of two images of the good signer."""
    def play(net):
        w = World(net, counts=SMALL, form="late"); w.approve(b"m"); got, first = [], None
        for turn in range(2):
            br, r = w.begin(); first = first if old and first else r; br, r = w.pool(br, first)
            if len(r) < 3:
                return False
            sent = {i: p.commit(n=0) for i, p in br.items()}
            seeds = w.seeds(w.reveal(br, 0, b"m", {i: x["cm"] for i, x in sent.items()}, sum(x["cells"] for x in sent.values()) % CELLS))
            got.append(sent[2]["cells"] - uniform(w.core.n, CELLS, "cell-pad", br[0].p["sid"], 2, 0, seeds[2]) - at(br[2], 0)["bare"])
        return abs(ML.centre(got[0] - got[1], CELLS)).max() <= 2 and shows(w, "one veil on two images")
    return play


def withdrawn(where):
    """The caller of the good signer withdraws after Reveal, or the caller of signer 1 before it, where a copy keeps the approval."""
    def play(net):
        w, br = ready(net); side = w.fork(br, {1})
        if where == "copy":
            br[1].withdraw(msg=b"m"); use = both(side, {2: br[2]})
            return any([w.sign(use, n, b"m", *nums(w, use)) for n in range(6)]) and not w.judge.look()
        for n in range(6):
            w.tell(br[2], b"m"); r = w.start(br, n, b"m", *nums(w, br))[0]; br[2].withdraw(msg=b"m")
            if len(w.rounds(br, n, r)) == 3:
                return True
            [p.drop(n=n) for p in br.values()]
        return False
    return play


def early_rule(foreign):
    def play(net):
        w, br = ready(net, SMALL); cms, cells = w.commit(br, 0); seeds = {h: bytes(32) for h in w.S}
        cms = {h: H("pad-commit", br[0].p["sid"], h, 0, seeds[h]) for h in w.S} if foreign else cms
        w.reveal({1: br[1]}, 0, b"m", cms, cells); br[1].scores(n=0, round=2, seeds=seeds)
        return shows(w, "a call above an open node")
    return play


def late_choice(by):
    """After the seeds have opened, the adversary picks the first challenge."""
    def play(net):
        w, br = ready(net, SMALL); cms, cells = w.commit(br, 0); seeds = w.seeds(w.reveal(br, 0, b"m", cms, cells)); sid = br[0].p["sid"]
        tries = (((cells + uniform(len(cells), CELLS, t)) % CELLS, seeds) if by == "sum" else (cells, both(seeds, {0: H(t)})) for t in range(1, 400))
        c, s, p = next((c, s, p) for c, s in tries for p in [w.picks(sid, 0, b"m", c, s)] if p and p[1][0][1][0] < 8)
        return bool(br[2].scores(n=0, round=2, seeds=s, **(dict(sum=c) if by == "sum" else {}))) and (at(br[2], 0)["c"][0] == p[1][0][2]).all()
    return play


def second_answer(net):
    """A copy of signer 1 is led to another challenge, in as many rounds or, where it skips the spare of the original, in four fewer. The difference of two replies gives its share, less the locks that the values give, or as it is."""
    w, br = ready(net, (8, 8, 4))
    for n in range(8):
        r, picked, _, _ = w.start(br, n, b"m", *nums(w, br)); copies, log = [w.fork(br, {1})[1] for _ in range(2)], []
        live = w.rounds(br, n, r, lambda st, sums: log.append((st["at"], st.get("kit", "f")[0], sums)) or sums)
        if len(live) < 3 or not any(w.core.combine(w1, ct, c, w.unlock(br[0].p["sid"], n, live) + picked[0]) for w1, ct, c, _ in picked[1]):
            continue
        total_ = [sum(x) % P for x in zip(*(x["values"] for x in live.values()))]
        for flip, p in zip([m for m, x in enumerate(log) if x[:2] == ("verdict", "s")], copies):
            for m, (_, _, sums) in enumerate(log):
                out = p.later(n=n, round=at(p, n)["round"], sums=[3 * sums[0] % P] + sums[1:] if m == flip else sums) if at(p, n)["at"] != "ended" else None
            if out and "z" in out:
                a = total_[3:6]; b = [(x + y - z) % P for x, y, z in zip(a, out["values"][3:6], live[1]["values"][3:6])]
                gap = out["z"] - live[1]["z"]
                for d, c, c2 in product((gap - lock(br[0].p["sid"], 1, n, b, w.core) + lock(br[0].p["sid"], 1, n, a, w.core), gap), picked[1], picked[1]):
                    x = divide(c2[2] - c[2], d[0])
                    if x is not None and (x == w.store[1]["x"][0]).all():
                        return True
    return False


def one_mask(net):
    """Nobody is copied. Two releases give the difference of two responses of the good signer."""
    w, br = ready(net, (8, 8, 4)); got, true = [], []
    for n in range(8):
        live = w.rounds(br, n, w.start(br, n, b"m", *nums(w, br))[0]); st = at(br[2], n)
        if len(live) == 3 and abs(w.unlock(br[0].p["sid"], n, live)).max() < 10 ** 5:
            seed = [sum(x) % P for x in zip(*(x["values"] for x in live.values()))][6:9]
            got.append(live[2]["z"] - lock(br[0].p["sid"], 2, n, seed, w.core)); true.append(st["y"] + w.core.times(st["c"][st["low"] - 1], w.store[2]["x"][:1]))
    return len(got) > 1 and ((got[0] - got[1] - true[0] + true[1]) % MOD == 0).all() and shows(w, "two responses under one mask")


def same_view(what):
    """A copy of signer 1 binds another sum or another approved message and gets the reports of the original."""
    def play(net):
        w, br = ready(net, (4, 4, 2)); w.approve(b"n", (1,)); sid = br[0].p["sid"]
        for n in range(4):
            cms, cells = w.commit(br, n); p, (s, q), log = w.fork(br, {1})[1], nums(w, br), []
            msg, other = (b"n", cells) if what == "message" else (b"m", (cells + 200) % CELLS)
            seeds = w.seeds(w.reveal(br, n, b"m", cms, cells, s, q)); w.reveal({1: p}, n, msg, cms, other, s, q)
            live = w.rounds(br, n, {i: x.scores(n=n, round=2, seeds=seeds) for i, x in br.items()}, lambda st, sums: log.append(sums) or sums)
            out = p.scores(n=n, round=2, seeds=seeds)
            for sums in log:
                out = p.later(n=n, round=at(p, n)["round"], sums=sums)
            if len(live) == 3 and out and "z" in out:
                pairs = zip(w.picks(sid, n, b"m", cells, seeds)[1], w.picks(sid, n, msg, other, seeds)[1])
                return any(x is not None and (x == w.store[1]["x"][0]).all() for a, b in pairs for x in [divide(b[2] - a[2], (out["z"] - live[1]["z"])[0])])
        return False
    return play


def solve(view, errors, gap):
    """The key of the MACs from the first sum of a check with known errors."""
    ws = draw(4 * len(errors), "weights", view); a, b = (sum(ws[4 * m + h] * e for m, e in enumerate(errors)) % P for h in (0, 1)); t = inv((a * a - 3 * b * b) % P)
    return (a * gap[0] - 3 * b * gap[1]) * t % P, (a * gap[1] - b * gap[0]) * t % P


def one_phi(how):
    """Two checks under one phi, the second with a known error. They come from two nonces that name one search, or from a copy that repeats a round."""
    add = lambda live: [sum(v) % P for v in zip(*(y["values"] for y in live.values()))]

    def check(w, br, n, live, shift):
        sums = add(live); sums[0] = (sums[0] + shift) % P
        x = {i: p.later(n=n, round=at(p, n)["round"], sums=sums) for i, p in br.items()}
        x = w.rounds(br, n, x, most=1); st = at(br[0], n)
        return add(x), st["view"], [0] * (len(st["errors"]) - 3) + [-shift, 0, 0]

    def play(net):
        w, br = ready(net, (8, 8, 4)); seen = []
        if how == "alone":
            w.fall(1)
        for n in range(8):
            cms, cells = w.commit(br, n); v = w.reveal(br, n, b"m", cms, cells, 0 if how == "search" else w.free(br, "search"), w.free(br, "spare") or 0)
            if len(v) < 3:
                return False
            live = w.rounds(br, n, w.rounds(br, n, {i: p.scores(n=n, round=2, seeds=w.seeds(v)) for i, p in br.items()}, stop="verdict"), most=1)
            if len(live) < 3:
                continue
            side = br if how == "search" else w.fork(br, {2} if how == "alone" else {1})
            seen += [check(w, br, n, live, 0)] if not seen else []
            if how != "search" or len(seen) == 1 and seen[0][1] != at(br[0], n)["view"]:
                o, view, errors = check(w, side, n, live, 1)
                if how == "later":
                    before = w.judge.look(); w.fall(2)
                    return not before and shows(w, "the key of the MACs")
                got = solve(view, errors, [(a - b) % P for a, b in zip(o, seen[0][0])])
                w.rounds(side, n, {i: dict(values=o) for i in side}, lambda st, sums: seen[0][0], most=1)
                return got == w.ideal.delta[br[0].p["kid"]] and shows(w, "the key of the MACs") and shows(w, "a verdict on a false nonce")
        return False
    return play


def other_numbers(net):
    w, br = ready(net)
    for n in range(3):
        cms, cells = w.commit(br, n); side = w.fork(br, {1}); s, p = nums(w, br)
        seeds = w.seeds(w.reveal(br, n, b"m", cms, cells, s, p)); w.reveal({1: side[1]}, n, b"m", cms, cells, s + 1, p)
        r, log = {i: q.scores(n=n, round=2, seeds=seeds) for i, q in br.items()}, []
        w.rounds(br, n, r, lambda st, sums: log.append(sums) or sums, most=8); side[1].scores(n=n, round=2, seeds=seeds)
        [side[1].later(n=n, round=at(side[1], n)["round"], sums=x) for x in log]
    return shows(w, "two values under one pad")


def again(net):
    """All signers take Commit again on a nonce that has ended. Two signatures on one nonce give the key."""
    w, br = ready(net, (6, 12, 6)); w.approve(b"n")
    for n in range(6):
        got = []
        for msg in (b"m", b"n"):
            if w.commit(w.fork(br, w.S), n) is None:
                break
            r, picked, _, _ = w.start(br, n, msg, *nums(w, br)); live = w.rounds(br, n, r)
            z = w.unlock(br[0].p["sid"], n, live) if len(live) == 3 else None
            got += [(z, c) for w1, ct, c, _ in picked[1] if z is not None and w.core.combine(w1, ct, c, z + picked[0])][:1]
        if len(got) == 2 and (x := divide(got[0][1] - got[1][1], (got[0][0] - got[1][0])[0])) is not None:
            return (x == w.core.x.sum(0)[0]).all()
    return False


def again_live(net):
    """All signers take Commit again on a live nonce. The masks of its front then serve two sets of challenges."""
    w, br = ready(net, (6, 12, 6)); w.approve(b"n")
    for n in range(6):
        if None in w.start(br, n, b"m", *nums(w, br))[0].values():
            continue
        if w.commit(w.fork(br, w.S), n) is None:
            return False
        w.start(br, n, b"n", *nums(w, br))
        if shows(w, "a sum on hidden values"):
            return True
    return False


def two_nonces(net):
    """A copy of signer 1 binds nonce 0 and the good signer binds nonce 1, on one list. Both seeds open, while the good signer has not bound nonce 0 and signer 1 has not bound nonce 1."""
    w, br = ready(net, (2, 2, 1)); a, b = w.commit(br, 0), w.commit(br, 1); sid = br[0].p["sid"]
    cms, side = {0: a[0][0], 1: a[0][1], 2: b[0][2]}, w.fork(br, {1})
    v = w.reveal({0: side[0], 1: side[1]}, 0, b"m", cms, a[1]) | w.reveal({2: br[2]}, 1, b"m", cms, a[1])
    if len(v) < 3:
        return False
    seeds = w.seeds(v)
    return H("pad-commit", sid, 1, 0, seeds[1]) == cms[1] and H("pad-commit", sid, 2, 1, seeds[2]) == cms[2] and at(br[2], 0)["at"] == at(br[1], 1)["at"] == "committed"


def no_approval(net):
    w, br = ready(net)
    for n in range(6):
        cms, cells = w.commit(br, n); v = w.reveal(br, n, b"other", cms, cells, *nums(w, br))
        if len(v) == 3:
            live = w.rounds(br, n, {i: p.scores(n=n, round=2, seeds=w.seeds(v)) for i, p in br.items()})
            if len(live) == 3:
                return True
    return False


def two_answers(same):
    def play(net):
        w, br = ready(net)
        for n in range(6):
            live = w.rounds(br, n, w.start(br, n, b"m", *nums(w, br))[0], stop="bit")
            if len(live) == 3:
                side = w.fork(br, {1}); o = [sum(v) % P for v in zip(*(y["values"] for y in live.values()))]
                w.rounds(br, n, live); side[1].later(n=n, round=at(side[1], n)["round"], sums=o if same else [1] + o[1:]); side[1].later(n=n, round=at(side[1], n)["round"], sums=[1])
        return shows(w, "a difference of seeds", "two responses under one mask", "two challenges on one nonce")
    return play


def refused(lever, lie):
    def play(net):
        w, br = ready(net, (10, 10, 5), lever=lever, keep=50)
        for n in range(10):
            w.sign(br, n, b"m", *nums(w, br), lie=(lambda st, sums: [1] if st["at"] == "answer" else sums) if lie else None)
        return shows(w, "a refused response")
    return play


def early_bit(net):
    """With no round for the verdict, the last test must not show the bit."""
    w, br = ready(net, (26, 26, 9), lever=True, keep=50); right = []
    for n in range(26):
        guess = []
        r, _, _, _ = w.start(br, n, b"m", *nums(w, br))
        live = w.rounds(br, n, r, lambda st, sums: guess.append((st["h"] >> 48 == 1) == square(sums[0])) or sums if st["at"] == "digit" and st["digit"] == 7 else sums)
        if len(live) == 3:
            right.append(guess[0] == (abs(w.unlock(br[0].p["sid"], n, live)).max() < 10 ** 5))
    return len(right) >= 10 and all(right)


def short_seeds(net):
    """Both others are corrupt and report a pass on a refusal. A search over seeds of 12 bits opens the response."""
    w, br = ready(net, (10, 10, 5), wide=True, keep=50); w.fall(1); c = w.core
    for n in range(10):
        true = []; live = w.rounds(br, n, w.start(br, n, b"m", *nums(w, br))[0], lambda st, sums: true.append(sums) or [1] if st["at"] == "answer" else sums)
        if len(live) == 3 and true != [[1]]:
            st = at(br[0], n); label = ("mask", st["view"])
            z = live[2]["z"] + sum(uniform(c.n, MOD, w.store[j]["pair"][2], label) for j in (0, 1))
            found = [y for seed in product(range(8), repeat=4) for y in [ML.centre(z - lock(br[0].p["sid"], 2, n, list(seed), c), MOD)] if abs(y).max() < 40000]
            return len(found) == 1 and (found[0] == at(br[2], n)["y"] + c.times(st["c"][st["low"] - 1], w.store[2]["x"][:1])).all()
    return False


def cells_show(what):
    def play(net):
        w, br = ready(net, (2, 2, 1), form="late"); got = []
        for n in range(2):
            sent = {i: p.commit(n=n) for i, p in br.items()}
            seeds = w.seeds(w.reveal(br, n, b"m", {i: x["cm"] for i, x in sent.items()}, sum(x["cells"] for x in sent.values()) % CELLS, n, 0, drop=0 if n else None))
            got.append({i: (x["cells"] - uniform(w.core.n, CELLS, "cell-pad", br[0].p["sid"], i, n, seeds[i])) % CELLS for i, x in sent.items()})
        bare = [{i: at(p, n)["bare"] for i, p in br.items()} for n in range(2)]
        if what == "own":
            return (got[0][2] == bare[0][2]).all() and shows(w, "the image of a standing signer")
        if what == "sum":
            return all(((sum(g.values()) - sum(b.values())) % CELLS == 0).all() for g, b in zip(got, bare))
        return abs(ML.centre(got[0][2] - got[1][2] - bare[0][2] + bare[1][2], CELLS)).max() <= 2
    return play


def false_vector(net):
    w, br = ready(net, SMALL); cms, cells = w.commit(br, 0); v = w.reveal(br, 0, b"m", cms, cells); v[0] = both(v[0], {2: bytes(32)})
    seeds = Lead(net, "lead").add(sid=br[0].p["sid"], n=0, cms=cms, vectors=v)
    return bool(seeds) and any(br[i].scores(n=0, round=2, seeds=seeds) for i in (1, 2))


def closed_by_fall(since):
    """Signer 1 is left out from a stage on, the good signer goes on to its answer on guessed reports, and then signer 1 falls."""
    def run(net):
        w, br = ready(net, (8, 8, 4), keep=60); due = 0
        for n in range(8):
            live = w.rounds(br, n, w.start(br, n, b"m", *nums(w, br))[0], stop=since)
            if len(live) == 3:
                true = [sum(v) % P for v in zip(*(y["values"] for y in live.values()))]; due += since == "answer" and true == [1]
                w.rounds({0: br[0], 2: br[2]}, n, {i: live[i] for i in (0, 2)}, lambda st, sums: [1] if st["at"] == "answer" else true if st["at"] == since else sums)
            br[1].drop(n=n)
        before = w.judge.look(), w.judge.releases; w.fall(1)
        return before == ({}, 0) and not w.judge.look() and (w.judge.releases == due > 0 if since == "answer" else (w.judge.releases > 0) == (since == "bit"))
    return run


def odd_report(stage, value):
    def play(net):
        w, br = ready(net)
        for n in range(6):
            w.sign(br, n, b"m", *nums(w, br), lie=lambda st, sums: [value] + sums[1:] if st["at"] == stage else sums)
        return bool(w.judge.look())
    return play
