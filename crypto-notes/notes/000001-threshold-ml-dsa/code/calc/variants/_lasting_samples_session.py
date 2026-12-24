"""A small model of commitments by one sample (proofs/glaze-lasting-samples.md), on the late session of _lasting_session.py. Parties take messages only.

The own secret has 16 coefficients, Q2 is 251 P Q (77 bits), and a pair has 8 columns with digits of 4 bits from two trees of depth 2. Shares of the engine key are dealt,
transfers and the tosses of the set-up are ideal, and the tie of the committed share does not run. A score is E + kappa <rot, a> modulo 257, for a in {-1, 0, 1}^3 and a bit kappa.
On a net with the field slack the later stage holds one more value in {-1, 0, 1}, by which a score may differ.
"""
from _lasting_session import *

Q2, K2, C, SE, SP, SR, SS, STEPS, CHUNK, DEGREE, EP, EQ = 251 * P * Q, 2, 8, 3.0, 100.0, 40.0, 3.0, 64, 8, 3, 2, 2
WIN, CUTS, GQ, ES = 800, {Q: 6, P: 61}, O(16**c for c in range(C)), 4
LEAF, U_SLOT, MU_SLOT = 6, 5, 4  # a leaf holds a (3), kappa, E and mu; attempt k takes the slot U_SLOT + k


def kmul(x, y):
    """A product in F_257[X]/(X^2 - 3)."""
    c = np.convolve(x, y)
    return (c[:EP] + 3 * np.append(c[EP:], 0)) % P


def pack(v): return O(sum(19**j * v[4 * i + j] for j in range(4)) % P for i in range(EP))  # columns to the field, four digits for each coordinate
def draws(seed, w, n): return O(np.rint(np.random.default_rng(list(seed[:16])).normal(0, w, n)))
def vectors(label, count): return [cut(res(K2 * DEG, Q2, "a", label, i)) for i in range(-(-count // DEG))]
def apply(a, x, at, count): return np.concatenate([sum(mul(u, v) for u, v in zip(aj, cut(x))) % Q2 for aj in a])[at:at + count]
def centre(top, p): return (top << CUTS[p]) + 2 ** (CUTS[p] - 1)


def sample(net, s, p, w, label, at=0, off=0):
    """One sample for the values w modulo p, on the coefficients from at on. off moves the noise (cheaters)."""
    a, e = vectors(label, at + len(w)), O(np.rint(net.rng.normal(0, SE, len(w)))) + off
    full = (apply(a, s, at, len(w)) + Q2 // p * w + e) % Q2
    top = full >> CUTS[p]
    return dict(a=a, at=at, p=p, top=top, res=full - centre(top, p), e=e)


def count(N, zone, D, test=True):
    """The first counter for each chunk that keeps all positions away from an edge."""
    out = []
    for i in range(0, len(N), CHUNK):
        good = lambda t: all(z <= v < D - z for v, z in zip((N[i:i + CHUNK] + t * (D // STEPS)) % Q2 % D, zone[i:i + CHUNK]))
        out.append(next((t for t in range(STEPS) if not test or good(t)), 0))
    return out


spread = lambda ctr, n, p: O(np.repeat(ctr, CHUNK)[:n]) * (Q2 // p // STEPS)


def shaped(p, top, n, ctr): return len(top) == n and 0 <= min(top) and max(top) <= Q2 >> CUTS[p] and len(ctr) == C and all(len(t) == -(-n // CHUNK) and 0 <= min(t) and max(t) < STEPS for t in ctr)


def keys_of(st, p, label, at, top, ctr):
    """The verifier's keys, one row for each column. A counter that is missing counts as 0."""
    a, (dig, K_), ctr = vectors(label, at + len(top)), st, list(ctr) + [[0] * len(top)] * (C - len(ctr))
    return np.array([(d * centre(top, p) - apply(a, k, at, len(top)) + spread(t, len(top), p)) % Q2 // (Q2 // p) for d, k, t in zip(dig, K_, ctr)], object)


def staged(k, *fields):
    """Step k of the set-up. It answers once, in its turn and in the run that started last, and each refusal closes the run."""
    def mark(f):
        @step(*fields)
        @functools.wraps(f)
        def tested(s, **m):
            s.need(a_refusal_closes_the_set_up=not s.closed, set_up_in_order=s.stage == k, one_run_of_the_set_up=k == 0 or s.home.get("open") == s.number)
            return f(s, **m)

        @functools.wraps(f)
        def run(s, **m):
            out = tested(s, **m)
            s.closed, s.stage = s.closed or out is None, s.stage if out is None else k + 1
            return out
        return run
    return mark


class Sampler(Signer):
    def tags_of(s, h, x):
        p, n, out = x["p"], len(x["top"]), []
        zone = WIN + 8 * abs(x["res"])
        for m in s.st["p"][h][0]:
            N = apply(x["a"], m, x["at"], n) + s.gauss(SP, n) * s.uses("fresh noise")
            t = count(N, zone, Q2 // p, s.uses("margin"))
            out.append((t, (N + spread(t, n, p)) % Q2 // (Q2 // p)))
        return [t for t, _ in out], np.array([m for _, m in out], object)

    def lab(s, j, use, h=None): return (s.st["sid"], s.sid if s.uses("labels") else 0, j, use if s.uses("use in the label") else 0, h)
    def slice(s, j, h, n): return n * [x for x in s.S if x != j].index(h) if s.uses("slices") else 0

    def verdict(s, j, ok):
        if not ok and s.keeps("digit test") and s.keeps("mark"):
            s.st["marks"].add(j)
            if s.keeps("write first"):
                s.disk.add(j)
        s.failed |= not ok


class Builder(Sampler):
    """One run of the set-up: s on the columns, then the share by listed samples. home is the disk that all processes of the party share, and st is the draft of this run."""

    stage, closed, home, number = 0, False, {}, 0

    @staged(0, "sid")
    def grow(s, sid):
        s.need(no_store_at_a_start="whole" not in s.st)
        s.home, s.number = s.st, s.st.get("open", 0) + 1
        s.home["open"], s.st = s.number, {x: s.home[x] for x in ("key", "name", "f", "k")} | dict(sid=sid, p={}, v={}, marks=set())
        s.S, s.sid, s.s = list(range(N)), sid, s.gauss(SS, K2 * DEG)
        s.o, s.mask0, s.seeds, s.sub, out = [j for j in s.S if j != s.i], res(ES, Q2, s.fresh()), {}, {}, {}
        for h in s.o:
            s.seeds[h] = [[s.fresh(16) for _ in range(4)] for _ in range(2 * C)]
            s.net.trees[s.i, h] = s.seeds[h]
            out[h] = s.differences(h, s.s)
        return out

    def stream(s, seed, j, h, c, x):
        lab = H(seed, s.sid, j, h, c, x)
        return np.append(draws(lab, SR, K2 * DEG), res(ES, Q2, lab) * s.uses("mask row"))

    def differences(s, h, secret):
        rows = [[s.stream(z, s.i, h, c, x) for x, z in enumerate(col)] for c, col in enumerate(s.seeds[h])]
        s.sub[h] = [sum(x * r for x, r in enumerate(col)) for col in rows]
        d = [np.append(secret, s.mask0 * s.uses("mask row")) - sum(col) for col in rows]
        d = [np.append(x[:-ES], x[-ES:] % Q2) for x in d]
        return d, s.tag(h, s.i, h, s.sid, d)

    def mine(s, listed, own):
        """A listed opening of the set-up holds the own value at the own place."""
        if not s.corrupt and not np.array_equal(listed[s.i], own):
            raise Refused("own opening")

    @staged(1, "hand")
    def hold(s, hand):
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_differences_of_s", s.sid, {j: x[0] for j, x in hand.items()})
        s.need(range_of_differences=all(abs(v) < 2**11 for x in hand.values() for row in x[0] for v in row[:-ES]))
        s.subkey = {}
        for j in s.o:
            dig = s.net.rng.integers(0, 4, 2 * C)
            got = [{x: z for x, z in enumerate(col) if x != d} for col, d in zip(s.net.trees[j, s.i], dig)]  # the ideal transfers
            s.subkey[j] = O(dig), [sum((int(d) - x) * s.stream(z, j, s.i, c, x) for x, z in col.items()) + int(d) * hand[j][0][c] for c, (col, d) in enumerate(zip(got, dig))]
        return True

    @staged(2, "toss")
    def open_s(s, toss):
        s.chi0 = np.concatenate([res(ES * K2 * DEG, Q2, toss).reshape(ES, -1), np.eye(ES, dtype=int).astype(object)], 1)
        s.u0 = s.chi0.dot(np.append(s.s, s.mask0 * s.uses("mask row"))) % Q2
        return s.u0, {h: H("s", s.sid, [s.chi0.dot(m) % Q2 for m in s.sub[h]]) for h in s.o}

    @staged(3, "listed", "hand")
    def commit_share(s, listed, hand):
        s.mine(listed, s.u0)
        s.need(test_of_s=all(hand[j] == H("s", s.sid, [(d * listed[j] - s.chi0.dot(k)) % Q2 for d, k in zip(*s.subkey[j])]) for j in s.o))
        s.dg = H("setup", s.sid, listed if s.uses("one opening of s") else 0)
        join = lambda v: [4 * v[2 * c] + v[2 * c + 1] for c in range(C)]
        for j in s.o:
            s.st["p"][j] = [[m[:-ES] - 8 * s.held(j) for m in join(s.sub[j])]]
            s.st["v"][j] = [(O(join(s.subkey[j][0])) - 8, [k[:-ES] for k in join(s.subkey[j][1])])]
        s.need(bits_of_long_keys=all(abs(v) < 2**14 for j in s.o for k in s.st["v"][j][0][1] + s.st["p"][j][0] for v in k))
        s.w0 = np.concatenate([s.st["f"][:RANK * DEG], res(EQ, Q, s.fresh())])
        s.x0 = sample(s.net, s.s, Q, s.w0, (s.sid, s.i, "share"))
        s.t0 = {h: s.tags_of(h, s.x0) for h in s.o}
        return s.x0["top"], {h: (s.t0[h][0], s.tag(h, s.i, h, s.dg, s.x0["top"], s.t0[h][0])) for h in s.o}

    def held(s, h): return getattr(s, "other", {}).get(h, s.s)

    @staged(4, "listed", "hand", "toss")
    def open_share(s, listed, hand, toss):
        s.tags({j: x[1] for j, x in hand.items()}, "echo_of_the_set_up", s.dg, listed, {j: x[0] for j, x in hand.items()})
        s.dg1 = H("samples", s.dg, listed | {s.i: s.x0["top"]} if s.uses("samples in the digest of the set up") else 0)
        s.k0 = {j: keys_of(s.st["v"][j][0], Q, (s.sid, j, "share"), 0, listed[j], hand[j][0]) for j in s.o}
        s.chi1 = np.concatenate([res(EQ * RANK * DEG, Q, toss).reshape(EQ, -1), np.eye(EQ, dtype=int).astype(object)], 1)
        return s.chi1.dot(s.w0) % Q, {h: H("x", s.dg1, s.t0[h][1].dot(s.chi1.T) % Q) for h in s.o}

    @staged(5, "listed", "hand")
    def test_share(s, listed, hand):
        s.mine(listed, s.chi1.dot(s.w0) % Q)
        s.need(column_test_of_the_share=all(hand[j] == H("x", s.dg1, (s.k0[j].dot(s.chi1.T) - np.outer(s.st["v"][j][0][0], listed[j])) % Q) for j in s.o))
        s.dg2 = H("opened", s.dg1, listed if s.uses("one opening of the share") else 0)
        return {h: s.tag(h, s.i, h, s.dg2) for h in s.o}

    @staged(6, "tags")
    def store(s, tags):
        s.tags(tags, "echo_of_the_set_up", s.dg2)
        s.need(no_store_at_the_write="whole" not in s.home)
        for j in s.o:
            s.st["p"][j].append(GQ.dot(s.t0[j][1])[:RANK * DEG] % Q)
            s.st["v"][j].append(GQ.dot(s.k0[j])[:RANK * DEG] % Q)
        s.st.update(s=s.s, name=s.dg2 if s.uses("name from the last digest") else s.st["name"])
        s.st.update(seal=H("seal", s.st["name"], s.st["f"]), whole=seal(s.st))
        s.home.update(s.st)
        return True


class Holder(Sampler):
    """A process that runs sessions on a store."""

    @step("S", "form", "opened?")
    def start(s, S, form, opened=None):
        s.need(tag_on_the_store=s.st["whole"] == seal(s.st))
        return Signer.start(s, S=S, form=form, **({} if opened is None else dict(opened=opened)))

    def commit(s, h, vals): return None

    @step("nonces", "a?", "lam?")
    def upload(s, nonces, **more):
        out = Signer.upload(s, nonces=nonces, **more)
        if out is None:
            return None
        s.listed, s.hw_, s.hand_ = sample(s.net, s.st["s"], Q, s.y % Q, s.lab(s.i, "y")), {}, {}
        for h in s.o:
            out["hand"][h] = s.handed(h)
        sh, mu = slots(s.ph), s.zs(1, P, "mu", s.sid)[0]
        s.wit = [np.concatenate([O(s.net.rng.integers(-1, 2, 3)), O([s.net.rng.integers(0, 2), sh[s.slot(k)] + s.zs(1, P, "E", s.sid, k)[0], sh[MU_SLOT] + mu])]) % P for k in range(2)]
        s.wit[1][3] = s.wit[0][3]
        s.bind()
        return out | dict(ys=s.listed["top"], node=s.node)

    def slot(s, k): return U_SLOT + k * s.uses("a slot for each attempt")

    def bind(s):
        s.o_, s.weighed = None, None
        s.leaf = [(sample(s.net, s.st["s"], P, w, s.lab(s.i, "leaf")), s.fresh()) for w in s.wit]
        s.hashes, s.block = [H("leaf", s.sid, s.i, k, z, x["top"]) for k, (x, z) in enumerate(s.leaf)], "listed"
        s.node = H("node", s.hashes)

    def handed(s, h, vals=None):
        w = np.concatenate([s.toward(h, 1, ("cover", 0)), res(EQ, Q, s.fresh()), s.Y + s.toward(h, 6, "zeta"), s.toward(h, 6, "zeta'")]) % Q if vals is None else vals
        x = sample(s.net, s.st["s"], Q, w, s.lab(s.i, "handed"), s.slice(s.i, h, len(w)))
        (c1, m1), (c2, m2) = s.tags_of(h, s.listed), s.tags_of(h, x)
        s.hw_[h], s.hand_[h] = np.concatenate([s.y % Q, w]), np.concatenate([m1, m2], 1)
        msg = x["top"], c1, c2
        return msg, s.tag(h, s.i, h, s.sid, msg, s.listed["top"] if s.uses("listed samples in the tag") else 0)

    def fresh_keys(s, j, ys, msg):
        v = s.st["v"][j][0]
        return np.concatenate([keys_of(v, Q, s.lab(j, "y"), 0, ys, msg[1]), keys_of(v, Q, s.lab(j, "handed"), s.slice(j, s.i, len(msg[0])), msg[0], msg[2])], 1)

    @step("ct", "cm", "hand", "ys", "nodes")
    def toss1(s, ct, cm, hand, ys, nodes):
        s.turn(1)
        s.need(own_commitment=cm.get(s.i) == [H("cm", s.sid, s.i, e, r) for e, r in enumerate(s.rnd)], samples_first=set(hand) == set(s.o))
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_samples", s.sid, {j: x[0] for j, x in hand.items()}, ys if s.uses("listed samples in the tag") else 0) if set(hand) == set(s.o) else None
        s.need(counts_and_ranges=all(shaped(Q, ys[j], M, x[0][1]) and shaped(Q, x[0][0], 15, x[0][2]) for j, x in hand.items()))
        ys = ys | {s.i: s.listed["top"]} if s.keeps("own samples") else ys
        s.sum, s.cm, s.ys, s.nodes = (ct << CUT) + len(s.S) * 2 ** (CUT - 1), cm, ys, nodes
        s.key = {j: s.fresh_keys(j, ys[j], x[0]) for j, x in hand.items()}
        s.view(ct, cm, ys if s.uses("listed in the digest") else 0, nodes)
        return s.opening(0, 2)

    @step("rnd", "tags", "late?")
    def project(s, rnd, tags, late=None):
        for j, (ys, x) in (late or {}).items():
            s.key.setdefault(j, s.fresh_keys(j, ys, x[0]))
        out = Signer.project(s, rnd=rnd, tags=tags)
        s.seed = H("seed", s.dg)
        return out

    def weights(s, seed):
        cw = res(EQ * (M + 15), Q, seed, "columns").reshape(EQ, -1)
        cw[:, M + 1:M + 1 + EQ] = np.eye(EQ, dtype=int)
        return cw

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        seed = s.total(1, rnd, tags)
        s.chi, s.cw, s.at = res(M, Q, seed), s.weights(seed), 5
        s.wl = early_weights(s.a, s.G, s.chi, "late")[0][:RANK * DEG]
        s.wf = np.concatenate([s.chi, O([1] + [0] * 14)])
        return {h: s.early_to(h) for h in s.o}

    def early_to(s, h, move=0, sums=0, last=0):
        x = (s.wf.dot(s.hw_[h]) + s.wl.dot(s.f[:RANK * DEG]) + move) % Q, s.cw.dot(s.hw_[h]) % Q
        cols = (s.hand_[h].dot(s.cw.T) + sums) % Q if s.uses("column test") else 0
        x = (*x, H("tags", s.dg, cols, (GQ.dot(s.hand_[h]).dot(s.wf) + s.lam * s.wl.dot(s.st["p"][h][1]) + last) % Q))
        return x, s.tag(h, s.i, h, s.dg, x)

    def verify(s, e, hand, target):
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, {j: x[0] for j, x in hand.items()})
        s.need(counts_and_ranges=all(0 <= x[0][0] < Q and len(x[0][1]) == EQ and max(x[0][1]) < Q for x in hand.values()))
        s.failed = False
        for j in s.o:
            (rho, ub, dg), ((dig, _), lasting) = hand[j][0], s.st["v"][j]
            cols = (s.key[j].dot(s.cw.T) - np.outer(dig, ub)) % Q if s.uses("column test") else 0
            s.verdict(j, dg == H("tags", s.dg, cols, (GQ.dot(s.key[j]).dot(s.wf) + weight(s.S, j) * s.wl.dot(lasting) - GQ.dot(dig) * rho) % Q))
        s.need(digit_test=not s.failed)
        return (sum(hand[j][0][0] for j in s.o) + s.toward(s.i, 1, ("cover", 0))[0] - target) % Q == 0

    def lanes_on(s): return s.ck[2][0][:, :RANK * DEG], np.concatenate([np.zeros((LANES, M + 3), object), s.ck[2][1][:, M:]], 1)

    def plain_view(s, claims):
        """The digest vw of a plain Check. On a net with the field strict it also covers the claims."""
        dg = s.dg if s.uses("digest in vw") else 0
        return H("vw", dg, claims) if getattr(s.net, "strict", False) and s.uses("claims in vw") else dg

    @step("group", "claims")
    def check(s, group, claims):
        vw = s.vw if s.at == "weigh" else s.plain_view(claims)
        s.turn("ready", "weigh")
        s.need(group=group in s.groups)
        s.groups.discard(group)
        s.ck = s.open_calls[group] = group, claims, check_weights(s.a, vw, group, claims, s.uses("claims hashed"), s.uses("beta")), vw
        s.at = "ready"
        return {h: s.claim(h) for h in s.o}

    def claim(s, h, move=0):
        Wl, Wf = s.lanes_on()
        x = (Wl.dot(s.f[:RANK * DEG]) + Wf.dot(s.hw_[h]) + move) % Q, H("lanes", s.ck[3], (Wf.dot(GQ.dot(s.hand_[h])) + s.lam * Wl.dot(s.st["p"][h][1])) % Q)
        return x, s.tag(h, s.i, h, s.ck[3], s.ck[:2] if s.uses("tag names the group") else 0, x)

    def lanes_pass(s, hand):
        Wl, Wf = s.lanes_on()
        for j in s.o:
            (om, dg), ((dig, _), lasting) = hand[j][0], s.st["v"][j]
            s.verdict(j, dg == H("lanes", s.ck[3], (Wf.dot(GQ.dot(s.key[j])) + weight(s.S, j) * Wl.dot(lasting) - GQ.dot(dig) * om) % Q))

    @step("group", "hand", "proofs?")
    def accept(s, group, hand, proofs=None):
        """Check, and the proofs of a call, in one act. The reply to a call is "answer"."""
        if group not in s.open_calls:
            raise Refused("fields")
        s.turn("ready")
        s.ck = s.open_calls.pop(group)
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.ck[3], s.ck[:2] if s.uses("tag names the group") else 0, {j: x[0] for j, x in hand.items()})
        s.need(group_of_Weigh=not proofs or group == s.weighed)
        called = s.block == "weighed" and (group == s.weighed or not s.keeps("group of Weigh"))
        s.block = "done" if called else s.block
        if proofs and not called:
            raise Refused("no open call")
        s.need(proofs=not called or set(proofs or ()) == set(s.o))
        forms = {j: s.form_of(j, *x) for j, x in (proofs or {}).items()}
        s.failed = False
        s.lanes_pass(hand)
        for j, x in forms.items():
            s.verdict(j, x())
        s.need(digit_test=not s.failed)
        Wf, Phi, t = s.ck[2][1:]
        own = Wf[:, M:].dot(np.concatenate([s.toward(s.i, 6, "zeta"), s.toward(s.i, 6, "zeta'")]))
        W = cen(sum(hand[j][0][0] for j in s.o) + own + Phi.dot(s.sum - s.ct + s.pad), Q)
        s.need(K9_bound=all(abs(W) <= len(s.o) * BW), K9_class=all((W + Phi.dot(s.ph) - t) % P == 0))
        s.at = "ready"
        return "answer" if called else True

    # ---- a score and its proof
    def rot(s, j): return res(3, P, "rot", s.seed, j)
    def more(s): return int(getattr(s.net, "slack", False))
    def rest(s, w, n): return [n, (s.scores[s.i] - w[4] - w[3] * n) % P] if s.more() else [n]

    @step()
    def score(s):
        s.need(order=s.at == "ready")
        s.o_ = [(w[4] + w[3] * s.rot(s.i).dot(w[:3])) % P for w in s.wit]
        return s.o_

    @step("k", "scores")
    def prove(s, k, scores):
        s.turn("ready", "links")
        s.need(one_proof=s.block == "listed", own_score=s.o_ is not None and scores[s.i] == s.o_[k])
        s.block, s.k, s.scores, w, lam = "proved", k, scores, s.wit[k], res(1, P, s.seed)[0]
        n, link = s.rot(s.i).dot(w[:3]) % P, (w[5] + lam * w[4]) % P
        s.need(witness_test=not any(any(f[0]) for f in relation([[x * ONE] for x in (*w, *s.rest(w, n))], s.rot(s.i), scores[s.i], link, lam, ONE)))
        s.at = "links"
        return s.proof(w, n, link)

    def statement(s, j, link): return H("statement", s.dg, s.seed, j, s.k, s.scores[j], link)

    def proof(s, w, n, link, only=None):
        x, salt = s.leaf[s.k]
        s.later = sample(s.net, s.st["s"], P, O(s.rest(w, n)), s.lab(s.i, "later"))
        s.pub = x["top"], salt, s.hashes[1 - s.k], s.later["top"], link
        s.w_ = np.append(w, O(s.rest(w, n)))
        return s.pub, {h: s.proof_to(h) for h in only or s.o}

    def coins(s, j, h, pub, masks, ctr):
        st = s.statement(j, pub[4]) if s.uses("statement in the weights") else s.dg
        first = H("first", st, pub[0], pub[3] if s.uses("later samples in the weights") else 0)
        cw = res(EP * (LEAF + 1 + s.more() + 3 * EP), P, first, h, masks if s.uses("masks in the weights") else 0, ctr if s.uses("counters in the weights") else 0).reshape(EP, -1)
        cw[:, -EP:] = np.eye(EP, dtype=int) * s.uses("column masks apart")
        return res((7 + s.more()) * EP, P, first).reshape(-1, EP), cw

    def proof_to(s, h, top=None, fit=None):
        n, V = 3 * EP, 7 + s.more()
        if s.uses("masks for each verifier") or h == s.o[0]:
            s.mv = res(n, P, s.fresh())
            s.mx = sample(s.net, s.st["s"], P, s.mv, s.lab(s.i, "masks"), s.slice(s.i, h, n))
        parts = [s.tags_of(h, x) for x in (s.leaf[s.k][0], s.later, s.mx)]
        ctr, m, w = [t for t, _ in parts], np.concatenate([m for _, m in parts], 1), np.append(s.w_, s.mv)
        chi, cw = s.coins(s.i, h, s.pub, s.mx["top"], ctr)
        line = [[pack(m[:, v]), w[v] * ONE] for v in range(len(w))]
        U = s.last = folded(relation(line[:V], s.rot(s.i), s.scores[s.i], s.pub[4], res(1, P, s.seed)[0]), chi, line[V:V + 2 * EP])
        x = s.mx["top"], ctr, cw.dot(w) % P, U[1:DEGREE + bool(top)], H("proof", s.statement(s.i, s.pub[4]), m.dot(cw.T) % P if s.uses("column test") else 0, U[0])
        return x, s.tag(h, s.i, h, s.statement(s.i, s.pub[4]) if s.uses("statement in the tag") else 0, s.pub if s.uses("listed fields in the tag") else 0, x)

    @step("links")
    def weigh(s, links):
        s.turn("links")
        s.need(own_link=links[s.i] == s.pub[4])
        s.links, s.block, s.weighed, s.at, s.vw = links, "weighed", 0, "weigh", H("vw", s.dg if s.uses("digest in vw") else 0, s.k, s.scores, links)
        w = O(np.arange(NS) == MU_SLOT) + res(1, P, s.seed)[0] * O(np.arange(NS) == s.slot(s.k))
        return s.check(group=s.weighed, claims=[(w % P, sum(links.values()) % P if s.uses("link in the claims") else 0)] if s.uses("link in the claims") else [(0 * w, 0)])

    def form_of(s, j, pub, hand):
        """Tests that read no digit. It gives the test that does."""
        (x, tag), st = hand, s.statement(j, s.links[j])
        both = [H("leaf", s.sid, j, s.k, pub[1], pub[0]), pub[2]][::1 - 2 * s.k]
        s.need(tag_on_the_proof=tag == s.tag(j, j, s.i, st if s.uses("statement in the tag") else 0, pub if s.uses("listed fields in the tag") else 0, x), path=H("node", both) == s.nodes[j], link_of_the_view=pub[4] == s.links[j], count=len(x[3]) == DEGREE - 1,
               counts_and_ranges_of_a_proof=len(x[2]) == EP and all(shaped(P, t, n, c) for t, n, c in zip((pub[0], pub[3], x[0]), (LEAF, 1 + s.more(), 3 * EP), x[1])))

        def test():
            v, n, V = s.st["v"][j][0], 3 * EP, 7 + s.more()
            at = s.slice(j, s.i, n) if s.uses("masks for each verifier") else s.slice(j, [y for y in s.S if y != j][0], n)
            k = np.concatenate([keys_of(v, P, s.lab(j, u), a, t, c) for u, a, t, c in zip(("leaf", "later", "masks"), (0, 0, at), (pub[0], pub[3], x[0]), x[1])], 1)
            chi, cw = s.coins(j, s.i, pub, x[0], x[1])
            d = pack(v[0])
            got = at_point(relation([[pack(k[:, i])] for i in range(V)], s.rot(j), s.scores[j], pub[4], res(1, P, s.seed)[0], d), chi, [pack(k[:, i]) for i in range(V, V + 2 * EP)], d)
            for e, u in enumerate(x[3], 1):
                got = got - kmul(u, power(d, e))
            return x[4] == H("proof", s.statement(j, pub[4]), (k.dot(cw.T) - np.outer(v[0], x[2])) % P if s.uses("column test") else 0, got % P)
        return test


ONE = O([1, 0])
power = lambda d, e: functools.reduce(kmul, [d] * e, ONE)
seal = lambda st: H("seal", st["name"], st["sid"], st["f"], st["s"], sorted(st["p"].items()), sorted(st["v"].items()))


def relation(v, rot, score, link, lam, d=None):
    """The constraints, made homogeneous of degree 3 in x. A value is a line m + w x at the prover, and its point at d at the verifier."""
    x = [0 * ONE, ONE] if d is None else [d]

    def times_(*f):
        out = [ONE]
        for g in f:
            new = [0 * ONE] * (len(out) + len(g) - 1)
            for i, a in enumerate(out):
                for j, b in enumerate(g):
                    new[i + j] = (new[i + j] + kmul(a, b)) % P
            out = new
        return out
    add = lambda *t: [sum(int(c) * f[i] for c, f in t) % P for i in range(len(t[0][1]))]
    (a, kap, E, mu, n), slack = (v[:3], *v[3:7]), v[7:]
    return [add((1, times_(y, y, y)), (-1, times_(y, x, x))) for y in a] + [
        add((1, times_(kap, kap, x)), (-1, times_(kap, x, x))), add((1, times_(n, x, x)), *[(-r, times_(y, x, x)) for r, y in zip(rot, a)]),
        add((score, times_(x, x, x)), (-1, times_(E, x, x)), (-1, times_(kap, n, x)), *[(-1, times_(y, x, x)) for y in slack]), add((link, times_(x, x, x)), (-1, times_(mu, x, x)), (-lam, times_(E, x, x)))] + [
        add((1, times_(y, y, y)), (-1, times_(y, x, x))) for y in slack]


def lift(parts):
    """Values modulo P as one value of the field."""
    return sum(kmul(y, O(np.arange(EP) == i)) for i, y in enumerate(parts)) % P


def folded(g, chi, masks):
    U = [sum(kmul(c, f[e]) for c, f in zip(chi, g)) % P for e in range(DEGREE + 1)]
    for t in range(DEGREE - 1):
        U[t], U[t + 1] = (U[t] + lift([y[0] for y in masks[EP * t:EP * t + EP]])) % P, (U[t + 1] + lift([y[1] for y in masks[EP * t:EP * t + EP]])) % P
    return U


def at_point(g, chi, masks, d): return (sum(kmul(c, f[0]) for c, f in zip(chi, g)) + sum(kmul(lift(masks[EP * t:EP * t + EP]), power(d, t)) for t in range(DEGREE - 1))) % P
