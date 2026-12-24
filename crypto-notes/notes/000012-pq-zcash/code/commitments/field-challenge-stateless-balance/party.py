"""A stateless party (Adv, the first flow, Resp) and the finisher."""
from collections import namedtuple

import numpy as np

from core import H, encode, vectors
from proof import apply, join
from scheme import decaps, keygen, others
from sets import TIES

Flow = namedtuple('Flow', 'mode i lab rows ties words posts functions string')
Answer = namedtuple('Answer', 'locked shares coins')


class Party:
    """Every call recomputes from the seed. build selects another kernel, noise or derivation of the KEM key, or
    the hardened derivation."""

    def __init__(self, p, seed, v, label, asset=None, build=()):
        self.p, self.args, self.v, self.asset, self.build = p, (seed, v, label, asset), v, asset, build
        self.make()

    def make(self):
        p, (seed, v, label, asset) = self.p, self.args
        sk = H('prf', seed, p.pp, v, asset, label)
        self.pk, self.dk = keygen([sk, 'kem' in self.build])
        hpk = H('hpk', self.pk)
        if 'harden' in self.build:
            sk = H('prf', sk, hpk)
        self.sd = next(sd for sd in (H('prf', sk, 'sd', i, n=24) for i in range(1 << 30)) if p.generator(sd)[1] < p.F.N)
        cw, w = p.commit(self.sd, v, asset)
        w = p.F.decode(w)
        if 'harden' in self.build:
            sk = H('prf', sk, cw)
        self.sk, self.s = sk, p.secret(sk)
        t1 = p.rows(self.s, ['key'] * p.M, p.A, [[sk, 't1', r] for r in range(p.M)])
        t2 = p.rows(self.s, p.t2, vectors(len(p.t2), p.n, p.d, 'row', p.pp, t1.u, cw),
                    [[sk, 't2', r] for r in range(len(p.t2))])
        chosen = [v, w, self.row_asset()][:p.chosen]
        self.rows = join(t1, t2)
        self.adv = [t1.u, t2.u, [x - mu for x, mu in zip(chosen, t2.words)], cw, hpk]
        self.tag, self.id = p.tag(self.adv, v, w, asset), p.identifier(self.adv)

    def row_asset(self):
        """The index that the rows hold."""
        return self.asset

    def shown(self, gamma):
        """The value that enters the sum."""
        return self.v / (gamma - self.row_asset()) if self.p.assets else self.p.F(self.v)

    def mask_traces(self, T, h, totals):
        """The traces T_b that are sent."""
        return T

    def early(self, notes=None):
        return self.p.early(self.adv, self.tag, self.sd, self.v, self.asset, notes)

    def refuses(self, R, pks):
        p, k, off = self.p, len(R), self.p.off
        ids = [p.identifier(a) for a in R]
        return not ((2 <= k <= p.K or 'k' in off) and self.id in ids and len(pks) == k and all(map(p.canonical, R))
                    and len(set(ids)) == len(set(pks)) == len({encode(a[0]) for a in R}) == k
                    and (ids == sorted(ids) or 'order' in off)
                    and ('key digest' in off or all(H('hpk', y) == a[4] for y, a in zip(pks, R))))

    def flow(self, R, pks, V):
        if self.refuses(R, pks):
            return None
        p, k = self.p, len(R)
        mode, lab, i = p.mode(k), p.label(R, V), [p.identifier(a) for a in R].index(self.id)
        layout = p.layout(mode, i)
        names = [y for _, y in layout]
        rows = p.rows(self.s, [y for y, _ in layout], p.row_vectors(self.id, lab, names),
                      [[self.sk, lab, y, 'noise' in self.build] for y in names])
        mu, ties = rows.words, []
        for t in range(TIES * mode.ties):
            chi = p.tie_forms(self.adv, lab, k, i, rows.u, ties)[t]
            ties.append(sum(c * x for c, x in zip(chi, mu)) - mu[t - TIES])
        string = p.flow_string(self.adv, lab, k, i, rows.u, ties)
        per, words, posts, functions = 2 - mode.pair, {}, {}, {}
        for e, j in enumerate(others(k, i)):
            if mode.digits:
                x = [p.F.trace(form * mu[row]) for row, form in (p.digit(0, 3 * e + t) for t in range(3))]
                words[j] = [x[0], x[1] + x[2] * p.F.theta]
            else:
                words[j] = mu[per * e:per * e + per]
            u = H('dg', string) if mode.ties else rows.u[per * e:per * e + per]
            posts[j], functions[j] = p.post(mode, pks[j], [self.sk, lab, j, pks[j]], lab, i, j, u, words[j])
        return Flow(mode, i, lab, rows, ties, words, posts, functions, string)

    def posts(self, R, pks, V):
        flow = self.flow(R, pks, V)
        return flow and flow.posts

    def resp(self, R, pks, V, msg, incoming, nonce='', decline=False, log=None):
        """The nonce is the build's name, optionally followed by a slash and fresh bits."""
        self.make()
        p, off, flow = self.p, self.p.off, self.flow(R, pks, V)
        if flow is None or 'name' not in off and nonce.partition('/')[0] != 'b' * ('kernel' in self.build) \
                or decline and 'filler' not in off:
            return None
        mode, i, lab, gamma = flow.mode, flow.i, flow.lab, p.gamma(R, V)
        if not p.valid_balance(V, gamma) or sorted(incoming) != sorted(flow.posts):
            return None
        ctx, shown = H('ctx', lab, V, msg), self.shown(gamma)
        edges, xs, Xs, views, shares = [], [], [], [], {}
        for j, out in flow.posts.items():
            post = incoming[j]
            if not p.canonical_post(mode, post):
                return None
            f = p.edge_function(decaps(self.dk, post[1]), post[1], lab, j, i)
            if post[3] != f('mac', p.covered(post[:3])).digest(16):
                return None
            mine, theirs = flow.words[j], p.unseal(mode, f, post)
            P, U = None if mode.pair else mine[0] + theirs[0], mine[-1] + theirs[-1]
            Xs.append(p.edge_string(R, lab, i, j, out[0], post[0], P, U, V, gamma))
            x = p.x(Xs[-1])
            xs.append(x)
            edges.append([P, U, mine[-1] + x * (shown if mode.pair else mine[0])])
            own, other = (f, flow.functions[j]) if 'incoming key' in off else (flow.functions[j], f)
            views.append([p.covered(out), p.covered(post), p.share(own, ctx, out, post, x)])
            shares[j] = p.share(other, ctx, post, out, x)
        Z = None if mode.pair else shown + sum(w[0] for w in flow.words.values())
        part, coins = self.answer(flow, ctx, xs, Xs, [e[2] for e in edges], Z, gamma, nonce, decline, log)
        body = p.write_body(mode, part, edges)
        return Answer(p.lock(ctx, i, nonce, views, bytes(len(body)) if decline else body), shares,
                      H('prf', coins, 'clear') if 'clear' in off else None)

    def answer(self, flow, ctx, xs, Xs, Ys, Z, gamma, nonce, decline, log):
        """Step 4 of Resp: the late rows, the last words and the proof."""
        p, mode, F, M = self.p, flow.mode, self.p.F, self.p.M
        st = p.statement(mode, self.adv, self.tag, flow.lab, flow.i, flow.rows.u, flow.ties, xs, Ys, Z, gamma)
        sid, count = p.digest(ctx, st, Xs, nonce), p.late_count(mode)
        late = p.rows(self.s, ['pad'] * count, p.late_vectors(mode, self.adv, flow.lab, sid),
                      [[self.sk, p.late_label(sid, flow.lab), 'late', b] for b in range(count)])
        rows, sent, L, h = join(self.rows, flow.rows, late), [], [], []
        if mode.digits:
            T = [F.trace(m) for m in late.words]
            L, totals = zip(*p.combinations(st, flow.string, sid, late.u, T))
            h = apply(L, rows.words)
            for t, y in zip(self.mask_traces(T, h, totals), h):
                sent += [t, y if 'trace check' in p.off else F(y.b)]
        if count:
            st = p.extend(st, sid, late.a, late.u, L, h)
        if mode.assets:
            def first(eta):
                bar = p.shown(mode, 0, eta, xs, Ys, Z)
                g1 = bar * (gamma - self.row_asset()) - self.shown(gamma) * eta[M + 2] - eta[M]
                return g1 - late.words[0], -bar * eta[M + 2] - eta[-1]
            st.first, sent = first, [F(0)]
        length, code = p.coder.length(st.types), b''
        if not ('stub' in p.off or decline or mode.pair and mode.assets and xs[0] == 0):
            fits = lambda proof: len(p.coder.put(st, proof) or bytes(length + 1)) <= length
            result = p.prove(ctx, st, self.s, rows, [self.sk, sid], fits, 'kernel' in self.build, log)
            if result:
                code = p.coder.put(st, result[0])
                sent = [result[1]] if mode.assets else sent
        code += bytes(0 if 'padding' in p.off else length - len(code))
        return dict(rows=[flow.rows.u], late=late.u, ties=flow.ties, Z=[Z] * (not mode.pair), sent=sent,
                    proof=code), [self.sk, sid]


Session = namedtuple('Session', 'close posts answers edges')


def unlock(p, ctx, i, nonce, posts, shares, locked):
    """The body of rank i, from the posts on its edges and the shares that its partners released."""
    return p.lock(ctx, i, nonce, [[p.covered(posts[i][j]), p.covered(posts[j][i]), shares[j]] for j in sorted(shares)],
                  locked)


def session(p, parties, V, msg, nonce='', notes=None, log=None):
    """Both flows and the finisher. edges[i] lists the triples (P, Upsilon, Y) in the body of rank i."""
    R, pks, k = [a.adv for a in parties], [a.pk for a in parties], len(parties)
    posts = [a.posts(R, pks, V) for a in parties]
    answers = [a.resp(R, pks, V, msg, {j: posts[j][i] for j in others(k, i)}, nonce, log=log)
               for i, a in enumerate(parties)]
    ctx = H('ctx', p.label(R, V), V, msg)
    parts, edges = zip(*(p.read_body(p.mode(k), unlock(p, ctx, i, nonce, posts,
                                                       {j: answers[j].shares[i] for j in others(k, i)},
                                                       answers[i].locked), nonce) for i in range(k)))
    close = dict(R=R, V=V, msg=msg, tags=[a.tag for a in parties], parts=list(parts),
                 early=[a.early(notes and notes[i]) for i, a in enumerate(parties)],
                 edges={(i, j): edges[i][j - 1] for i in range(k) for j in range(i + 1, k)})
    return Session(close, posts, answers, edges)


def roster(p, k, seed, kinds=3):
    """k parties with random values, in assets drawn from 1, ..., kinds."""
    number = lambda tag, i: int.from_bytes(H(tag, seed, i, n=6), 'little')
    asset = lambda i: 1 + number('a', i) % kinds if p.assets else None
    return ranked(Party(p, [seed, i], number('v', i) - 2 ** 47, 'note', asset(i)) for i in range(k))


def ranked(parties):
    return sorted(parties, key=lambda a: a.id)


def sums(pairs):
    """The sum of the values, or the list of sums by asset, without zeros."""
    pairs = list(pairs)
    if all(a is None for _, a in pairs):
        return sum(v for v, _ in pairs)
    total = {a: sum(v for v, b in pairs if b == a) for _, a in pairs}
    return sorted((a, v) for a, v in total.items() if v)


def balance(parties):
    return sums((a.v, a.asset) for a in parties)
