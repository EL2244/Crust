"""The balance argument (Section C.2) with its extensions (Section D): public algorithms and the verifier.

A name in off switches one rule off. Three names select a form for tests: 'stub' leaves the proof field empty,
'projection' makes the second part of the generator a projection, and 'ties at 3' uses ties from k = 3 on."""
from collections import namedtuple

import numpy as np

from coder import Coder, pack, packed_length, unpack
from core import H, absorb, ints, vectors
from field import Word
from proof import ProofSystem, Statement
from sets import LISTED, SETS, TIES

# ---- the ideal KEM and the ideal early proof

KEYS, EARLY = {}, {}


def keygen(coins):
    dk = H('dk', coins)
    KEYS[H('pk', dk)] = dk
    return H('pk', dk), dk


def encaps(pk, coins):
    ct = H('ct', pk, coins)
    return ct, H('kk', ct, KEYS[pk])


def decaps(dk, ct):
    return H('kk', ct, dk)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


Mode = namedtuple('Mode', 'k pair ties digits assets')


def others(k, i):
    return [j for j in range(k) if j != i]


class Scheme(ProofSystem):
    """An advert is [t1, t2, offsets, cw, H(pk)], and a post is [rows or digest, ciphertext, seal, check].
    V is an integer, or with assets a list of (index, amount) with increasing indices."""

    def __init__(self, name, off=(), types=None):
        super().__init__(name, off, types)
        self.assets, self.has_digits = SETS[name]['assets'], SETS[name]['digits']
        self.chosen = 3 if self.assets else 2  # the words v, w and the asset's index
        self.t2 = ['word'] * self.chosen + ['plain'] * ('plain' in self.types)
        self.cw_bytes = 75 if self.assets else 71
        self.value_bits = 84 if self.assets else 52
        self.Mc = [int.from_bytes(H('Mc', self.pp, i, n=self.cw_bytes), 'little')
                   for i in range(self.value_bits + self.F.N.bit_length())]
        self.coder = Coder(self)

    def mode(self, k):
        ties = 'list' in self.types and k > (2 if 'ties at 3' in self.off else 3)
        return Mode(k, k == 2, ties, ties and self.has_digits, self.assets)

    # ---- the advert

    def generator(self, sd):
        w = sd if 'projection' in self.off else H('G2', sd, n=24)
        return (int.from_bytes(H('G1', sd, n=self.cw_bytes), 'little'),
                int.from_bytes(w, 'little') % (1 << self.F.N.bit_length()))

    def commit(self, sd, v, asset):
        cw, w = self.generator(sd)
        x = v % 2 ** 52 | (asset or 0) << 52 | w << self.value_bits
        for i, column in enumerate(self.Mc):
            cw ^= column * (x >> i & 1)
        return cw.to_bytes(self.cw_bytes, 'little'), w

    def identifier(self, adv):
        return H('id', self.pp, adv)

    def x0(self, adv):
        t1, t2, offsets, cw, hpk = adv
        return self.F.words(absorb('x0', self.pp, t1, t2, None if 'x0 offsets' in self.off else offsets,
                                   None if 'x0 cw' in self.off else cw, hpk), 1)[0]

    def tag_coefficients(self, adv):
        x0 = self.x0(adv)
        return [x0, self.F(1)] + [x0 * x0 * ('tag asset' not in self.off)] * self.assets

    def tag(self, adv, v, w, asset):
        return sum(c * y for c, y in zip(self.tag_coefficients(adv), (v, w, asset)))

    def early(self, adv, tag, sd, v, asset=None, notes=None):
        assert isinstance(sd, bytes) and len(sd) == 24
        cw, w = self.commit(sd, v, asset)
        assert cw == adv[3] and w < self.F.N and tag == self.tag(adv, v, self.F.decode(w), asset)
        assert -2 ** 51 <= v < 2 ** 51 and (0 <= asset < 2 ** 32 if self.assets else asset is None)
        proof = H('early', self.identifier(adv), tag, notes)
        EARLY[proof] = v, asset
        return proof

    # ---- labels and challenges

    def label(self, R, V):
        ids, mode = [self.identifier(a) for a in R], self.mode(len(R))
        return H('lab', self.pp, mode, sorted(ids) if 'order' in self.off else ids,
                 V if mode.pair or mode.assets and 'lab V' not in self.off else None)

    def gamma(self, R, V):
        if self.assets:
            return self.F.words(absorb('gamma', self.pp, None if 'gamma adverts' in self.off else R,
                                       None if 'gamma V' in self.off else V), 1)[0]

    def balance(self, V, gamma):
        return sum(amount / (gamma - index) for index, amount in V) if self.assets else self.F(V)

    def valid_balance(self, V, gamma):
        if not self.assets:
            return isinstance(V, int) and abs(V) < 2 ** 63
        if not all(len(entry) == 2 and all(isinstance(y, int) for y in entry) for entry in V):
            return False
        indices = [a for a, _ in V]
        return indices == sorted(set(indices)) and len(V) <= LISTED and int(gamma) >= 2 ** 32 \
            and all(0 <= a < 2 ** 32 and abs(x) < 2 ** 63 for a, x in V)

    def edge_string(self, R, lab, i, j, ui, uj, P, U, V, gamma):
        if i > j:
            i, j, ui, uj = j, i, uj, ui
        return [self.pp, i, j, R[i], R[j], lab, None if 'x rows' in self.off else [ui, uj],
                [V, gamma] if len(R) == 2 else None, None if 'x sums' in self.off else [P, U]]

    def x(self, X):
        return self.F.words(absorb('x', *X), 1)[0]

    # ---- rows of the first flow

    def layout(self, mode, i):
        """Types and labels of the rows that rank i makes in the first flow."""
        oth = others(mode.k, i)
        if mode.digits:
            rows = [('list', ['row', r]) for r in range((3 * len(oth) + 1) // 2)]
        else:
            rows = [('list' if mode.ties else 'pad', [j, y]) for j in oth for y in ('p', 'nu')[mode.pair:]]
        return rows + [('pad', ['tie', t]) for t in range(TIES * mode.ties)]

    def late_count(self, mode):
        return 2 * mode.digits + mode.assets

    def types_of(self, mode):
        return ['key'] * self.M + self.t2 + [y for y, _ in self.layout(mode, 0)] + ['pad'] * self.late_count(mode)

    def row_vectors(self, adv_id, label, names):
        return np.concatenate([vectors(1, self.n, self.d, 'row', adv_id, label, y) for y in names]
                              + [np.zeros((0, self.n, self.d), np.int64)])

    def tie_forms(self, adv, lab, k, i, u, offsets):
        """The coefficients chi of the first four ties; given their offsets, also those of the last."""
        count = len(u) - TIES
        state = absorb('chi', self.pp, adv, lab, k, i, u[:count])
        chi = self.F.words(state, count * (TIES - 1))
        forms = [chi[t * count:(t + 1) * count] for t in range(TIES - 1)]
        if len(offsets) >= TIES - 1:
            forms.append(self.F.words(absorb('last', u[count:-1], offsets[:TIES - 1], state=state), count))
        return forms

    def flow_string(self, adv, lab, k, i, u, offsets):
        return [self.pp, adv, lab, k, i, u, offsets]

    def digit(self, first, t):
        """Digit t of the list rows, which begin at row first, as a row and a multiplier under the trace."""
        return first + t // 2, self.F.digit_form(t % 2)

    # ---- statements

    def statement(self, mode, adv, tag, lab, i, u, ties, xs, Ys, Z, gamma):
        """The statement without late rows. With digits, st.traces lists the relations over the prime field."""
        t1, t2, offsets, cw, _ = adv
        M, k, layout = self.M, mode.k, self.layout(mode, i)
        b = M + len(t2)  # the first row of the first flow
        a = np.concatenate([self.A, vectors(len(self.t2), self.n, self.d, 'row', self.pp, t1, cw)[:len(t2)],
                            self.row_vectors(self.identifier(adv), lab, [y for _, y in layout])])
        coefficients = self.tag_coefficients(adv)
        L = [[(M + r, c) for r, c in enumerate(coefficients)]]
        U = [tag - sum(c * o for c, o in zip(coefficients, offsets))]
        traces, data = [], [adv, lab, k, i]
        if mode.ties:
            data.append(ties)
            for t, chi in enumerate(self.tie_forms(adv, lab, k, i, u, ties)):
                L.append([(b + len(u) - TIES + t, 1)] + [(b + r, -c) for r, c in enumerate(chi)])
                U.append(-ties[t])
        if mode.digits:
            for e, (x, Y) in enumerate(zip(xs, Ys)):
                row, form = self.digit(b, 3 * e)
                traces += [([self.digit(b, 3 * e + 1), (row, form * x.a)], Y.a),
                           ([self.digit(b, 3 * e + 2), (row, form * x.b)], Y.b)]
            traces.append(([self.digit(M, 0)] + [self.digit(b, 3 * e) for e in range(k - 1)], (Z - offsets[0]).a))
        elif mode.pair and not mode.assets:
            L.append([(b, 1), (M, xs[0])])
            U.append(Ys[0] - xs[0] * offsets[0])
        elif not mode.pair:
            L += [[(b + 2 * e + 1, 1), (b + 2 * e, x)] for e, x in enumerate(xs)]
            U += Ys
            if not mode.assets:
                L.append([(M, 1)] + [(b + 2 * e, 1) for e in range(k - 1)])
                U.append(Z - offsets[0])
        if mode.assets:
            data.append([gamma, [xs[0], Ys[0]] if mode.pair else Z])
        st = Statement(['key'] * M + self.t2[:len(t2)] + [y for y, _ in layout], a, np.concatenate([t1, t2, u]), L, U,
                       data)
        st.traces = traces
        return st

    def trace_string(self, st):
        return [[l, None if 'trace targets' in self.off else target] for l, target in st.traces]

    def digest(self, ctx, st, Xs, nonce):
        return H('st', self.pp, ctx, st.string, self.trace_string(st), Xs, nonce)

    def late_label(self, sid, lab):
        return lab if 'late' in self.off else sid

    def late_vectors(self, mode, adv, lab, sid):
        return self.row_vectors(self.identifier(adv), self.late_label(sid, lab),
                                [['late', b] for b in range(self.late_count(mode))])

    def combinations(self, st, flow, sid, late, T):
        """With digits: the relations for h_1 and h_2, and the sums of gamma U that their traces must add to T."""
        count, first = len(st.traces), len(st.types)
        g = self.F.digits(absorb('combine', flow, sid, late, self.trace_string(st),
                                 None if 'mask traces' in self.off else T), 2 * count)
        out = []
        for b in range(2):
            gb, relation = g[b * count:(b + 1) * count], {first + b: self.F(1)}
            for c, (l, _) in zip(gb, st.traces):
                for row, form in l:
                    relation[row] = relation.get(row, 0) + c * form
            out.append((sorted(relation.items()), sum(c * target for c, (_, target) in zip(gb, st.traces))))
        return out

    def extend(self, st, sid, a, late, L=(), U=()):
        return Statement(st.types + ['pad'] * len(late), np.concatenate([st.a, a]), np.concatenate([st.u, late]),
                         st.L + list(L), st.U + list(U), [st.string[0], sid])

    def shown(self, mode, c, words, xs, Ys, Z):
        """The expression for v-bar in c and the words zeta, or in eta at c = 0."""
        b = self.M + len(self.t2)
        if mode.pair:
            return (c * Ys[0] - words[b]) / xs[0]
        return c * Z - sum(words[b + 2 * e] for e in range(mode.k - 1))

    def product_check(self, mode, adv, xs, Ys, Z, gamma):
        M, (ov, _, oa) = self.M, adv[2]
        return lambda c, zeta, o: (self.shown(mode, c, zeta, xs, Ys, Z) * (c * gamma - zeta[M + 2] - c * oa)
                                   - c * (zeta[M] + c * ov) - zeta[-1] - c * o)

    # ---- seals, shares and locks

    def edge_function(self, kk, ct, lab, i, j):
        state = absorb('edge', kk, ct, lab, i, j)
        return lambda *x: absorb(x, state=state)

    def seal_mask(self, mode, f):
        if mode.digits:
            p, a, b = self.F.digits(f('pad'), 3)
            return [p, a + b * self.F.theta]
        return self.F.words(f('pad'), 2 - mode.pair)

    def covered(self, post):
        """The part of a post that checks, shares and locks read."""
        return post[1:] if 'digest in post' in self.off else post

    def post(self, mode, pk, coins, lab, i, j, u, words):
        ct, kk = encaps(pk, coins)
        f = self.edge_function(kk, ct, lab, i, j)
        post = [u, ct, [w + y for w, y in zip(words, self.seal_mask(mode, f))]]
        return post + [f('mac', self.covered(post)).digest(16)], f

    def unseal(self, mode, f, post):
        return [w - y for w, y in zip(post[2], self.seal_mask(mode, f))]

    def share(self, f, ctx, a, b, x):
        return f('share', ctx, self.covered(a), None if 'one post' in self.off else self.covered(b),
                 x if 'share x' in self.off else None).digest(32)

    def lock(self, ctx, i, nonce, views, body):
        return xor(body, H('lock', ctx, i, nonce, views, n=len(body)))

    # ---- shapes and encodings

    def are_words(self, words, radices):
        return len(words) == len(radices) and all(isinstance(w, Word) and (w.b == 0 or r == self.F.N)
                                                  for w, r in zip(words, radices))

    def grid(self, u, types):
        return isinstance(u, np.ndarray) and u.shape == (len(types), self.d) and u.dtype == np.int64 \
            and (u >= 0).all() and (u < self.columns(types)[0]).all()

    def canonical(self, adv):
        return len(adv) == 5 and self.grid(adv[0], ['key'] * self.M) and self.grid(adv[1], self.t2) and \
            self.are_words(adv[2], [self.F.N] * self.chosen) and all(isinstance(y, bytes) for y in adv[3:]) and \
            len(adv[3]) == self.cw_bytes and len(adv[4]) == 32

    def canonical_post(self, mode, post):
        first = lambda u: isinstance(u, bytes) and len(u) == 32 if mode.ties \
            else self.grid(u, ['pad'] * (2 - mode.pair))
        return len(post) == 4 and first(post[0]) and len(post[1]) == 32 \
            and self.are_words(post[2], self.radices(mode)['edge'][:-1])

    def radices(self, mode):
        """The ranges of the words of an edge (P, Upsilon, Y), and of a party's ties, Z and last words."""
        N, small = self.F.N, self.F.p if mode.digits else self.F.N
        sent = [small, N if 'trace check' in self.off else small] * 2 if mode.digits else [N] * mode.assets
        return dict(edge=[small] * (not mode.pair) + [N, N], ties=[N] * TIES * mode.ties,
                    Z=[small] * (not mode.pair), sent=sent)

    def row_radices(self, types):
        return [self.types[y].D for y in types for _ in range(self.d)]

    def body_radices(self, mode):
        r = self.radices(mode)
        return self.row_radices(self.types_of(mode)[self.M + len(self.t2):]), \
            r['ties'] + r['Z'] + r['sent'] + r['edge'] * (mode.k - 1)

    def write_body(self, mode, part, edges):
        rows, words = self.body_radices(mode)
        return pack(np.concatenate(part['rows'] + [part['late']]).ravel().tolist(), rows) + pack(
            part['ties'] + part['Z'] + part['sent'] + [w for e in edges for w in e[mode.pair:]], words) + part['proof']

    def read_body(self, mode, body, nonce=''):
        """A party's part of the close and its edges, or None."""
        radices, r = self.body_radices(mode), self.radices(mode)
        rows, body = unpack(body, radices[0])
        words, proof = unpack(body, radices[1])
        if rows is None or words is None:
            return None
        rows, words = ints(rows).reshape(-1, self.d), iter(map(self.F.decode, words))
        take = lambda name: [next(words) for _ in r[name]]
        first = len(rows) - self.late_count(mode)
        blocks = [rows[:first]] if mode.ties else np.split(rows[:first], max(mode.k - 1, 1))[:mode.k - 1]
        part = dict(rows=list(blocks), late=rows[first:], ties=take('ties'), Z=take('Z'), sent=take('sent'),
                    proof=proof, nonce=nonce)
        return part, [[None] * mode.pair + take('edge') for _ in range(mode.k - 1)]

    def size(self, close, fixed):
        """Bytes that the verifier reads, without the early proofs and the list V."""
        mode = self.mode(len(close['R']))
        r, (rows, _) = self.radices(mode), self.body_radices(mode)
        each = packed_length(self.row_radices(['key'] * self.M + self.t2)) + self.cw_bytes + 32 \
            + packed_length([self.F.N] * (self.chosen + 1)) \
            + packed_length(rows) + packed_length(r['ties'] + r['Z'] + r['sent'])
        proofs = sum(len(y['proof'] if fixed else y['proof'].rstrip(b'\0')) + len(y['nonce']) for y in close['parts'])
        return mode.k * each + proofs + packed_length(r['edge'] * len(close['edges']))

    # ---- the verifier

    def shapes(self, c):
        """Steps 1 and 2 of Ver, apart from the early proofs."""
        R, parts, off = c['R'], c['parts'], self.off
        k, mode = len(R), self.mode(len(R))
        ids, r = [self.identifier(a) for a in R], self.radices(mode)
        if 'k' not in off and not 2 <= k <= self.K or ids != sorted(set(ids)):
            return False
        types = [y for y, _ in self.layout(mode, 0)]
        blocks = [types] if mode.ties else [types[:2 - mode.pair]] * (k - 1)
        if 'edge rows' not in off and not all(len(y['rows']) == len(blocks) and all(map(self.grid, y['rows'], blocks))
                                              for y in parts):
            return False
        return 'layout' in off or (
            all(map(self.canonical, R)) and self.are_words(c['tags'], [self.F.N] * k)
            and len(parts) == len(c['early']) == k
            and sorted(c['edges']) == [(i, j) for i in range(k) for j in range(i + 1, k)]
            and all(self.are_words(e[mode.pair:], r['edge']) and (not mode.pair or e[0] is None)
                    for e in c['edges'].values())
            and all(self.grid(y['late'], ['pad'] * self.late_count(mode)) for y in parts)
            and all(self.are_words(y[name], r[name]) for y in parts for name in ('ties', 'Z', 'sent')))

    def statements(self, c):
        """Step 3 of Ver: ctx and the statement of each rank, or None if the close is refused."""
        R, V, parts = c['R'], c['V'], c['parts']
        k, mode, gamma, lab = len(R), self.mode(len(R)), self.gamma(R, V), self.label(R, V)
        if not self.valid_balance(V, gamma):
            return None
        ctx, empty = H('ctx', lab, V, c['msg']), np.zeros((0, self.d), np.int64)
        u = [np.concatenate([empty] + y['rows']) for y in parts]
        flows = [self.flow_string(R[i], lab, k, i, u[i], parts[i]['ties']) for i in range(k)]
        if mode.ties:
            dg = [parts[i]['digest'] if 'digest check' in self.off else H('dg', flows[i]) for i in range(k)]
        end = lambda i, j: dg[i] if mode.ties else parts[i]['rows'][j - (j > i)]
        X, x, Y = {}, {}, {}
        for i in range(k):
            for j in range(i + 1, k):
                P, U, Y[i, j] = c['edges'][i, j]
                X[i, j] = X[j, i] = self.edge_string(R, lab, i, j, end(i, j), end(j, i), P, U, V, gamma)
                x[i, j] = x[j, i] = self.x(X[i, j])
                Y[j, i] = U + x[i, j] * (self.balance(V, gamma) if mode.pair else P) - Y[i, j]
                if mode.pair and mode.assets and x[i, j] == 0:
                    return None
        out = []
        for i in range(k):
            part, oth = parts[i], others(k, i)
            xs, Ys, Z = [x[i, j] for j in oth], [Y[i, j] for j in oth], part['Z'] and part['Z'][0]
            st = self.statement(mode, R[i], c['tags'][i], lab, i, u[i], part['ties'], xs, Ys, Z, gamma)
            if self.late_count(mode):
                sid, L, h = self.digest(ctx, st, [X[i, j] for j in oth], part['nonce']), [], []
                if mode.digits:
                    T, second = part['sent'][::2], part['sent'][1::2]
                    for (relation, total), t, y in zip(self.combinations(st, flows[i], sid, part['late'], T), T, second):
                        L.append(relation)
                        h.append(y if 'trace check' in self.off else (t + total) / 2 + y * self.F.theta)
                st = self.extend(st, sid, self.late_vectors(mode, R[i], lab, sid), part['late'], L, h)
                if mode.assets:
                    st.check = self.product_check(mode, R[i], xs, Ys, Z, gamma)
            out.append(st)
        return ctx, out

    def decode(self, st, proof):
        """A proof is a byte string of the fixed length. Tests of the range checks pass a parsed proof."""
        if not isinstance(proof, bytes):
            return proof
        if len(proof) == self.coder.length(st.types) or 'padding' in self.off:
            return self.coder.get(st, proof)

    def ver(self, c, notes=None):
        R, V, parts = c['R'], c['V'], c['parts']
        k, mode = len(R), self.mode(len(R))
        if not self.shapes(c):
            return False
        for i, proof in enumerate(c['early']):
            if proof != H('early', self.identifier(R[i]), c['tags'][i], notes and notes[i]) or proof not in EARLY:
                return False
        rebuilt = self.statements(c)
        if rebuilt is None:
            return False
        for st, part in zip(rebuilt[1], parts):
            proof = self.decode(st, part['proof'])
            if proof is None or not self.verify(rebuilt[0], st, proof, part['sent'][0] if mode.assets else None):
                return False
        if k <= 2 if 'k' in self.off else k == 2:
            return True
        return sum(z for y in parts for z in y['Z']) - sum(e[0] for e in c['edges'].values()) \
            == self.balance(V, self.gamma(R, V))
