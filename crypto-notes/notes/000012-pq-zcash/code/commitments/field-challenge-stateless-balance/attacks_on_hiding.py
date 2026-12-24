"""Attacks on hiding and non-malleability. Each takes a scheme, in which a rule may be off, and a seed, and
returns whether it won."""
import numpy as np

from core import H, vectors
from party import Party, balance, roster, session, unlock
from scheme import decaps, keygen, xor
from sets import Q


def setup(p, k, r, kinds=3):
    parties = roster(p, k, r, kinds)
    return parties, balance(parties), [a.adv for a in parties], [a.pk for a in parties]


def edge_x(p, R, V, i, j, out, back, P, U):
    return p.x(p.edge_string(R, p.label(R, V), i, j, out[0], back[0], P, U, V, p.gamma(R, V)))


def quotient(a, b):
    return a / b if not b == 0 else None


def places(p, x):
    return np.fft.fft(x * np.exp(1j * np.pi * np.arange(p.d) / p.d))


def coefficients(p, y):
    return (np.fft.ifft(y) * np.exp(-1j * np.pi * np.arange(p.d) / p.d)).real


def incoming(p, party, post, lab, i, j):
    """The edge function of a post from rank i to the party, which has rank j."""
    return p.edge_function(decaps(party.dk, post[1]), post[1], lab, i, j)


def proof_of(p, close, i):
    st = p.statements(close)[1][i]
    return st, p.decode(st, close['parts'][i]['proof'])


def solve(F, rows):
    """Reduced echelon form, over the prime field, of rows given as lists of integers."""
    rows, out = [[x % F.p for x in r] for r in rows], []
    for col in range(len(rows[0])):
        pivot = next((r for r in rows if r[col]), None)
        if pivot:
            rows.remove(pivot)
            pivot = [x * pow(pivot[col], -1, F.p) % F.p for x in pivot]
            clear = lambda r: [(x - r[col] * y) % F.p for x, y in zip(r, pivot)]
            rows, out = [clear(r) for r in rows], [clear(r) for r in out] + [pivot]
    return out


# ---- builds that disagree

def kernels(p, r):
    """A corrupt partner asks two builds to answer the same contexts."""
    ps, V, R, pks = setup(p, 2, r)
    twin, name = Party(p, *ps[0].args, build=('kernel',)), '' if 'name' in p.off else 'b'
    for msg in range(6):
        first = session(p, ps, V, msg)
        answer = twin.resp(R, pks, V, msg, {1: first.posts[1][0]}, name)
        body = unlock(p, H('ctx', p.label(R, V), V, msg), 0, name, first.posts, {1: first.answers[1].shares[0]},
                      answer.locked)
        st, z = proof_of(p, first.close, 0)
        w = p.decode(st, p.read_body(p.mode(2), body)[0]['proof'])
        with np.errstate(all='ignore'):
            if (np.round(coefficients(p, places(p, z[1] - w[1]) / places(p, z[0] - w[0]))) == twin.s).all():
                return True
    return False


def noise(p, r):
    ps, V, R, _ = setup(p, 2, r)
    a, b = session(p, ps, V, 'm'), session(p, [Party(p, *ps[0].args, build=p.off), ps[1]], V, 'm')
    D = p.types['pad'].D
    shift = -p.F.phi((2 * (b.posts[0][1][0] - a.posts[0][1][0])[0] + D) // (2 * D))
    x = [edge_x(p, R, V, 0, 1, s.posts[0][1], s.posts[1][0], *s.edges[0][0][:2]) for s in (a, b)]
    v = quotient(a.edges[0][0][2] - b.edges[0][0][2] - shift, x[0] - x[1])
    return v is not None and v == ps[0].v


def kem_key(p, r):
    a, b = Party(p, r, r + 7, 'note', build=p.off & {'harden'}), Party(p, r, r + 7, 'note', build=p.off)
    v = quotient(a.tag - b.tag, p.x0(a.adv) - p.x0(b.adv))
    return v is not None and v == a.v


# ---- a weaker lock

def forge(p, R, pks, V, model, words, i=1):
    """A post from rank i to rank 0, beside the rows of model, under the attacker's own key."""
    return p.post(p.mode(len(R)), pks[0], 'own', p.label(R, V), i, 0, model[0], words)


def share_x(p, r, k):
    """Ranks 0 and 1 are honest and rank 2 is corrupt. A guess of the value of rank 0 is tested on the share that
    it releases for a forged post."""
    ps, V, R, pks = setup(p, k, r)
    s, lab = session(p, ps, V, 'm'), p.label(R, V)
    post, f = forge(p, R, pks, V, s.posts[1][0], [p.F(7)] * (k - 2) + [p.F(5)])
    released = ps[0].resp(R, pks, V, 'm', {**{j: s.posts[j][0] for j in range(1, k)}, 1: post}).shares[1]
    P, U, Y = s.edges[0][0]
    out, ctx = s.posts[0][1], H('ctx', lab, V, 'm')
    x = edge_x(p, R, V, 0, 1, out, post, P, U)

    def test(v):
        if k == 3:  # the pad for rank 1 takes the place of the value
            other = s.posts[0][2]
            v = s.close['parts'][0]['Z'][0] - v - p.unseal(p.mode(k), incoming(p, ps[2], other, lab, 0, 2), other)[0]
        return released == p.share(f, ctx, post, out,
                                   edge_x(p, R, V, 0, 1, out, post, v + 7 if k == 3 else None, Y - x * v + 5))

    return test(ps[0].v) and not test(ps[0].v + 1)


def share_x_two(p, r):
    return share_x(p, r, 2)


def share_x_three(p, r):
    return share_x(p, r, 3)


def reads_value(p, R, V, out, post, body, v):
    """Whether a body that answers a forged post with blinder 5 gives the value v."""
    read = p.read_body(p.mode(2), body)
    if read is None:
        return False
    _, U, Y = read[1][0]
    return (Y - U + 5) / edge_x(p, R, V, 0, 1, out, post, None, U) == v


def lock(p, r):
    ps, V, R, pks = setup(p, 2, r)
    s = session(p, ps, V, 'm')
    post, f = forge(p, R, pks, V, s.posts[1][0], [p.F(5)])
    answer, out, ctx = ps[0].resp(R, pks, V, 'm', {1: post}), s.posts[0][1], H('ctx', p.label(R, V), V, 'm')
    known = s.answers[1].shares[0], answer.shares[1], p.share(f, ctx, out, post, None)
    return any(reads_value(p, R, V, out, post, p.lock(ctx, 0, '', [[out, post, share]], answer.locked), ps[0].v)
               for share in known)


def filler(p, r):
    ps, V, R, pks = setup(p, 2, r)
    post, _ = forge(p, R, pks, V, ps[1].posts(R, pks, V)[0], [p.F(5)])
    declined = ps[0].resp(R, pks, V, 'm', {1: post}, decline=True)
    return declined is not None and reads_value(p, R, V, ps[0].posts(R, pks, V)[1], post, xor(
        declined.locked, ps[0].resp(R, pks, V, 'm', {1: post}).locked), ps[0].v)


def repeat(p, r, k):
    """Ranks 0 and 1 are honest and rank 2 is corrupt. A right and a wrong guess of the value of rank 1 are tested
    on rank 0. Returns whether what is visible of the answer repeats."""
    ps, V, R, pks = setup(p, k, r)
    s, lab, out = session(p, ps, V, 'm'), p.label(R, V), []
    P, U, Y = s.edges[1][0]
    x = edge_x(p, R, V, 0, 1, s.posts[0][1], s.posts[1][0], P, U)
    for v in ps[1].v, ps[1].v + 1:
        if k == 3:
            post = s.posts[1][2]
            v = s.close['parts'][1]['Z'][0] - v - p.unseal(p.mode(k), incoming(p, ps[2], post, lab, 1, 2), post)[0]
        post, _ = forge(p, R, pks, V, s.posts[1][0], [v] * (k - 2) + [Y - x * v])
        y = ps[0].resp(R, pks, V, 'm', {**{j: s.posts[j][0] for j in range(1, k)}, 1: post})
        out.append((y.coins, len(y.locked)) == (s.answers[0].coins, len(s.answers[0].locked)))
    return out


def clear_two(p, r):
    return repeat(p, r, 2) == [True, False]


def clear_three(p, r):
    return repeat(p, r, 3) == [True, False]


def length_right(p, r):
    return repeat(p, r, 2)[0]


def length_wrong(p, r):
    return repeat(p, r, 2)[1]


# ---- words used twice or sent astray

def order(p, r):
    """Rank 2 is corrupt. Ranks 1 and 2 change places."""
    ps, V, R, pks = setup(p, 3, r)
    s, lab = session(p, ps, V, 'm'), p.label(R, V)
    again = ps[0].posts([R[0], R[2], R[1]], [pks[0], pks[2], pks[1]], V)
    pad = lambda post, j: p.unseal(p.mode(3), incoming(p, ps[2], post, lab, 0, j), post)[0]
    return again is not None and s.close['parts'][0]['Z'][0] - pad(again[1], 1) - pad(s.posts[0][2], 2) == ps[0].v


def key_digest(p, r):
    ps, V, R, pks = setup(p, 2, r)
    s, (pk, dk) = session(p, ps, V, 'm'), keygen('own')
    again = ps[0].posts(R, [pks[0], pk], V)
    if again is None:
        return False
    f = p.edge_function(decaps(dk, again[1][1]), again[1][1], p.label(R, V), 0, 1)
    _, U, Y = s.edges[0][0]
    x = edge_x(p, R, V, 0, 1, s.posts[0][1], s.posts[1][0], None, U)
    return Y - p.unseal(p.mode(2), f, again[1])[0] == x * ps[0].v


def digest(p, r):
    """All four are honest. The digests in the posts to rank 0 are changed."""
    ps, V, R, pks = setup(p, 4, r)
    s = session(p, ps, V, 'm')
    changed = {j: {0: [H('other')] + s.posts[j][0][1:]} for j in (1, 2, 3)}
    answer = ps[0].resp(R, pks, V, 'm', {j: changed[j][0] for j in changed})
    if answer is None:
        return False
    body = unlock(p, H('ctx', p.label(R, V), V, 'm'), 0, '', {0: s.posts[0], **changed},
                  {j: s.answers[j].shares[0] for j in changed}, answer.locked)
    v = s.close['parts'][0]['Z'][0]
    for j, e, e2 in zip(changed, s.edges[0], p.read_body(p.mode(4), body)[1]):
        v -= (e[2] - e2[2]) / (edge_x(p, R, V, 0, j, s.posts[0][j], s.posts[j][0], *e[:2])
                               - edge_x(p, R, V, 0, j, s.posts[0][j], changed[j][0], *e2[:2]))
    return v == ps[0].v


def late_assets(p, r):
    """All are honest, hold one asset and answer two messages. A guess of value and asset gives the word of the
    late row in each close, and the guess is right if the two agree."""
    ps, V, R, _ = setup(p, p.K, r, kinds=1)
    mode, gamma, M = p.mode(p.K), p.gamma(R, V), p.M

    def late_word(s):
        st, proof = proof_of(p, s.close, 0)
        c, _, zeta = p.read(st, proof)
        part, (ov, _, oa) = s.close['parts'][0], R[0][2]
        xs = [edge_x(p, R, V, 0, 1, s.posts[0][1], s.posts[1][0], *s.edges[0][0][:2])]
        bar = p.shown(mode, c, zeta, xs, [s.edges[0][0][2]], part['Z'] and part['Z'][0])

        def word(v, a):
            shown = v / (gamma - a)
            return (bar - c * shown) * (gamma - a) - shown * (zeta[M + 2] - c * (a - oa)) \
                - (zeta[M] - c * (v - ov)) - part['sent'][0]
        return word

    f, g = (late_word(session(p, ps, V, msg)) for msg in 'mn')
    v, a = ps[0].v, ps[0].asset
    return f(v, a) == g(v, a) and not f(v + 1, a) == g(v + 1, a) and not f(v, a + 1) == g(v, a + 1)


def late_digits(p, r):
    """All four are honest, and answer eight messages. Every equation that holds if the masks m_1, m_2 repeat is
    collected, in the digits of v, of the list rows and of the masks, and the system is solved for v."""
    ps, V, R, _ = setup(p, 4, r)
    F, first, rows = p.F, p.M + len(p.t2), []
    count = len([y for y, _ in p.layout(p.mode(4), 0) if y == 'list'])
    columns = {row: 1 + 2 * e for e, row in enumerate([*range(first, first + count), -2, -1])}
    for msg in range(8):
        st = p.statements(session(p, ps, V, msg).close)[1][0]
        for relation, h in zip(st.L[-2:], st.U[-2:]):
            real, imaginary = [0] * (2 * len(columns) + 2), [0] * (2 * len(columns) + 2)
            for row, c in relation:
                if row == p.M:  # the word of this row is v less its offset
                    real[0], imaginary[0], h = c.a, c.b, h + c * R[0][2][0]
                else:
                    at, c2 = columns[row if row in columns else row - len(st.types)], c * F.theta
                    real[at:at + 2], imaginary[at:at + 2] = (c.a, c2.a), (c.b, c2.b)
            rows += [real[:-1] + [h.a], imaginary[:-1] + [h.b]]
    top = solve(F, rows)[0]
    return not any(top[1:-1]) and F(top[-1]) == ps[0].v


def balance_outside_label(p, r):
    """All three are honest, hold one asset and answer two balances. The pads cancel in the difference of the two
    values Z."""
    ps, V, R, _ = setup(p, 3, r, kinds=1)
    W = V + [(9, 1)]
    Z = [session(p, ps, y, 'm').close['parts'][0]['Z'][0] for y in (V, W)]
    read = lambda a: (Z[0] - Z[1]) / (1 / (p.gamma(R, V) - a) - 1 / (p.gamma(R, W) - a))
    small = [a for a in range(1, 4) if int(read(a) + 2 ** 51) < 2 ** 52]
    return small == [ps[0].asset] and read(small[0]) == ps[0].v


def no_remainder(p, r):
    row = p.rows(p.secret(r), ['pad'], vectors(1, p.n, p.d, r), [r])
    return p.F.phi(row.that[0]) / Q == row.words[0]


def message(p, r):
    """The chain computes msg from the transaction. Rank 1 proves other outputs after the answers."""
    ps, V, _, _ = setup(p, p.K, r)
    notes = ['out%d' % i for i in range(p.K)]
    msg = lambda: H('msg', None if 'message' in p.off else notes)
    close = session(p, ps, V, msg(), notes=notes).close
    assert p.ver(close, notes)
    notes[1] = 'other'
    close['early'][1], close['msg'] = ps[1].early('other'), msg()
    return p.ver(close, notes)
