#!/usr/bin/env python3
# A toy of the first record after a key generation, in the linked form of enrolled pads: the pin sent with the root, the proof on listed inner products
# and the test of Lemma 0 (proofs/enrolled-pads.md, section 5, with proofs/enrolled-pads-commitments.md, section 1).
# Run: python3 enrol_first_toy.py   (needs numpy and cryptography)
# Real: SHAKE256, the trees, the extension field, both proofs, and the deals of enrol_linked_toy.py. Ideal: the engine that deals the values, and the coin that gives the weights of the lists.
# Each play runs under all rules and with one rule dropped: the lists in the hash of the statement, the second mask, or the pin of a first tree.
import numpy as np
from enrol_linked_toy import *
def sums(wts, values): return (wts % q * values[None] % q).sum(axis=(1, 2)) % q
def combination(C, s1, a, Y, W, M2, pin, J):
    """all of U but the mask M, on the columns J"""
    m = len(W); v = uniform(s1, S8 * (m + 3)); chi, (c1, p1, p2) = v[:S8 * m].reshape(S8, m), v[S8 * m:].reshape(3, S8)
    phi = (M2 - Y @ C.enc0[:, J]) % q
    for r in range(m): phi = (phi + a[:, r] @ C.enc0[:, J] % q * W[r]) % q
    acc = (chi @ W + emul(c1[:, None], M2) + emul(p1[:, None], phi * C.zinv[J] % q)) % q
    return acc if pin is None else (acc + C.quotient(*pin, W, p2, J)) % q
def stated(label, root, pin, wts, lists, late): return H(b'statement', label, root, b'' if pin is None else pin[1].tobytes(), wts.tobytes(), b'' if late else lists.tobytes())
def fold(C, st, mroot, wts):
    psi = uniform(H(b'psi', st, mroot), S8 * len(wts)).reshape(S8, len(wts))
    return psi, np.tensordot(psi, wts % q, 1) % q
def prove(C, seed, tree, face, pin, wts, lists, late=False, masked=True, shift=None):
    """face is the codeword that the prover uses; an honest one is the word under the root"""
    st = stated(tree.label, tree.root, pin, wts, lists, late); tab = uniform(H(b'masks', seed, st), 2 * S8 * C.kap).reshape(2 * S8, C.kap)
    tab[S8:, C.ell - 1] = -tab[S8:, :C.ell - 1].sum(axis=1) % q
    if not masked: tab[S8:] = 0
    mask = Tree(C, (b'mask', st), tab @ C.enc % q, H(b'salts', seed, st)); psi, a = fold(C, st, mask.root, wts)
    Y = (tab[S8:, :C.ell] + (a * face.pad[None] % q).sum(axis=1)) % q
    if shift is not None: Y[:, 0] = (Y[:, 0] + psi @ shift) % q
    s1 = H(b'chi', st, mask.root, Y.tobytes()); head = list(range(C.kap))
    U = (mask.word[:S8, head] + combination(C, s1, a, Y, face.word[:, head], mask.word[S8:, head], pin, head)) % q
    J = columns(C, s1, U)
    return dict(mroot=mask.root, Y=Y, U=U, open=tree.open(J), M2=mask.word[S8:, J], mopen=mask.open(J, False))
def check(C, label, root, pin, wts, lists, d, late=False):
    st = stated(label, root, pin, wts, lists, late); psi, a = fold(C, st, d['mroot'], wts)
    if (d['Y'].sum(axis=1) % q != psi @ lists % q).any(): return False
    s1 = H(b'chi', st, d['mroot'], d['Y'].tobytes()); J = columns(C, s1, d['U'])
    if not check_tree(C, label, root, J, *d['open']): return False
    M = (d['U'] @ lagrange(C.dom[:C.kap], C.dom[J]) - combination(C, s1, a, d['Y'], d['open'][0], d['M2'], pin, J)) % q
    return check_tree(C, (b'mask', st), d['mroot'], J, np.vstack([M, d['M2']]), *d['mopen'][1:])
def reduce_rows(A):
    """row echelon form modulo q, and the pivot columns"""
    A = [[int(x) % q for x in r] for r in A]; piv = []
    for c in range(len(A[0])):
        r = len(piv); k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]; iv = pow(A[r][c], -1, q); A[r] = [x * iv % q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]: f = A[i][c]; A[i] = [(x - f * y) % q for x, y in zip(A[i], A[r])]
        piv.append(c)
        if len(piv) == len(A): break
    return A, piv
def kernel_vector(psi):
    A, piv = reduce_rows(psi); free = next(c for c in range(psi.shape[1]) if c not in piv); x = np.zeros(psi.shape[1], dtype=np.int64); x[free] = 1
    for r, c in enumerate(piv): x[c] = -A[r][free] % q
    return x
def read_share(C, a, Y, blinds):
    """solves Y at each place for the five rows of the share, and for the row of blinds where it has a weight; gives the places where the system has one solution"""
    out = {}
    for i in range(C.ell):
        rows = 6 if i < blinds else 5; A, piv = reduce_rows(np.hstack([a[:, :rows, i], Y[:, i:i + 1]]))
        if piv == list(range(rows)): out[i] = [A[r][rows] for r in range(5)]
    return out
def pinned(C, tab, label, root): ps = H(b'point', label, root); return ps, C.pin(tab, ps)
def combination0(C, s1, gam, y, W, pin, J):
    """all of U but the mask in the proof of Lemma 0, where row 0 holds the share and the other eight rows hold nu"""
    v = uniform(s1, S8 * (len(W) + 2)); chi, (p1, p2) = v[:-2 * S8].reshape(S8, len(W)), v[-2 * S8:].reshape(2, S8)
    acc = (chi @ W + emul(p1[:, None], (W[1:] + gam[:, None] * W[0] - y @ C.enc0[:, J]) % q * C.zinv[J] % q)) % q
    return acc if pin is None else (acc + C.quotient(*pin, W, p2, J)) % q
def prove0(C, seed, tree, face, pin, listed):
    gam = uniform(H(b'gamma', listed), S8); y = (face.pad[1:] + gam[:, None] * face.pad[0]) % q; st = H(b'statement', listed, tree.label, y.tobytes())
    mask = Tree(C, (b'mask', st), uniform(H(b'mask', seed, st), S8 * C.kap).reshape(S8, C.kap) @ C.enc % q, H(b'salts', seed, st))
    s1 = H(b'chi', st, mask.root); head = list(range(C.kap)); U = (mask.word[:, head] + combination0(C, s1, gam, y, face.word[:, head], pin, head)) % q; J = columns(C, s1, U)
    return dict(y=y, mroot=mask.root, U=U, open=tree.open(J), mopen=mask.open(J, False))
def check0(C, label, root, pin, listed, d):
    st = H(b'statement', listed, label, d['y'].tobytes()); s1 = H(b'chi', st, d['mroot']); J = columns(C, s1, d['U'])
    if not check_tree(C, label, root, J, *d['open']): return False
    M = (d['U'] @ lagrange(C.dom[:C.kap], C.dom[J]) - combination0(C, s1, uniform(H(b'gamma', listed), S8), d['y'], d['open'][0], pin, J)) % q
    return check_tree(C, (b'mask', st), d['mroot'], J, M, *d['mopen'][1:])
def two_faces(form, more):
    """Four parties commit to a row of the share and to more rows (blinds or nu), which join the proximity test and the pin of the first deal. The tree of party 1 holds
    its true values on the first half of the domain and others on the second. It proves on the first face and deals the second, and fits U on columns of the half that it uses."""
    C = LCode(256, 8, 1, 3); N, T, trials, rows = 4, 3, 300, 1 + more; draw = lambda tag, *shape: uniform(H(form, tag), math.prod(shape)).reshape(shape)
    co = draw('engine', T, rows, 8); off = draw('offset', 1, 8) * (form == 'lists'); key = (co[0, :1] + off) % q; tabs, trees, ps, pubs = {}, {}, {}, {}
    for j in range(1, N + 1):
        tabs[j] = draw(j, rows, C.kap); tabs[j][:, :8] = sum(c * j ** i for i, c in enumerate(co)) % q
        trees[j] = Tree(C, (b'first', j), tabs[j] @ C.enc % q, H(b'salt', j), pad=tabs[j][:, :8])
        ps[j] = dict(share=(off + tabs[j][:1, :8]) % q, own=trees[j], dk=mlkem.MLKEM1024PrivateKey.generate(), seed=H(b'seed', j))
    a, other = trees[1], draw('other', rows, C.kap); b = Tree(C, a.label, other @ C.enc % q, b's', pad=other[:, :8]); trees[1] = Tree(C, a.label, np.hstack([a.word[:, :128], b.word[:, 128:]]), b's')
    made = {k: l_enrol(C, 1, k, {j: p['dk'].public_key() for j, p in ps.items()}, b's') for k in range(1, N + 1)}; posts = {k: x[0] for k, x in made.items()}
    wts = np.zeros((3, rows, 8), dtype=np.int64); wts[:, 0] = draw('weights', 3, 8) % 256 - 128; wts[np.arange(3), 1, np.arange(3)] = 1
    near = lambda w: abs(w / trials - .123) < .08
    for name, tab, want in (('no pin', None, (1, 1)), ('pin of the true face', tabs[1], (1, 0)), ('pin of the false face', other, (0, 1))):
        pins = {j: None if tab is None else pinned(C, tab if j == 1 else tabs[j], t.label, t.root) for j, t in trees.items()}
        listed = [(t.root, pins[j] and pins[j][1].tobytes()) for j, t in trees.items()]
        if form == 'lists':
            passes = lambda j, seed, face: check(C, face.label, trees[j].root, pins[j], wts, sums(wts, tabs[j][:, :8]), prove(C, seed, trees[j], face, pins[j], wts, sums(wts, tabs[j][:, :8])))
        else:
            passes = lambda j, seed, face: check0(C, face.label, trees[j].root, pins[j], listed, prove0(C, seed, trees[j], face, pins[j], listed))
            y = {j: prove0(C, b's', trees[j], a if j == 1 else trees[j], pins[j], listed)['y'] for j in trees}
            assert (sum(w * y[j] % q for j, w in zip((1, 2, 3), weights([1, 2, 3], 4))) % q == y[4]).all()      # the posted values lie on a polynomial of degree below T
        assert all(passes(j, b's', trees[j]) for j in (2, 3, 4))
        for j, t in trees.items():
            cover = [t.label] + [t.label + (i,) for i in range(1, rows)]
            pubs[j] = dict(own=[(1, t.label, t.root)], off=off, name=H(listed), root=t.root, label=t.label, blocks=dict(enumerate(cover)), pins={t.label: (*pins[j], cover)} if pins[j] else {})
        def deals(x, start):
            """the deals of party 1 on one face that pass"""
            class Face: word, open = x.word, trees[1].open
            tried = (l_deal(C, 1, 1, dict(ps[1], own=Face, share=(off + x.pad[:1]) % q, seed=H(b'try', i)), pubs[1], posts, N, T, head=range(start, start + C.kap)) for i in range(trials))
            return [d for d in tried if l_verify(C, 1, d, pubs[1], posts, N, T)]
        def moved(d):
            """whether the new shares give the key after a move on this deal and two honest ones"""
            S = [d] + [l_deal(C, 1, j, ps[j], pubs[j], posts, N, T) for j in (2, 3)]; assert all(l_verify(C, 1, x, pubs[x['j']], posts, N, T) for x in S)
            new = output(C, 1, S, {k: P['pairs'] for k, P in posts.items()}, N)
            return bool((rebuild({k: claim(C, new[k], made[k][1], None) for k in new}, [2, 3, 4]) == key).all())
        w1, won = sum(passes(1, H(i), a) for i in range(trials)), deals(b, 128); w2 = len(won)
        say = lambda w: 'near 1 in 8' if near(w) else 'at most 1 in 100' if w <= trials / 100 else 'at another rate'
        print('two faces, %s, %s: the proof passes on the true face %s, and the false face deals %s' % (form, name, say(w1), say(w2)))
        assert all(near(w) if x else w <= trials / 100 for w, x in zip((w1, w2), want))
        if tab is None: r = moved(won[0]), moved(deals(a, 0)[0]); print('two faces, %s, no pin: new shares give the key after a deal of the false face %s, and of the true face %s' % (form, *r)); assert r == (False, True)
def main3():
    C = LCode(6144, 256, 6, 67); label = (b'first', b'committee', 1, b'sid'); rng = np.random.default_rng(1)
    tree = pad_tree(C, b'key', label); pin = pinned(C, table(C, b'key', label), label, tree.root)           # five rows of share, one row of blinds
    wts = np.zeros((21, 6, 256), dtype=np.int64); wts[:, :5] = rng.integers(-128, 128, (21, 5, 256)); wts[np.arange(21), 5, np.arange(21)] = 1
    lists = sums(wts, tree.pad); e0 = np.eye(21, dtype=np.int64)[0]; bad = (lists + e0) % q
    run = lambda ls, late=False, **k: check(C, label, tree.root, pin, wts, ls, prove(C, b's', tree, tree, pin, wts, ls, late, **k), late)
    public = lambda d, late=False: fold(C, stated(label, tree.root, pin, wts, lists, late), d['mroot'], wts)      # psi and the folded weights, from public values
    r = run(lists); print('21 true lists on 1,280 values, t = 67: accepted', r); assert r
    r = run(bad), run(bad, shift=e0); print('one false list, with Y true and with Y moved to meet the sum: accepted', r); assert r == (False, False)
    for late in (True, False):
        ls = (lists + kernel_vector(public(prove(C, b's', tree, tree, pin, wts, lists, late), late)[0])) % q
        r = run(ls, late); print('false lists chosen after psi, lists %s the hash: accepted %s' % ('left out of' if late else 'in', r)); assert r == late and (ls != lists).any()
    for masked in (False, True):
        d = prove(C, b's', tree, tree, pin, wts, lists, masked=masked); assert check(C, label, tree.root, pin, wts, lists, d)
        n = sum(v == list(tree.pad[:5, i]) for i, v in read_share(C, public(d)[1], d['Y'], 21).items())
        print('%s the second mask, Y gives the share at %d of 256 places' % ('with' if masked else 'without', n)); assert n == (0 if masked else 256)
    two_faces('lists', 1); two_faces('Lemma 0', S8)      # at t = 3
if __name__ == '__main__': main3()
