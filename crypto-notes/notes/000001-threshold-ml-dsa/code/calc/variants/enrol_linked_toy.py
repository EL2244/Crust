#!/usr/bin/env python3
# A toy of the linked form of resharing by enrolled pads (proofs/enrolled-pads-commitments.md, section 1): pins at a random point, one tree for a party's own pads, the Johnson radius.
# Run: python3 enrol_linked_toy.py   (needs numpy and cryptography)
# Real: ML-KEM-1024, SHAKE256, the trees, the extension field, the ML-DSA-65 key and the verifier of its signatures. Ideal: the dealer of the first record, and the board, which is a list in memory
# with no signatures and no encoding. Labels hold numbers in place of keys and hashes.
# Each play runs under all rules and with one rule dropped at all parties: 'pins' (their quotients in U), 'all root' or 'pair roots' (in the hash for the point), 'own mask' (a mask for each deal).
import os, math, random, hashlib
import numpy as np
from enrol_toy import *
S8, G = 8, 10                                             # E = F_q[Y]/(Y^8 - 10)
def emul(a, b):
    r = np.zeros(np.broadcast_shapes(a.shape[1:], b.shape[1:]) and (15,) + np.broadcast_shapes(a.shape[1:], b.shape[1:]) or (15,), dtype=np.int64)
    for i in range(S8): r[i:i + S8] = (r[i:i + S8] + a[i] * b % q) % q
    r[:7] = (r[:7] + G * r[8:]) % q
    return r[:S8]
FROB = np.array([pow(G, (q - 1) // S8 * i, q) for i in range(S8)])
def minus(xs, z): a = np.tile((-z % q)[:, None], (1, len(xs))); a[0] = (a[0] + xs) % q; return a
def others(xs, z):
    """the product of x - c over the other conjugates c of z, for each x"""
    c, acc = z.copy(), None
    for _ in range(S8 - 1):
        c = c * FROB % q; acc = minus(xs, c) if acc is None else emul(acc, minus(xs, c))
    return acc
def minimal(xs, z): return emul(others(xs, z), minus(xs, z))[0]          # the minimal polynomial of z at each x
def einv_lin(xs, z): acc = others(xs, z); return acc * inv(emul(acc, minus(xs, z))[0]) % q      # 1/(x - z) for each x
class LCode(Code):
    def __init__(s, n, ell, m, t):
        super().__init__(n, ell, m, t, 2 * t + S8, S8); s.nodes = np.arange(n + 1, n + s.kap + 1)
        d = (s.nodes[:, None] - s.nodes[None, :]) % q; np.fill_diagonal(d, 1); s.w = inv(prod(d, 1)); s.kept = {}
    def point(s, seed, rows):
        v = uniform(seed, 16); g, z = v[:8], v[8:]; pw = [np.eye(S8, dtype=np.int64)[0]]
        for _ in range(rows - 1): pw.append(emul(pw[-1][:, None], g[:, None])[:, 0])
        return np.array(pw).T, z                          # powers of gamma as columns, and z
    def at(s, z):
        """the weights that take a table on the nodes to the value at z"""
        if z.tobytes() not in s.kept:
            f = minus(s.nodes, z); zall = f[:, :1]
            for i in range(1, s.kap): zall = emul(zall, f[:, i:i + 1])
            s.kept[z.tobytes()] = emul(-einv_lin(s.nodes, z) % q * s.w % q, zall * (-1) ** s.kap % q)
        return s.kept[z.tobytes()]
    def pin(s, table, seed): g, z = s.point(seed, len(table)); return emul(g @ table % q, s.at(z)).sum(axis=1) % q
    def quotient(s, seed, y, W, psi, J): g, z = s.point(seed, len(W)); return emul(emul((g @ W - y[:, None]) % q, einv_lin(s.dom[J], z)), psi[:, None])
    def posted(s, values, head): return values @ lagrange(s.dom[head], s.dom[:s.kap]) % q      # U is posted by its values on the first columns
def table(C, K, label): return uniform(H(b'pad', K, label), C.m * C.kap).reshape(C.m, C.kap)
def l_enrol(C, o, k, eks, seed, drop=()):
    keep, post, words, tabs = {}, {}, [], {}
    for j, ek in eks.items():
        keep[j], ct = ek.encapsulate(); t = pad_tree(C, keep[j], (o, k, j)); post[j] = [ct, t.root]; words.append(t.word); tabs[j] = table(C, keep[j], (o, k, j))
    U = Tree(C, (o, k, 'all'), np.vstack(words), H(b'all', seed, o))
    return repin(C, o, k, dict(pairs=post, all=U.root, order=list(eks)), tabs, drop), keep, U
def point_seed(o, k, P, drop=()): return H(b'point', o, k, b'' if 'all root' in drop else P['all'], [(j, v[0], b'' if 'pair roots' in drop else v[1]) for j, v in P['pairs'].items()])
def repin(C, o, k, P, tabs, drop=()):
    for j in tabs: P['pairs'][j][2:] = [C.pin(tabs[j], point_seed(o, k, P, drop))]
    return P
class Own:
    """the dealer's tree: each leaf hashes a salted column of the successor and a salted column of the mask"""
    def __init__(s, C, seed, label, share, drop=()):
        s.tab = table(C, seed, label); s.tab[:, :C.ell] = share; s.W = s.tab @ C.enc % q
        s.M = uniform(H(b'mask', seed, b'' if 'own mask' in drop else label), S8 * C.kap).reshape(S8, C.kap) @ C.enc % q
        raw = hashlib.shake_256(H(b'salts', seed, label)).digest(64 * C.n); s.a = [raw[64 * i:64 * i + 32] for i in range(C.n)]; s.b = [raw[64 * i + 32:64 * i + 64] for i in range(C.n)]
        s.hm = [leaf(label, w, s.b[w], s.M[:, w]) for w in range(C.n)]
        s.L = levels([leaf(label, w, s.a[w] + s.hm[w], s.W[:, w]) for w in range(C.n)]); s.root = H(b'top', *s.L[-1]); s.word, s.salt = s.W, [x + y for x, y in zip(s.a, s.hm)]
    open = Tree.open
def combine2(C, words, pins, pub, c, Z, lab, nl, N2, T2, s1, J, drop):
    """all of U but the mask. A pin is the seed of its point, its value and the names of the blocks that it covers"""
    names = sorted(words, key=repr); v = uniform(s1, S8 * C.m * (len(names) + N2 - T2 + 2) + S8 * len(names))
    chi = dict(zip(names + [('rel', k) for k in range(T2, N2 + 1)] + ['self'], v[:-S8 * len(names)].reshape(-1, S8, C.m)))
    acc = combine(C, words, dict(own=pub['own'], off=pub['off'], lab=lab, next=nl), c, Z, N2, T2, chi, J)
    for name, psi in zip(names, v[-S8 * len(names):].reshape(-1, S8)):
        if 'pins' not in drop and name in pins:
            ps, y, cover = pins[name]; acc = (acc + C.quotient(ps, y, np.vstack([words[x] for x in cover]), psi, J)) % q
    return acc
def blocks(C, pub, cols): return {l: cols[i * C.m:(i + 1) * C.m] for i, l in pub['blocks'].items()}
def tree_share(C, pub, word):
    """the share that the record and the rows of an own tree give"""
    b = blocks(C, pub, word[:, :C.kap] @ lagrange(C.dom[:C.kap], C.nodes[:C.ell]) % q)
    return (pub['off'] + sum(mu * b[l] % q for mu, l, _ in pub['own'])) % q
def formed(o, j, pub, posts, Z, c, root, yp, drop):
    """what dealer and verifier both form: the label of the successor, all pins with their points, and the seed of the weights"""
    nl = (o, 'next', j, pub['name']); pins = dict(pub['pins']); pins[nl] = (H(b'point', nl, root), yp, [nl])
    pins.update({(o, k, j): (point_seed(o, k, P, drop), P['pairs'][j][2], [(o, k, j)]) for k, P in posts.items() if k not in Z})
    record = [pub['name'], pub['root'], [x[:2] for x in pub['own']], pub['off'].tobytes(), [(l, x[0], x[1].tobytes()) for l, x in pub['pins'].items()]]
    return nl, pins, H(b'w', o, j, record, [(point_seed(o, k, P), P['pairs'][j][2].tobytes()) for k, P in posts.items()], sorted(Z), root, yp.tobytes(), *[c[k].tobytes() for k in c])
def l_deal(C, o, j, me, pub, posts, N2, T2, lie=None, drop=(), head=None):
    """head names the columns on which a cheater fits U"""
    trees, use, pads, Z, lab = {}, {}, {}, set(), lambda k: (o, k, j)
    for k in range(1, N2 + 1):
        ct, root, y = posts[k]['pairs'][j]; K = me['dk'].decapsulate(ct); t = pad_tree(C, K, lab(k))
        if lie and lie[0] == 'tree' and lie[1] == k: trees[lab(k)], pads[k], use[lab(k)] = lie[2:5]
        elif t.root != root or (C.pin(table(C, K, lab(k)), point_seed(o, k, posts[k], drop)) != y).any(): Z.add(k); pads[k] = 0 * t.pad
        else: trees[lab(k)], pads[k], use[lab(k)] = t, t.pad, t.word
    if len(Z) >= T2: return None
    s = (me['share'] + (1 if lie == ('share',) else 0)) % q; base, c = list(range(1, T2)), {}
    for k in range(T2, N2 + 1):
        lam = weights([0] + base, k); c[k] = (lam[0] * s % q + sum(l * pads[b] % q for l, b in zip(lam[1:], base)) - pads[k]) % q
    if lie == ('offset',): c[N2][0, 0] = (c[N2][0, 0] + 1) % q
    nl = (o, 'next', j, pub['name']); me['next'] = D = Own(C, me['seed'], nl, s, drop); yp = C.pin(D.tab, H(b'point', nl, D.root))
    nl, pins, s1 = formed(o, j, pub, posts, Z, c, D.root, yp, drop); use[nl] = D.W; use.update(blocks(C, pub, me['own'].word))
    fit = list(head or range(C.kap)); U = (D.M[:, fit] + combine2(C, {l: w[:, fit] for l, w in use.items()}, pins, pub, c, Z, lab, nl, N2, T2, s1, fit, drop)) % q
    if head: U = C.posted(U, fit)
    J = columns(C, s1, U)
    return dict(j=j, Z=Z, c=c, root=D.root, yp=yp, U=U, open={l: t.open(J) for l, t in trees.items()}, own=me['own'].open(J), W=D.W[:, J], a=[D.a[w] for w in J], b=[D.b[w] for w in J], sib=D.open(J)[2])
def l_verify(C, o, d, pub, posts, N2, T2, drop=()):
    j, Z, c = d['j'], d['Z'], d['c']; lab = lambda k: (o, k, j); live = [k for k in range(1, N2 + 1) if k not in Z]
    if set(d['open']) != {lab(k) for k in live} or len(Z) >= T2: return False
    nl, pins, s1 = formed(o, j, pub, posts, Z, c, d['root'], d['yp'], drop); J = columns(C, s1, d['U'])
    if not all(check_tree(C, lab(k), posts[k]['pairs'][j][1], J, *d['open'][lab(k)]) for k in live) or not check_tree(C, pub['label'], pub['root'], J, *d['own']): return False
    words = {lab(k): d['open'][lab(k)][0] for k in live}; words[nl] = d['W']; words.update(blocks(C, pub, d['own'][0]))
    M = (d['U'] @ lagrange(C.dom[:C.kap], C.dom[J]) - combine2(C, words, pins, pub, c, Z, lab, nl, N2, T2, s1, J, drop)) % q
    return check_tree(C, nl, d['root'], J, d['W'], [d['a'][i] + leaf(nl, w, d['b'][i], M[:, i]) for i, w in enumerate(J)], d['sib'])
def l_genesis(C, secret, N, T):
    ps, pubs = genesis(C, secret, N, T)
    for j in ps:
        (mu, l, root), = pubs[j]['own']; ps[j]['own'] = pad_tree(C, ps[j]['keys'][l], l); pubs[j].update(name=b'first', root=root, label=l, blocks={0: l}, pins={})
    return ps, pubs
def successor(o, pub, d):
    """the record of a dealer after a valid deal on a naming that is dropped"""
    nl = (o, 'next', d['j'], pub['name'])
    return dict(own=[(1, nl, None)], off=0 * pub['off'], name=pub['name'], root=d['root'], label=nl, blocks={0: nl}, pins={nl: (H(b'point', nl, d['root']), d['yp'], [nl])})
def l_reshare(C, o, old, pubs, N, T, lies, spoil=None, cheat=None, abandon=False, order=None, drop=()):
    """spoil is the move of corrupt candidates on their posts, cheat is a candidate that takes the share which its own tree gives, and order is that of the deals on the board"""
    dks = {k: mlkem.MLKEM1024PrivateKey.generate() for k in range(1, N + 1)}; seeds = {k: os.urandom(32) for k in dks}; posts, keep, Us = {}, {}, {}
    for k in dks: posts[k], keep[k], Us[k] = l_enrol(C, o, k, {j: p['dk'].public_key() for j, p in old.items()}, seeds[k], drop)
    if spoil: spoil(C, o, posts, Us, keep, lies, drop)
    deals = [d for d in (l_deal(C, o, j, old[j], pubs[j], posts, N, T, lies.get(j), drop) for j in order or old) if d]
    verdict = {d['j']: l_verify(C, o, d, pubs[d['j']], posts, N, T, drop) for d in deals}
    if abandon:
        for d in deals:
            if verdict[d['j']]: old[d['j']]['own'], pubs[d['j']] = old[d['j']]['next'], successor(o, pubs[d['j']], d)
        return verdict
    S = [d for d in deals if verdict[d['j']]][:T]; assert len(S) == T; old.clear()
    new = output(C, o, S, {k: posts[k]['pairs'] for k in posts}, N); name = H(*[d['root'] for d in S]); out = {}
    for k in new:
        new[k].update(name=name, root=posts[k]['all'], label=(o, k, 'all'), blocks={posts[k]['order'].index(l[2]): l for _, l, _ in new[k]['own']},
                      pins={l: (point_seed(o, k, posts[k], drop), posts[k]['pairs'][l[2]][2], [l]) for _, l, _ in new[k]['own']})
        out[k] = dict(share=tree_share(C, new[k], Us[k].word), dk=dks[k]) if k == cheat else claim(C, new[k], keep[k], dks[k])
        out[k].update(own=Us[k], seed=seeds[k])
    d = deals[-1]; by = sum(v.size for v in d['c'].values()) * 23 / 8 + (d['U'].size + d['W'].size + 8) * 23 / 8 + 64 * C.t + 32 * len(d['sib']) + 32 + 3310
    by += sum(x[0].size * 23 / 8 + 32 * C.t + 32 * len(x[2]) for x in list(d['open'].values()) + [d['own']])
    return out, new, verdict, {d['j']: sorted(d['Z']) for d in deals if d['Z']}, by
def tables(C, o, keep): return {j: table(C, K, (o, 4, j)) for j, K in keep[4].items()}
def changed(C, o, posts, Us, add):
    """candidate 4 adds a polynomial to the first row of the block for dealer 3 in its tree of all pads"""
    w = Us[4].word.copy(); w[C.m * 2] = (w[C.m * 2] + add) % q; Us[4] = Tree(C, Us[4].label, w, b'x'); posts[4]['all'] = Us[4].root
def false_block(C, o, posts, Us, keep, lies, drop):
    """candidate 1 posts a false pin to dealer 2, and candidate 4 a tree of all pads with one block changed"""
    posts[1]['pairs'][2][2] = (posts[1]['pairs'][2][2] + 1) % q
    changed(C, o, posts, Us, C.enc[0]); repin(C, o, 4, posts[4], tables(C, o, keep), drop)
def fitted_block(C, o, posts, Us, keep, lies, drop):
    """candidate 4 forms the point, adds the minimal polynomial of z to a block, and posts the pins of its pair trees at the point of the new post"""
    changed(C, o, posts, Us, minimal(C.dom, C.point(point_seed(o, 4, posts[4], drop), 1)[1])); repin(C, o, 4, posts[4], tables(C, o, keep), drop)
def fitted_pair(C, o, posts, Us, keep, lies, drop):
    """the same in the pair tree toward dealer 3, which is corrupt too and opens this tree"""
    tabs = tables(C, o, keep); tabs[3][0] = (tabs[3][0] + minimal(C.nodes, C.point(point_seed(o, 4, posts[4], drop), 1)[1])) % q
    t = Tree(C, (o, 4, 3), tabs[3] @ C.enc % q, b'x'); posts[4]['pairs'][3][1] = t.root; lies[3] = ('tree', 4, t, tabs[3][:, :C.ell], t.word)
    repin(C, o, 4, posts[4], tabs, drop)
def echelon(A, cols):
    """elimination modulo q on the first columns; gives the rows with a pivot, the pivot columns and the other rows"""
    A, piv = A % q, []
    for c in range(cols):
        r = len(piv); A[r:, c] %= q; p = np.flatnonzero(A[r:, c])
        if not len(p): continue
        A[[r, r + p[0]]] = A[[r + p[0], r]]; A[r, c:] = A[r, c:] % q * pow(int(A[r, c]), -1, q) % q
        A[r + 1:, c:] -= A[r + 1:, c:c + 1] * A[r, c:]; piv.append(c)      # entries stay below 2^62 for up to 2^16 pivots
    return A[:len(piv)], piv, A[len(piv):] % q
def solved(R, piv):
    """clears each pivot column above its pivot"""
    for r in range(len(piv) - 1, 0, -1): R[r] %= q; R[:r] -= R[:r, piv[r]:piv[r] + 1] % q * R[r]
    return R % q
def equations(C, seen, N, T, j, drop):
    """Linear equations on the share of dealer j, from two of its deals, the posts, and the pair keys of corrupt candidates. A row holds weights on the share and a constant.
    It gives those from opened columns and pins alone, and those that the difference of the two posted polynomials adds if both hold one mask."""
    m, ell, kap, head, n = C.m, C.ell, C.kap, list(range(C.kap)), C.m * C.ell; b = kap - ell
    pad, cols, pinned, coef, diff = {}, {}, {}, {}, 0        # for each tree: its pad as u times the share plus v, opened columns, pin, and weights in the difference
    for sign, (o, pub, posts, d, keys) in zip((1, -1), seen):
        nl, pins, s1 = formed(o, j, pub, posts, d['Z'], d['c'], d['root'], d['yp'], drop); J = columns(C, s1, d['U']); known = {(o, k, j): pad_tree(C, K, (o, k, j)) for k, K in keys.items()}
        pad.setdefault(pub['label'], (1, -pub['off'] % q)); pad[nl] = (1, 0 * pub['off']); sub = {l[1]: t.pad + d['c'].get(l[1], 0) for l, t in known.items()}
        for k in set(posts) - set(keys):
            lam = weights([0] + list(sub), k); pad[o, k, j] = (lam[0], (sum(l * v % q for l, v in zip(lam[1:], sub.values())) - d['c'].get(k, 0)) % q)
        for l, x in [(pub['label'], d['own'][0]), (nl, d['W'])] + [(l, x[0]) for l, x in d['open'].items() if l not in known]: cols.setdefault(l, []).append((J, x))
        pinned.update(pins); zero = {l: np.zeros((m, kap), dtype=np.int64) for l in [pub['label'], nl] + list(d['open'])}
        comb = lambda words: combine2(C, words, pins, pub, d['c'], d['Z'], lambda k: (o, k, j), nl, N, T, s1, head, drop)
        diff = diff + sign * (comb(zero | {l: t.word[:, head] for l, t in known.items()}) - d['U']); at0 = comb(zero)
        for l in set(zero) - set(known):
            for r in range(m): one = zero[l].copy(); one[r] = 1; coef[l, r] = coef.get((l, r), 0) + sign * (comb(zero | {l: one}) - at0)
    def rows(l, maps):
        """maps[r] takes the table of row r to some values; the result has columns for the blinding of this tree, the share and the constant"""
        u, v = pad[l]; A = np.zeros((len(maps[0]), m * b + n + 1), dtype=np.int64)
        for r, M in enumerate(maps):
            A[:, r * b:(r + 1) * b] = M[:, ell:]; A[:, m * b + r * ell:m * b + (r + 1) * ell] = M[:, :ell] * u % q; A[:, -1] = (A[:, -1] + M[:, :ell] @ v[r]) % q
        return A
    alone, free, rest = [], [], np.zeros((S8 * kap, n + 1), dtype=np.int64); rest[:, -1] = diff.reshape(-1) % q
    for l in pad:
        A = []
        for J, x in cols[l]:
            for r in range(m): A.append(rows(l, [C.enc[:, J].T * (i == r) for i in range(m)])); A[-1][:, -1] -= x[r]
        if l in pinned: g, z = C.point(pinned[l][0], m); A.append(rows(l, [emul(g[:, r:r + 1], C.at(z)) for r in range(m)])); A[-1][:, -1] -= pinned[l][1]
        R, piv, left = echelon(np.vstack(A), m * b); alone.append(left[:, m * b:])
        D = rows(l, [(coef[l, r][:, :, None] % q * C.enc[:, head].T[None] % q).reshape(-1, kap) for r in range(m)]); D = (D - D[:, piv] @ solved(R, piv)) % q
        free.append(np.delete(D[:, :m * b], piv, axis=1)); rest = (rest + D[:, m * b:]) % q
    free = np.hstack(free); left = echelon(np.hstack([free, rest]), free.shape[1])[2][:, free.shape[1]:]
    return np.vstack(alone), left
def two_deals(m, ell, t, drop, n=1024):
    """an honest dealer deals on two namings, each with T - 1 corrupt candidates. Each column that both deals open adds eight equations, which the count leaves out"""
    C = LCode(n, ell, m, t); N, T, j, seen = 4, 3, 1, []
    ps, pubs = l_genesis(C, uniform(os.urandom(32), m * ell).reshape(m, ell), N, T); me, pub = ps[j], pubs[j]
    for o in (1, 2):
        made = {k: l_enrol(C, o, k, {i: p['dk'].public_key() for i, p in ps.items()}, os.urandom(32), drop) for k in range(1, N + 1)}; posts = {k: x[0] for k, x in made.items()}
        d = l_deal(C, o, j, me, pub, posts, N, T, drop=drop); assert l_verify(C, o, d, pub, posts, N, T, drop)
        seen.append((o, pub, posts, d, {k: made[k][1][j] for k in (1, 3)})); me['own'], pub = me['next'], successor(o, pub, d)
    alone, left = equations(C, seen, N, T, j, drop); R, piv, _ = echelon(left, m * ell); true = np.append(me['share'].reshape(-1), 1)
    whole = len(piv) == m * ell and (-solved(R, piv)[:, -1] % q == true[:-1]).all()
    J = [set(columns(C, formed(o, j, pub, posts, d['Z'], d['c'], d['root'], d['yp'], drop)[2], d['U'])) for o, pub, posts, d, _ in seen]
    count = min(m * ell, S8 * (ell - 2 * t - S8)); assert len(piv) == min(m * ell, count + S8 * len(J[0] & J[1]))
    return len(echelon(alone, m * ell)[1]), count, not (left @ true % q).any(), bool(whole)
def main2():
    rho = os.urandom(32); A = F.expand_a(rho); s = np.random.default_rng().integers(-4, 5, (11, 256))
    t1, t0 = F.power2round((F.intt(F.mat(A, F.ntt(s[:5]))) + s[5:]) % q); pk = F.pk_encode(rho, t1); msg = b'after two linked resharings'
    n, ell, t = 6144, 256, 67; D = ell + 2 * t + 7; Ag = math.ceil((1 + 1 / 128) * math.sqrt(n * D))
    print('code: n %d, D %d, agreement %d, escape 2^%.1f' % (n, D, Ag, math.log2(math.comb(Ag - 1, t)) - math.log2(math.comb(n, t))))
    C = LCode(n, ell, 11, t); N, T = 4, 3
    def onward(ps, pubs, drop):
        """the next move on a copy of the state, with the deal of party 4 first on the board: its verdict, and whether three new shares give the key and a valid signature"""
        new, _, v, _, _ = l_reshare(C, 9, {j: dict(p) for j, p in ps.items()}, dict(pubs), N, T, {}, order=[4, 1, 2, 3], drop=drop); got = rebuild(new, [1, 2, 3])
        return v[4], bool((got == s % q).all()), stock_verify(pk, sign(A, pk, got, t0, msg), msg)
    say = 'its next deal passes %s; three new shares give the key %s, and a valid signature %s'
    ps, pubs = l_genesis(C, s % q, N, T)
    ps, pubs, v, Z, by = l_reshare(C, 1, ps, pubs, N, T, {1: ('offset',)}, false_block, 4)
    print('run 1: party 1 posts a false offset, and candidate 1 a false pin. verdicts', v, 'in clear', Z); assert v == {1: False, 2: True, 3: True, 4: True} and Z == {2: [1]}
    for drop in ((), ('pins',)):
        r = onward(ps, pubs, drop); print('party 4 holds a tree that differs from its pads, pins %s: ' % ('not tested' if drop else 'tested') + say % r); assert r == (bool(drop), not drop, not drop)
    v = l_reshare(C, 2, ps, pubs, N, T, {}, abandon=True)
    print('run 2 is abandoned; party 4 deals the share that its tree gives. verdicts', v); assert v == {1: True, 2: True, 3: True, 4: False}
    v = l_reshare(C, 3, ps, pubs, N, T, {1: ('share',)}, abandon=True)
    print('run 3, from the successors, is abandoned too; party 1 deals a false share. verdicts', v); assert v == {1: False, 2: True, 3: True, 4: False}
    ps, pubs, v, Z, by = l_reshare(C, 4, ps, pubs, N, T, {})
    print('run 4, from the successors: party 1 deals its true share, and party 4 still holds its false tree. verdicts', v); assert v == {1: True, 2: True, 3: True, 4: False}
    ok = [stock_verify(pk, sign(A, pk, rebuild(ps, S), t0, msg), msg) for S in ([1, 2, 3], [2, 3, 4], [1, 3, 4])]
    print('stock verifier on signatures from three sets of three new shares:', ok); assert all(ok)
    print('MB of a later deal at 3 of 4: %.1f' % (by / 1e6))
    # a point that is known before one of the roots: the minimal polynomial of z changes a pad and keeps the pin
    for rule, spoil, where in (('all root', fitted_block, 'its tree of all pads'), ('pair roots', fitted_pair, 'its pair tree toward a corrupt dealer')):
        for drop in ((), (rule,)):
            ps, pubs, v, Z, _ = l_reshare(C, 1, *l_genesis(C, s % q, N, T), N, T, {}, spoil, 4, drop=drop); r = onward(ps, pubs, drop); assert all(v.values()) and not Z
            print('candidate 4 fits %s to the point, which %s this root: ' % (where, 'leaves out' if drop else 'reads') + say % r); assert r == (bool(drop), not drop, not drop)
    # one mask for two deals, on a share of 2 rows and on the rows, values and columns of the set S1 of specs/enrolled-pads.md
    for m, ell, t in ((2, 160, 12), (8, 160, 37)):
        for drop in ((), ('own mask',)):
            r = two_deals(m, ell, t, drop); assert r[0] == 0 and r[2] == bool(drop) and r[3] == (bool(drop) and m == 2)
            print('%d rows of %d values, t = %d, %s: columns and pins give %d equations on the share, and the difference of both U gives %d, which hold on it %s; the share is read whole %s' % (m, ell, t, 'one mask for two deals' if drop else 'a mask for each deal', *r))
    # a tree with one pad on each half of the domain: the pin lets one face pass and not the other. The dealer fits U on columns of the half that it uses
    C = LCode(256, 8, 1, 3); N, T, trials = 4, 3, 300
    ps, pubs = l_genesis(C, uniform(b'x', 8).reshape(1, 8), N, T); posts = {k: l_enrol(C, 1, k, {j: p['dk'].public_key() for j, p in ps.items()}, b's')[0] for k in range(1, 5)}
    r = l_deal(C, 1, 2, ps[2], pubs[2], {k: dict(P, pairs={**P['pairs'], 2: P['pairs'][2][:2] + [P['pairs'][2][2] + (k > 1)]}) for k, P in posts.items()}, N, T)
    print('a dealer refuses beside three false pins at 3 of 4:', r is None); assert r is None
    a, b = pad_tree(C, b'a', (1, 4, 1)), pad_tree(C, b'b', (1, 4, 1)); mix = np.hstack([a.word[:, :128], b.word[:, 128:]]); tree = Tree(C, a.label, mix, b's'); assert (a.pad != b.pad).all()
    posts[4]['pairs'][1][1] = tree.root; repin(C, 1, 4, posts[4], {1: table(C, b'a', a.label)})
    for face, x, start in (('pinned', a, 0), ('other', b, 128)):
        for drop in ((), ('pins',)):
            wins = 0
            for i in range(trials):
                ps[1]['seed'] = H(face, i); wins += l_verify(C, 1, l_deal(C, 1, 1, ps[1], pubs[1], posts, N, T, ('tree', 4, tree, x.pad, x.word), drop, range(start, start + C.kap)), pubs[1], posts, N, T, drop)
            near, rare = abs(wins / trials - .123) < .08, wins <= trials / 100; assert near != (face == 'other' and not drop) and near != rare
            print('t = 3, the %s face, pins %s: passes near 1 in 8: %s; at most 1 in 100: %s' % (face, 'not tested' if drop else 'tested', near, rare))
if __name__ == '__main__': main2()
