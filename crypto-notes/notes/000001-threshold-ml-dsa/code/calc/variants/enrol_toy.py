#!/usr/bin/env python3
# A toy of resharing by enrolled pads: real ML-KEM-1024, SHAKE256, an ML-DSA-65 key moved twice, a stock verifier at the end. Posts stay in memory as arrays, with no encoding and no decoder's tests of length and range.
# It has no board, approvals, notes or signatures on posts, labels are numbers, and a tree reads the encapsulated key itself. The plays on the key run at 5 of 7 on the plain form's code, the others on small codes.
# Run: python3 enrol_toy.py   (needs numpy and cryptography)
import hashlib, os, random, sys, math
import numpy as np
from cryptography.hazmat.primitives.asymmetric import mlkem, mldsa
import _fips204 as F
q = F.Q
def H(*parts, n=32):
    h = hashlib.shake_256()
    for p in parts:
        p = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(p).to_bytes(4, 'little') + p)
    return h.digest(n)
def uniform(seed, count):
    b = np.frombuffer(hashlib.shake_256(seed).digest(3 * (count + count // 200 + 64)), dtype=np.uint8).astype(np.int64)
    v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
    return v[v < q][:count]
def inv(a):
    a = np.array(a, dtype=np.int64) % q; r = np.ones_like(a); e = q - 2
    while e:
        if e & 1: r = r * a % q
        a = a * a % q; e >>= 1
    return r
def prod(a, axis):
    r = np.ones(np.delete(a.shape, axis), dtype=np.int64)
    for x in np.moveaxis(a, axis, 0): r = r * x % q
    return r
def lagrange(nodes, pts):
    """matrix M with f(pts) = f(nodes) M for polynomials of degree below len(nodes)"""
    nodes, pts = np.array(nodes), np.array(pts)
    d = (nodes[:, None] - nodes[None, :]) % q; np.fill_diagonal(d, 1); w = inv(prod(d, 1))
    diff = (pts[None, :] - nodes[:, None]) % q; hit = diff == 0
    M = inv(np.where(hit, 1, diff)) * w[:, None] % q * prod(np.where(hit, 1, diff), 0)[None, :] % q
    on = hit.any(axis=0); M[:, on] = hit[:, on]
    return M
class Code:
    def __init__(s, n, ell, m, t, blind, sigma):
        s.n, s.ell, s.m, s.t, s.b, s.sig, s.kap = n, ell, m, t, blind, sigma, ell + blind
        s.dom = np.arange(1, n + 1); nodes = np.arange(n + 1, n + s.kap + 1)
        s.enc, s.enc0 = lagrange(nodes, s.dom), lagrange(nodes[:ell], s.dom)
        s.zinv = inv(prod((s.dom[None, :] - nodes[:ell, None]) % q, 0))
def levels(leaves):
    L = [leaves]
    while len(L[-1]) % 2 == 0: L.append([H(L[-1][i], L[-1][i + 1]) for i in range(0, len(L[-1]), 2)])
    return L
def leaf(label, w, salt, col): return H(b'leaf', label, w, salt, col.astype('<u4').tobytes())
class Tree:
    """rows of a word, salted leaves and a Merkle root"""
    def __init__(s, C, label, word, saltkey, pad=None):
        s.label, s.word, s.pad = label, word, pad
        raw = hashlib.shake_256(saltkey).digest(32 * C.n); s.salt = [raw[32 * i:32 * i + 32] for i in range(C.n)]
        s.L = levels([leaf(label, w, s.salt[w], word[:, w]) for w in range(C.n)]); s.root = H(b'top', *s.L[-1])
    def open(s, J, columns=True):
        on, sib = set(J), []
        for lv in s.L[:-1]:
            sib += [lv[i ^ 1] for i in sorted(on) if i ^ 1 not in on]; on = {i >> 1 for i in on}
        sib += [x for i, x in enumerate(s.L[-1]) if i not in on]
        return (s.word[:, J] if columns else None, [s.salt[w] for w in J], sib)
def check_tree(C, label, root, J, cols, salts, sib):
    cur = {w: leaf(label, w, salts[i], cols[:, i]) for i, w in enumerate(J)}; it = iter(sib); size = C.n
    try:
        while size % 2 == 0:
            nxt = {}
            for i in sorted(cur):
                if i >> 1 in nxt: continue
                o = cur[i ^ 1] if i ^ 1 in cur else next(it)
                nxt[i >> 1] = H(cur[i], o) if i % 2 == 0 else H(o, cur[i])
            cur, size = nxt, size // 2
        top = [cur[i] if i in cur else next(it) for i in range(size)]
    except StopIteration: return False
    return H(b'top', *top) == root and next(it, None) is None
def pad_tree(C, K, label):
    v = uniform(H(b'pad', K, label), C.m * C.kap).reshape(C.m, C.kap)
    return Tree(C, label, v @ C.enc % q, H(b'salt', K, label), pad=v[:, :C.ell])
def share_tree(C, seed, label, share):
    """a party commits to its own share again, for its next deal"""
    v = uniform(H(b'next', seed, label), C.m * C.kap).reshape(C.m, C.kap); v[:, :C.ell] = share
    return Tree(C, label, v @ C.enc % q, H(b'salt', seed, label), pad=share)
def weights(xs, at): return [int(v) for v in lagrange(xs, [at])[:, 0]]
def enrol(C, term, k, eks):
    """one post of candidate k; it keeps the shared secrets"""
    post, keep = {}, {}
    for j, ek in eks.items():
        K, ct = ek.encapsulate(); keep[j] = K; post[j] = (ct, pad_tree(C, K, (term, k, j)).root)
    return post, keep
def challenges(C, st, mroot, names, E):
    s1 = H(b'chi', st, mroot); v = uniform(s1, C.sig * C.m * (len(names) + len(E) + 1)).reshape(-1, C.sig, C.m)
    return s1, dict(zip(names + [('rel', k) for k in E] + ['self'], v))
def columns(C, s1, U): return sorted(random.Random(H(b'col', s1, U.tobytes())).sample(range(C.n), C.t))
def combine(C, words, pub, c, Z, N2, T2, chi, J):
    """sum of chi times rows and of psi times relation over Z(X), on the columns J; words maps a name to its columns"""
    base, acc = list(range(1, T2)), np.zeros((C.sig, len(J)), dtype=np.int64)
    for name, w in words.items(): acc = (acc + chi[name] @ w) % q
    own = pub['off'] @ C.enc0[:, J] % q
    for mu, label, _ in pub['own']: own = (own + mu * words[label]) % q
    acc = (acc + chi['self'] @ ((own - words[pub['next']]) % q * C.zinv[J] % q)) % q
    for k in range(T2, N2 + 1):
        lam = weights([0] + base, k); p = lam[0] * own % q
        for l, b in zip(lam[1:], base):
            if b not in Z: p = (p + l * words[pub['lab'](b)]) % q
        if k not in Z: p = p - words[pub['lab'](k)]
        p = (p - c[k] @ C.enc0[:, J]) % q
        acc = (acc + chi[('rel', k)] @ (p * C.zinv[J] % q)) % q
    return acc
def statement(term, j, pub, posts, Z, c, nroot): return H(term, j, nroot, [(m, l, r) for m, l, r in pub['own']], pub['off'].tobytes(), [posts[k][j] for k in sorted(posts)], sorted(Z), *[c[k].tobytes() for k in sorted(c)])
def deal(C, term, j, me, pub, posts, N2, T2, lie=None):
    """the one post of old party j. lie: ('offset',), ('share',), ('open', k) or ('tree', k, word_tree, pad, word)"""
    trees, Z = {l: pad_tree(C, me['keys'][l], l) if l in me['keys'] else share_tree(C, me['seed'], l, me['share']) for _, l, _ in pub['own']}, set()
    use = {l: t.word for l, t in trees.items()}; pads = {}
    for k in range(1, N2 + 1):
        ct, root = posts[k][j]; t = pad_tree(C, me['dk'].decapsulate(ct), (term, k, j))
        if lie and lie[0] == 'tree' and lie[1] == k: trees[t.label], pads[k], use[t.label] = lie[2], lie[3], lie[4]; continue
        if t.root != root or lie == ('open', k): Z.add(k); pads[k] = 0 * t.pad
        else: trees[t.label], pads[k], use[t.label] = t, t.pad, t.word
    s = (me['share'] + (1 if lie == ('share',) else 0)) % q; base, c = list(range(1, T2)), {}
    for k in range(T2, N2 + 1):
        lam = weights([0] + base, k); h = lam[0] * s % q
        for l, b in zip(lam[1:], base): h = (h + l * pads[b]) % q
        c[k] = (h - pads[k]) % q
    nl = (term, 'next', j); trees[nl] = share_tree(C, me['seed'], nl, (s + (1 if lie == ('next',) else 0)) % q); use[nl] = trees[nl].word
    if lie == ('offset',): c[N2][0, 0] = (c[N2][0, 0] + 1) % q
    st = statement(term, j, pub, posts, Z, c, trees[nl].root); r = H(b'mask', me['mseed'], st)
    mask = Tree(C, (term, 'mask', j), uniform(r, C.sig * C.kap).reshape(C.sig, C.kap) @ C.enc % q, H(b'salt', r))
    p2 = dict(pub, lab=lambda k: (term, k, j), next=nl); names = sorted(trees, key=repr)
    s1, chi = challenges(C, st, mask.root, names, range(T2, N2 + 1)); head = list(range(C.kap))
    U = (mask.word[:, head] + combine(C, {l: use[l][:, head] for l in names}, p2, c, Z, N2, T2, chi, head)) % q
    J = columns(C, s1, U)
    return dict(j=j, Z=Z, c=c, nroot=trees[nl].root, mroot=mask.root, U=U, open={l: trees[l].open(J) for l in names}, mopen=mask.open(J, False))
def verify(C, term, d, pub, posts, N2, T2):
    j, Z, c = d['j'], d['Z'], d['c']; nl = (term, 'next', j); p2 = dict(pub, lab=lambda k: (term, k, j), next=nl)
    roots = {l: r for _, l, r in pub['own']}; roots[nl] = d['nroot']; roots.update({(term, k, j): posts[k][j][1] for k in range(1, N2 + 1) if k not in Z})
    names = sorted(roots, key=repr)
    if set(names) != set(d['open']) or len(Z) >= T2: return False
    s1, chi = challenges(C, statement(term, j, pub, posts, Z, c, d['nroot']), d['mroot'], names, range(T2, N2 + 1)); J = columns(C, s1, d['U'])
    if not all(check_tree(C, l, roots[l], J, *d['open'][l]) for l in names): return False
    M = (d['U'] @ lagrange(C.dom[:C.kap], C.dom[J]) - combine(C, {l: d['open'][l][0] for l in names}, p2, c, Z, N2, T2, chi, J)) % q
    return check_tree(C, (term, 'mask', j), d['mroot'], J, M, *d['mopen'][1:])
def size(C, d):
    b = sum(v.size for v in d['c'].values()) * 23 / 8 + d['U'].size * 23 / 8 + 64 + 3309 + 1 + 32 * C.t + 32 * len(d['mopen'][2])
    return b + sum(o[0].size * 23 / 8 + 32 * C.t + 32 * len(o[2]) for o in d['open'].values())
def output(C, term, S, posts, N2):
    """public record of the new sharing, from the deals in S"""
    lam = dict(zip([d['j'] for d in S], weights([d['j'] for d in S], 0))); pubs = {}
    for k in range(1, N2 + 1):
        off = sum(lam[d['j']] * d['c'][k] % q for d in S) % q if k in S[0]['c'] else np.zeros((C.m, C.ell), dtype=np.int64)
        pubs[k] = dict(own=[(lam[d['j']], (term, k, d['j']), posts[k][d['j']][1]) for d in S if k not in d['Z']], off=off)
    return pubs
def claim(C, pub, keep, dk):
    """a new party at any later time: its kept secrets and the public record give its share"""
    keys = {l: keep[l[2]] for _, l, _ in pub['own']}; s = pub['off'].copy()
    for mu, l, root in pub['own']:
        t = pad_tree(C, keys[l], l); assert t.root == root; s = (s + mu * t.pad) % q
    return dict(share=s, keys=keys, dk=dk, seed=os.urandom(32), mseed=os.urandom(32))
def genesis(C, secret, N, T):
    co = [secret] + [uniform(os.urandom(32), secret.size).reshape(secret.shape) for _ in range(T - 1)]; ps, pubs = {}, {}
    for j in range(1, N + 1):
        s = sum(c * pow(j, i, q) % q for i, c in enumerate(co)) % q; K = os.urandom(32); l = (0, j, 0); t = pad_tree(C, K, l)
        pubs[j] = dict(own=[(1, l, t.root)], off=(s - t.pad) % q); ps[j] = dict(share=s, keys={l: K}, dk=mlkem.MLKEM1024PrivateKey.generate(), seed=os.urandom(32), mseed=os.urandom(32))
    return ps, pubs
def sign(A, pk, s, t0, msg):
    s1, s2 = F.centre(s[:5]), F.centre(s[5:]); mu = F.message_rep(pk, msg); rng = np.random.default_rng()
    for _ in range(300):
        y = rng.integers(-F.G1 + 1, F.G1 + 1, (5, 256)); w = F.intt(F.mat(A, F.ntt(y))); w1 = F.high_bits(w); ct = F.challenge(mu, w1)
        ch = F.ntt(F.sample_in_ball(ct)); mul = lambda v: F.centre(F.intt(ch * F.ntt(v) % q))
        z = y + mul(s1); r = (w - mul(s2)) % q; c0 = mul(t0); h = (F.high_bits(r + c0) != F.high_bits(r)).astype(int)
        if abs(z).max() < F.G1 - F.BETA and abs(F.centre(r - F.high_bits(r) * 2 * F.G2)).max() < F.G2 - F.BETA and h.sum() <= F.OMEGA: return F.sig_encode(ct, z, h)
    return None
def stock_verify(pk, sig, msg):
    if sig is None: return False
    try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except Exception: return False
def rebuild(parties, S): return sum(w * parties[k]['share'] % q for k, w in zip(S, weights(S, 0))) % q
def reshare(C, term, old, pubs, N, T, lies, silent, bad_root=None, check=True, abandon=False, board=None):
    new_dk = {k: mlkem.MLKEM1024PrivateKey.generate() for k in range(1, N + 1)}; posts, keep = {}, {}
    for k in range(1, N + 1): posts[k], keep[k] = enrol(C, term, k, {j: p['dk'].public_key() for j, p in old.items()})
    if bad_root: k, j = bad_root; posts[k][j] = (posts[k][j][0], os.urandom(32))
    deals = [deal(C, term, j, old[j], pubs[j], posts, N, T, lies.get(j)) for j in old if j not in silent]
    verdict = {d['j']: verify(C, term, d, pubs[d['j']], posts, N, T) for d in deals}
    if board is not None: board += [(term, d, pubs[d['j']], posts) for d in deals]
    if abandon:                                            # the naming is dropped: each valid dealer's record is now its successor tree
        for d in deals:
            if verdict[d['j']]: pubs[d['j']] = dict(own=[(1, (term, 'next', d['j']), d['nroot'])], off=0 * pubs[d['j']]['off'])
        return verdict
    S = [d for d in deals if verdict[d['j']] or not check][:T]; assert len(S) == T
    old.clear()                                            # the old parties erase and stop; no new party has acted since its enrolment
    new_pubs = output(C, term, S, posts, N)
    return {k: claim(C, new_pubs[k], keep[k], new_dk[k]) for k in range(1, N + 1)}, new_pubs, verdict, {d['j']: sorted(d['Z']) for d in deals if d['Z']}, size(C, deals[-1])
def clear(M, cols):
    """row reduction on the first cols columns; gives the matrix and the number of pivots"""
    M, r = M % q, 0
    for c in range(cols):
        p = np.flatnonzero(M[r:, c])
        if len(p) == 0: continue
        M[[r, r + p[0]]] = M[[r + p[0], r]]; M[r] = M[r] * inv(M[r, c]) % q; f = M[:, c].copy(); f[r] = 0
        M = (M - np.outer(f, M[r])) % q; r += 1
        if r == len(M): break
    return M, r
def two_openings(blind, secret):
    """Two resharings in which all follow the steps. Old places 1 to 4 and new places 1 to 4 are corrupt. A tree of the honest dealer 5 and an honest new place
    opens in the deals of both. Gives the equations that each such tree shows on a row of 256 values, and the key if they fix the share of 5."""
    C, N, T, board = Code(3072, 256, 11, 165, blind, 7), 7, 5, []
    old, pubs = genesis(C, secret, N, T); shares = {j: dict(share=old[j]['share']) for j in range(1, T)}
    new, pubs = reshare(C, 1, old, pubs, N, T, {}, {6, 7}, board=board)[:2]; pads = [pad_tree(C, new[b]['keys'][1, b, 5], (1, b, 5)).pad for b in range(1, T)]
    reshare(C, 2, new, pubs, N, T, {}, {1, 2}, board=board)
    seen = {k: {} for k in (5, 6, 7)}
    for term, d, pub, posts in board:
        names = sorted(d['open'], key=repr)
        J = columns(C, challenges(C, statement(term, d['j'], pub, posts, d['Z'], d['c'], d['nroot']), d['mroot'], names, range(T, N + 1))[0], d['U'])
        for k in seen:
            if (1, k, 5) in names: seen[k].update(zip(J, d['open'][1, k, 5][0].T))
    offsets, counts, rows = next(d['c'] for term, d, _, _ in board if (term, d['j']) == (1, 5)), [], []
    for k, cols in seen.items():                           # the pad is lam[0] times the share of 5 plus a known value
        J, lam = sorted(cols), weights(range(T), k); known = (sum(l * p % q for l, p in zip(lam[1:], pads)) - offsets[k]) % q
        M, r = clear(np.hstack([C.enc[C.ell:, J].T, C.enc[:C.ell, J].T, np.array([cols[w] for w in J])]), blind)
        on, value = M[r:, blind:blind + C.ell], M[r:, blind + C.ell:]
        counts.append(clear(on, C.ell)[1]); rows.append(np.hstack([lam[0] * on % q, value - on @ known.T % q]))
    M, r = clear(np.vstack(rows), C.ell)
    if r < C.ell: return counts, None
    return counts, rebuild({**shares, 5: dict(share=M[:C.ell, C.ell:].T)}, range(1, T + 1))
def main():
    rho = os.urandom(32); A = F.expand_a(rho); s = np.random.default_rng().integers(-4, 5, (11, 256))
    t1, t0 = F.power2round((F.intt(F.mat(A, F.ntt(s[:5]))) + s[5:]) % q); pk = F.pk_encode(rho, t1); msg = b'after two resharings'
    C = Code(3072, 256, 11, 165, 330, 7); N, T = 7, 5
    ps, pubs = genesis(C, s % q, N, T)
    ps, pubs, v, Z, b = reshare(C, 1, ps, pubs, N, T, {1: ('offset',)}, {2}, bad_root=(2, 3))
    print('run 1: party 1 posts a false offset, 2 is silent, candidate 2 gave dealer 3 a false root. verdicts', v, 'in clear', Z)
    assert v == {1: False, 3: True, 4: True, 5: True, 6: True, 7: True}
    v = reshare(C, 2, ps, pubs, N, T, {1: ('next',)}, {2}, abandon=True)
    print('run 2 is abandoned; party 1 commits to a false successor. verdicts', v); assert v[1] is False and all(v[j] for j in range(3, 8))
    ps, pubs, v, Z, b = reshare(C, 3, ps, pubs, N, T, {1: ('share',), 2: ('open', 6)}, set())
    print('run 3, from the successor trees: party 1 deals a false share, 2 opens an honest subshare in clear. verdicts', v, 'in clear', Z)
    assert v[1] is False and all(v[j] for j in range(2, 8))
    sets = [[1, 2, 3, 4, 5], [3, 4, 5, 6, 7], [1, 2, 5, 6, 7]]
    ok = [stock_verify(pk, sign(A, pk, rebuild(ps, S), t0, msg), msg) for S in sets]
    print('stock verifier on signatures from three sets of five new shares:', ok); assert all(ok)
    print('four shares give the key:', bool((rebuild(ps, [1, 2, 3, 4]) == s % q).all()))
    print('MB of a later deal at 5 of 7: %.1f' % (b / 1e6))
    ps, pubs = genesis(C, s % q, N, T)
    ps, pubs, v, Z, b = reshare(C, 1, ps, pubs, N, T, {1: ('offset',)}, set(), check=False)
    ok = [stock_verify(pk, sign(A, pk, rebuild(ps, S), t0, msg), msg) for S in ([1, 2, 3, 4, 5], [3, 4, 5, 6, 7])]
    print('control, proofs not checked: sets without and with the cheated party sign:', ok); assert ok == [True, False]
    # a word between two codewords: a corrupt pair passes with the far one at the rate of the bound
    for t, trials in ((2, 600), (40, 100)):
        C = Code(8 * (8 + 2 * t), 8, 1, t, 2 * t, 7); e = (C.n - C.kap) // 2; wins = 0; N, T = 4, 3
        bound = math.comb(C.n - e - 1, t) / math.comb(C.n, t); sec = uniform(b'x', 8).reshape(1, 8)
        ps, pubs = genesis(C, sec, N, T); posts = {k: enrol(C, 1, k, {j: p['dk'].public_key() for j, p in ps.items()})[0] for k in range(1, 5)}
        near = pad_tree(C, b'near', (1, 4, 1)); D = prod((C.dom[None, :] - C.dom[:C.kap - 1, None]) % q, 0)[None, :]
        far = (near.word + D) % q; mix = near.word.copy(); mix[:, C.kap - 1:C.n - e - 1] = far[:, C.kap - 1:C.n - e - 1]
        nodes = np.arange(C.n + 1, C.n + 9); farpad = (near.pad + prod((nodes[None, :] - C.dom[:C.kap - 1, None]) % q, 0)[None, :]) % q
        da, db = int((mix != near.word).sum()), int((mix != far).sum()); tree = Tree(C, near.label, mix, b's'); posts[4][1] = (posts[4][1][0], tree.root)
        for i in range(trials):
            ps[1]['mseed'] = H(b'trial', t, i)
            wins += verify(C, 1, deal(C, 1, 1, ps[1], pubs[1], posts, N, T, ('tree', 4, tree, farpad, far)), pubs[1], posts, N, T)
        sd = math.sqrt(bound * (1 - bound) / trials)
        print('t = %d, 3 of 4, 8 values on %d columns: radius %d, distances %d and %d; bound %.3g; the share of passes in %d trials lies within four deviations of it, from %.2g to %.2g: %s'
              % (t, C.n, e, da, db, bound, trials, max(bound - 4 * sd, 0), bound + 4 * sd, abs(wins / trials - bound) <= 4 * sd + 1e-9))
    # blinding: 2t columns show nothing if and only if each row has 2t blinding values
    rank = lambda M: clear(M, M.shape[1])[1]
    for b in (20, 10):
        C = Code(256, 8, 1, 10, b, 1); J = random.Random(2).sample(range(256), 20)
        print('blinding %d, 20 columns opened: equations on a pad of 8 values: %d' % (b, rank(C.enc[:, J].T) - rank(C.enc[8:, J].T)))
    for b, low, high in ((165, 140, 165), (330, 0, 0)):
        counts, key = two_openings(b, s % q); other = b'never approved'
        forged = key is not None and stock_verify(pk, sign(A, pk, key, F.power2round((F.intt(F.mat(A, F.ntt(key[:5]))) + key[5:]) % q)[1], other), other)
        print('blinding %d at t = 165, beside four old and four new places: each of three trees shows %d to %d equations on a row of 256 values: %s; forgery: %s' % (b, low, high, all(low <= x <= high for x in counts), forged))
        assert forged == (b == 165)
if __name__ == '__main__': main()
