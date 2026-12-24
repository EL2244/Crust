#!/usr/bin/env python3
"""Flurry in Python: a reference written from the specification and its vectors.
It takes cSHAKE256, ML-DSA-65 and the shared functions from the reference of Nilas beside it, and adds ML-KEM-1024
(FIPS 203) and each function of the specification. It is slow and not constant-time.
  python3 flurry.py VECTORS          recompute each line; a line that opens with "check" is not in the file
  python3 flurry.py VECTORS --plant  change one constant or step at a time, and show a line that fails
"""
import hashlib, multiprocessing, struct, sys
import numpy as np, nilas as R
from nilas import Obj, Q, K, L, G, H, X, pack, unpack, mul, matvec, need, Abort, Draw, Enc, Dec

# ---------- ML-KEM-1024. Products are convolutions, and the transform is a matrix on even and on odd places. ----------
KQ, DU, DV = 3329, 11, 5
ROOTS = [pow(17, 2 * int(f"{i:07b}"[::-1], 2) + 1, KQ) for i in range(128)]
NTT, INV = (np.array([[pow(g, s * k, KQ) for k in range(128)] for g in ROOTS]) for s in (1, -1))
def ntt(f, m=NTT): return (m @ f.reshape(-1, 128, 2) % KQ).reshape(-1, 256)
def intt(f): return ntt(f, INV.T) * 3303 % KQ
def dot(a, v): return sum(mul(x, [y])[0] for x, y in zip(a, v)) % KQ
def noise(seed, first, n):  # SamplePolyCBD with eta = 2 on the outputs of PRF
    return unpack(b"".join(H(seed + bytes([k]), 128) for k in range(first, first + n)), 1).reshape(n, 256, 4) @ [1, 1, -1, -1]
def kem_matrix(rho):  # SampleNTT on 768 candidates; fewer than 256 pass with a chance far under 2^-256
    entry = lambda i, j: (v := unpack(hashlib.shake_128(rho + bytes([j, i])).digest(1152), 12))[v < KQ][:256]
    return np.array([intt(np.array([entry(i, j) for j in range(4)])) for i in range(4)])
def halves(x): g = hashlib.sha3_512(x).digest(); return g[:32], g[32:]
def compress(x, d): return pack(((x % KQ << d) + KQ // 2) // KQ % (1 << d), d)
def decompress(y, d): return unpack(y, d) * KQ + (1 << d - 1) >> d
def encrypt(ek, m, r):
    t, A, (y, e1), e2 = intt(unpack(ek[:1536], 12)), kem_matrix(ek[1536:]), noise(r, 0, 8).reshape(2, 4, 256), noise(r, 8, 1)
    return compress(np.array([dot(A[:, i], y) for i in range(4)]) + e1, DU) + compress(dot(t, y) + e2 + decompress(m, 1), DV)
def KeyGen_internal(d, z):
    s, e = noise((seeds := halves(d + bytes([4])))[1], 0, 8).reshape(2, 4, 256)
    ek = pack(ntt(np.array([dot(row, s) for row in kem_matrix(seeds[0])]) + e), 12) + seeds[0]
    return ek, pack(ntt(s), 12) + ek + hashlib.sha3_256(ek).digest() + z
def Encaps_internal(ek, m): key, r = halves(m + hashlib.sha3_256(ek).digest()); return key, encrypt(ek, m, r)
def Decaps(dk, c):
    s, ek, h, z = intt(unpack(dk[:1536], 12)), dk[1536:3104], dk[3104:3136], dk[3136:]
    key, r = halves((m := compress(decompress(c[128 * DU:], DV) - dot(s, decompress(c[:128 * DU], DU)), 1)) + h)
    return key if encrypt(ek, m, r) == c else H(z + c, 32)

# ---------- Flurry: parameters, encodings and keyed hashes ----------
R.PREFIX, US1, US2, PEAK, VOUCH, PAIR, SHIFT, DROP = b"flurry/", (1, 7), (1, 3), 640, b"flurry/vouch", b"flurry/pair", 0, 1
ROWS = [Obj(Dmax=d, uy1=(1, 7, 49, 346, y1), uy2=(1, 7, 49, *y2), bw=bw, B=B, R=r) for d, y1, y2, bw, B, r in [
    (3, 2446, (346, 449), 11, 1441100, 50205), (5, 2446, (346, 262), 11, 849300, 50212), (10, 2446, (297,), 11, 403500, 50189),
    (16, 2119, (239,), 12, 265100, 50174), (25, 1682, (186,), 12, 164900, 50142), (40, 1312, (141,), 12, 99400, 50202),
    (64, 1014, (110,), 13, 64700, 50190), (100, 783, (80,), 13, 39300, 50102), (128, 672, (65,), 13, 29700, 50083)]]
def row_of(D): return next(r for r in ROWS if len(D) <= r.Dmax)
def b(*v): return bytes(v)
def u64(*v): return struct.pack(f"<{len(v)}Q", *v)
def enc(S): return b(len(S)) + S  # a set is its size and its rising numbers
def cut(x, n): return [x[o:o + n] for o in range(0, len(x), n)]
def xor(*xs): return np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in xs]).tobytes()
def polys(st, n): return np.array([R.rej_q(st) for _ in range(n)])  # read like a pad modulo q
def below_q(x): v = unpack(x, 23); need(v.max() < Q, "a value of q or more"); return v
def take(state): need(state, "the state is gone"); return state.pop()  # a state is a list that its step empties
def read(x, *fields):  # splits a message; a field is a length, a set, terms, or (length,) for each member of the set
    out, n = [], 0
    for f in fields:
        if f == "set": n, x = (x + b(0))[0], x[1:]
        k = n if f == "set" else 17 + (x + bytes(17))[16] if f == "terms" else n * f[0] if isinstance(f, tuple) else f
        need(len(x) >= k, "bad length"); out.append(x[:k]); x = x[k:]
    need(not x, "bad length"); return out
def nu(S, lst): return len(S) - lst.T + 1
def inside(S, D, lst): return len(S) >= lst.T and R.rises(S, lst.N) and set(S) <= set(D)
def free(i, lst): return [(i - 1 + SHIFT + k) % lst.N + 1 for k in range(lst.T - 1)]
def lagrange(nodes, x):  # the weight of the value at each node in the value at x
    return [np.prod([(x - n) * pow(m - n, -1, Q) for n in nodes if n != m], dtype=object) % Q for m in nodes]
def both(i, j): return b(min(i, j), max(i, j))
mask_sign = cover_sign = lambda i, j: 1 if j > i else -1
def make_list(raw, digest, eks=()):  # makers hold the KEM keys, and verifiers only their digest
    more = dict(lid=G("list", raw + digest).read(64), ek=dict(enumerate(eks, 1)), all=bytes(range(1, raw[2] + 1)))
    return Obj(**vars(R.parse_list(raw)) | more)
def key_id(lst, D, F, salt, terms): return G("key", lst.lid + enc(D) + F + salt + terms).read(64)
def turn(kid, D): return R.exponents(G("turn", kid), len(D))
def spin(kid, mu, S, F, salt, lab): return [0] * len(S) if lab else R.exponents(G("spin", kid + mu + enc(S) + F + salt), len(S))
def statement(lst, D, kid, pk, terms): return lst.lid + enc(D) + kid + pk + terms
def deal(p, dealer, receiver, cm): return polys(G("deal", p.K[dealer + receiver - p.i] + p.lst.lid + b(dealer, receiver) + cm), L)
def agree(k, kid, sender, receiver, total): return G("agree", k + kid + b(sender, receiver) + total).read(32)
def keep_tag(p, stmt, F, share): return G("keep", p.K[p.i] + b(p.i) + stmt + F + pack(share, 23)).read(32)
def bind(bw, rq, ctilde): return G("bind", b(bw) + rq + ctilde).read(64)
def gift(k, kid, giver, taker, inv, amt): return G("gift", k + kid + b(giver, taker) + inv + u64(amt)).read(32)
def label(kid, request): return G("label", kid + request).read(64)
def start(B, nu_D): return (B << 32) // nu_D
def reserve(nu_S): return -(-(PEAK << 32) // nu_S ** 2)
def charge(e, nu_S): return -(-e // nu_S ** 2)
def OpenSum(kind, scope, S, F, ops, e, total, bw, lab=b""):  # as in Nilas, with the label of a gated nonce after the index
    got = [R.padded(kind, scope + b(j) + lab + op, bw) for j, op in zip(S, read(ops, *[48] * len(S)))]
    need(b"".join(cm for cm, _ in got) == F, "an opening does not match its digest")
    return (unpack(total, bw) - sum(X(ej, pad) for ej, (_, pad) in zip(e, got))) % (Q if kind == "share" else 1 << bw)
def public_key(lst, D, kid, F, ops, total):
    return R.rho() + pack(R.Power2Round(OpenSum("share", lst.lid, D, F, ops, turn(kid, D), total, 23))[0], 10)

# ---------- Pair keys. A party is p = (sk, kseed, lst, i, epoch, count). Its application accepts all. ----------
def pair_key(ss, lid, sender, receiver): return G("pair-key", ss + lid + b(sender, receiver)).read(32)
def claim(lid, i): return lid + b(i)
def sealed(x): return x + G("store", x).read(32)  # the stored form
def Waiting(p): return sealed(b(0) + p.lst.lid + b(p.i) + b"".join(p.pair.get(j, bytes(32)) for j in p.lst.all))
def Load(lst, stored, head=b""):  # returns the place and its keys; the head of a waiting state is one zero
    mark, lid, (i,), keys, _ = read(stored, len(head), 64, 1, 32 * lst.N, 32)
    need(stored == sealed(stored[:-32]), "the check value is false")
    need(mark == head and lid == lst.lid and i in lst.all, "the store is of another kind or list")
    return i, dict(zip(lst.all, cut(keys, 32)))
def column(lst, rows, i):  # the request of Join, from the replies to Pair
    return b"".join(cut(rows[j - 1], 4877)[i - j - 1] for j in lst.all[:i - 1])
def listed(p):  # line 1 of Claim and of Pair
    lst, i = p.lst, p.i
    need(lst.key[i] == p.sk.pk and lst.ek[i] == KeyGen_internal(p.kseed[:32], p.kseed[32:])[0], "the list holds other keys")
    need(all(len(k) == 1568 and unpack(k[:1536], 12).max() < KQ for k in lst.ek.values()), "a KEM key fails the input check")
    need(all(map(R.filled, lst.key.values())) and all(any(k[o:o + 48]) for k in lst.ek.values() for o in range(0, 1536, 48)), "a key is blank")
    need(len(set(lst.key.values())) == len(set(lst.ek.values())) == lst.N, "a key stands twice")
def Claim(p, lid0, rnd):
    listed(p), need(lid0 == p.lst.lid, "another list")
    return R.MLDSA_Sign(p.sk, claim(p.lst.lid, p.i), PAIR, rnd)
def Pair(p, request, seed):
    lst, i, coin = p.lst, p.i, lambda n: G("pair-coin", seed + p.kseed + p.lst.lid + b(p.i, n)).read(32)
    listed(p)
    for j, sig in enumerate(read(request, *[3309] * (lst.N - i)), i + 1):
        need(R.MLDSA_Verify(lst.key[j], claim(lst.lid, j), sig, PAIR), "a claim is false")
    made = {j: Encaps_internal(lst.ek[j], coin(j)) for j in lst.all[i:]}
    p.pair = {i: coin(0)} | {j: pair_key(ss, lst.lid, i, j) for j, (ss, _) in made.items()}
    return b"".join(ct + R.MLDSA_Sign(p.sk, lst.lid + b(i, j) + ct, PAIR, coin(127 + j)) for j, (_, ct) in made.items())
def Join(p, request):  # returns what the party stores
    lst, i, (ek, dk) = p.lst, p.i, KeyGen_internal(p.kseed[:32], p.kseed[32:])
    got = {j: read(m, 1568, 3309) for j, m in enumerate(read(request, *[4877] * (i - 1)), 1)}
    need(hasattr(p, "pair") and lst.ek[i] == ek and len({ct for ct, _ in got.values()}) == i - 1, "refused")
    for j, (ct, sig) in got.items(): need(R.MLDSA_Verify(lst.key[j], lst.lid + b(j, i) + ct, sig, PAIR), "a pair message is false")
    p.K = vars(p).pop("pair") | {j: pair_key(Decaps(dk, ct), lst.lid, j, i) for j, (ct, _) in got.items()}
    return sealed(lst.lid + b(i) + b"".join(p.K[j] for j in lst.all))

# ---------- Key generation. A step that makes a state returns its reply and the state. ----------
def Offer(p, seed):
    lst, i, st = p.lst, p.i, G("draw-share", seed + p.K[p.i] + p.lst.lid + b(p.i) + u64(p.epoch, p.count))
    op, a1, a2, p.count = st.read(48), Draw(st, US1, L), Draw(st, US2, K), p.count + 1
    cm, pad = R.padded("share", lst.lid + b(i) + op, 23)
    u, places = {j: deal(p, i, j, cm) for j in lst.all}, free(i, lst)
    f = lambda x: sum(w * v for w, v in zip(lagrange([0] + places, x), [a1] + [u[j] for j in places]))
    e = b"".join(pack((f(j) - u[j]) % Q, 23) for j in lst.all if j not in places)
    return cm + pack((matvec(R.ExpandA(R.rho()), a1) + a2 + pad) % Q, 23) + e, [(p, op, cm)]
def state(p, D, kid, terms, life, **more): return Obj(p=p, D=D, kid=kid, terms=terms, life=life, made=0, next=0, row=row_of(D), **more)
def Open(p, offer, request):
    (maker, op, cm), lst, i = take(offer), p.lst, p.i
    D, F, salt, total, lid, terms = read(request, "set", (64,), 32, 4416, 64, "terms")
    need(lid == lst.lid, "another list")
    need(maker is p and inside(D, lst.all, lst) and i in D and cut(F, 64)[D.index(i)] == cm and R.fit(terms, lst), "refused")
    kid, _ = key_id(lst, D, F, salt, terms), below_q(total)
    return op + b"".join(agree(p.K[j], kid, i, j, total) for j in D if j != i), [state(p, D, kid, terms, cm, F=F, total=total)]
def form_share(p, D, F, kid, e):
    return (below_q(e) + sum(X(a, deal(p, j, p.i, cm)) for j, cm, a in zip(D, cut(F, 64), turn(kid, D)))) % Q
def Finish(p, opened, request, rnd):
    key, lst, i = take(opened), p.lst, p.i
    D, F, kid, (ops, tags, e) = key.D, key.F, key.kid, read(request, 48 * len(key.D), 32 * len(key.D) - 32, 3680)
    pk = public_key(lst, D, kid, F, ops, key.total)
    need(key.p is p and tags == b"".join(agree(p.K[j], kid, j, i, key.total) for j in D if j != i), "a tag is false")
    key.pk, key.share, key.inv, key.ledger = pk, form_share(p, D, F, kid, e), None, np.full(128, start(key.row.B, nu(D, lst)))
    return R.MLDSA_Sign(p.sk, stmt := statement(lst, D, kid, pk, key.terms), VOUCH, rnd) + keep_tag(p, stmt, F, key.share), key

# ---------- Signing in both forms. With a request Commit is the gated one, and its nonce holds lab and S. ----------
def Commit(p, key, seed, request=None):  # key is a key or an opened offer, which stays
    i, row, S, lab = p.i, key.row, b"", b""
    need(key.p is p and (key.terms[17:18] == b(1)) == (request is not None), "the key has the other form")
    if request is not None:
        S, life, n = read(request, "set", (64,), (8,))
        need(inside(S, key.D, p.lst) and i in S and cut(life, 64)[S.index(i)] == key.life and cut(n, 8)[S.index(i)] != b(255) * 8, "refused")
        need(key.next <= (n := int.from_bytes(cut(n, 8)[S.index(i)], "little")) < key.next + 2 ** 20, "the number is out of range")
        key.next, lab = n + 1, label(key.kid, request)
    st, key.made = G("draw-nonce", seed + p.K[i] + key.kid + key.life + lab + u64(key.made)), key.made + 1
    op, y1, y2 = st.read(48), Draw(st, row.uy1, L), Draw(st, row.uy2, K)
    cover = sum(cover_sign(i, j) * polys(G("cover", p.K[j] + lab + both(i, j)), K) for j in S if j != i)
    cm, pad = R.padded("nonce", key.kid + b(i) + lab + op, row.bw)
    body = (Enc((matvec(R.ExpandA(R.rho()), y1) + y2 + cover) % Q, row.bw) + pad) % (1 << row.bw)
    return cm + pack(body, row.bw), [Obj(by=(id(p), key.kid, key.life), y1=y1, op=op, cm=cm, lab=lab, S=S)]
def Reveal(p, key, nonce, request, ctx, M):
    n, i = take(nonce), p.i
    need(not hasattr(n, "rq"), "the nonce is bound")
    S, F, salt, total = n.sent = read(request, "set", (64,), 32, 192 * key.row.bw)
    need(n.by == (id(p), key.kid, key.life), "another key or life made the nonce")
    need(inside(S, key.D, p.lst) and i in S and cut(F, 64)[S.index(i)] == n.cm and len(ctx) <= 255 and n.S in (b"", S), "refused")
    need((key.ledger >= (res := reserve(nu(S, p.lst)))).all(), "the ledger is under the reserve")
    key.ledger, n.res, n.S, n.mu = key.ledger - res, res, S, R.mu_of(H(key.pk, 64), ctx, M)
    n.rq = key.kid + n.mu + n.lab + request
    if not n.lab: return n.op, [n]
    n.cd, slots = G("content", n.rq).read(64), b"".join(n.op if j == i else bytes(48) for j in S)
    return xor(slots, *[G("gate", p.K[j] + n.cd + both(i, j)).read(48 * len(S)) for j in S if j != i]), [n]
def Confirm(p, bound, sent=True):  # the first round of the slow path: the tags to send, or those to expect
    need(bound, "the state is gone")
    need(bound[0].by[0] == id(p), "another party made the nonce")
    need(hasattr(bound[0], "cd"), "no gated Reveal has bound the nonce")
    return b"".join(G("confirm", p.K[j] + bound[0].cd + b(*(p.i, j)[::1 if sent else -1])).read(32) for j in bound[0].S if j != p.i)
def Disclose(p, bound, tags):  # the second round; the bound nonce stays through both
    need(tags == Confirm(p, bound, False), "a tag is false"); return bound[0].op
def challenge_of(kid, mu, lab, S, F, salt, total, ops, row):  # steps 1 to 3 of Answer, which the coordinator runs too
    g = spin(kid, mu, S, F, salt, lab)
    return g, R.Challenge(Dec(OpenSum("nonce", kid, S, F, ops, g, total, row.bw, lab), row.bw), mu, row)
def Answer(p, key, bound, ops):
    S, i, at = (n := take(bound)).S, p.i, n.S.find(p.i)
    need(hasattr(n, "rq"), "the nonce is not bound")
    need(n.by == (id(p), key.kid, key.life) and (not n.lab or ops[48 * at:48 * at + 48] == n.op), "refused")
    g, (_, _, ctilde, c) = challenge_of(key.kid, n.mu, n.lab, *n.sent, ops, key.row)
    key.ledger = key.ledger + n.res  # the reserve comes back also if the peak test fails
    need((e := R.Charge(c)).max() <= PEAK << 32, "the peak test")
    key.ledger, bd = key.ledger - charge(e, nu(S, p.lst)), bind(key.row.bw, n.rq, ctilde)
    masks = sum(mask_sign(i, j) * polys(G("mask", p.K[j] + key.kid + bd + both(i, j)), L) for j in S if j != i)
    return pack((X(g[at], n.y1) + mul(c, lagrange(S, 0)[at] * key.share % Q) + masks) % Q, 23)

# ---------- Restart and verification ----------
def Enter(p, request, seed):
    n, p.count = p.count, p.count + 1  # a refused Enter counts
    (D, kid, pk, terms, F, e, keep, salt), i = read(request, "set", 64, 1952, "terms", (64,), 3680, 32, 32), p.i
    need(inside(D, p.lst.all, p.lst) and i in D, "refused")
    need(keep == keep_tag(p, statement(p.lst, D, kid, pk, terms), F, share := form_share(p, D, F, kid, e)), "the share is false")
    inv = G("invite", seed + p.K[i] + kid + b(i) + u64(p.epoch, n) + salt).read(64)
    return inv, state(p, D, kid, terms, inv, pk=pk, share=share, inv=inv, ledger=np.zeros(128, np.int64))
def Give(p, key, request):
    (i,), inv, amt = read(request, 1, 64, 8)
    need(key.p is p and i in key.D and (amt := int.from_bytes(amt, "little")) < 2 ** 56 and (key.ledger >= amt).all(), "refused")
    key.ledger = key.ledger - amt
    return gift(p.K[i], key.kid, p.i, i, inv, amt)
def Take(p, key, request):
    inv, *gifts = read(request, 64, *[41] * max(1, (len(request) - 64) // 41))
    entries, who = [struct.unpack("<BQ32s", x) for x in gifts], [x[0] for x in gifts]
    need(key.p is p and who == sorted(set(who) & set(key.D)) and all(a < 2 ** 56 for _, a, _ in entries), "refused")
    need(key.inv == inv, "the key holds no such invitation")
    key.inv = None
    kept = {j: amt for j, amt, tag in entries if tag == gift(p.K[j], key.kid, j, p.i, inv, amt)}
    key.ledger = key.ledger + kept.pop(p.i, 0) + sum(sorted(kept.values(), reverse=True)[p.lst.T - DROP:])
def CheckCertificate(raw, digest, cert):
    lst = make_list(raw, digest)
    need(len(set(lst.key.values())) == lst.N, "a key stands twice")
    D, kid, pk, terms, who, *vouch = read(cert, "set", 64, 1952, "terms", lst.T, *[3309] * lst.T)
    need(inside(D, lst.all, lst) and inside(who, D, lst) and R.fit(terms, lst), "bad certificate")
    for j, v in zip(who, vouch): need(R.filled(lst.key[j]) and R.MLDSA_Verify(lst.key[j], statement(lst, D, kid, pk, terms), v, VOUCH), "a vouch is false")
    return pk, terms

# ---------- An honest coordinator. It yields each message under a word of its name, with checks beside them. ----------
def each(word, values): return [(word, v) for v in values]
def flip(x, at): return x[:at] + b(x[at] ^ 1) + x[at:][1:]
def aborts(what, why, step, *args):
    try: step(*args); return f"check: {what} aborts", False
    except Abort as got: return f"check: {what} aborts", str(got) == why
def to(i, S, tags): return b"".join(cut(t, 32)[S.replace(b(j), b"").index(i)] for j, t in zip(S, tags) if j != i)
def NewKey(P, key, lst, D, terms, salt, fresh):  # fills key[i] for each maker, and key[0] with what the coordinator keeps
    offers, held = zip(*[Offer(P[i], seed) for i, seed in [(i, fresh()) for i in D]])
    a = turn(kid := key_id(lst, D, F := b"".join(o[:64] for o in offers), salt, terms), D)
    total = pack(sum(X(aj, below_q(o[64:4480])) for aj, o in zip(a, offers)) % Q, 23)
    yield from each("offer", offers) + [("open request", request := enc(D) + F + salt + total + lst.lid + terms)]
    replies, opened = zip(*[Open(P[i], h, request) for i, h in zip(D, held)])
    yield from each("open reply", replies) + [aborts("a second Open", "the state is gone", Open, P[D[0]], held[0], request)]
    pk = public_key(lst, D, kid, F, ops := b"".join(r[:48] for r in replies), total)
    dealt = [dict(zip([n for n in lst.all if n not in free(j, lst)], cut(o[4480:], 3680))) for j, o in zip(D, offers)]
    e = [pack(sum(X(aj, below_q(d[i])) for aj, d in zip(a, dealt) if i in d) % Q, 23) for i in D]
    requests = [ops + to(i, D, [r[48:] for r in replies]) + ei for i, ei in zip(D, e)]
    yield from [("key identifier", kid), ("public key", pk)] + each("finish request", requests)
    yield aborts("a false tag at Finish", "a tag is false", Finish, P[D[0]], opened[0][:], flip(requests[0], len(ops)), b"")
    done, keys = zip(*[Finish(P[i], o, r, bytes(32)) for i, o, r in zip(D, opened, requests)])
    cert = (head := enc(D) + kid + pk + terms) + D[:lst.T] + b"".join(d[:3309] for d in done[:lst.T])
    key |= dict(zip(D, keys)) | {0: Obj(kid=kid, pk=pk, terms=terms, row=row_of(D), life=dict(zip(D, cut(F, 64))), cert=cert,
                                        enter={i: head + F + ei + d[3309:] for i, ei, d in zip(D, e, done)})}
    yield from each("finish reply", done) + [("certificate", cert)]
def Session(P, key, S, ctx, M, salt, fresh, numbers=None):  # numbers select the gated form
    kid, pk, row, one, lab = key[0].kid, key[0].pk, key[0].row, (P[S[0]], key[S[0]]), b""
    ask = numbers and enc(S) + b"".join(key[0].life[i] for i in S) + u64(*numbers)
    if ask: yield from [("commit request", ask), ("label", lab := label(kid, ask))]
    made, nonces = zip(*[Commit(P[i], key[i], seed, ask) for i, seed in [(i, fresh()) for i in S]])
    g = spin(kid, mu := R.mu_of(H(pk, 64), ctx, M), S, F := b"".join(m[:64] for m in made), salt, lab)
    total = pack(sum(X(gj, unpack(m[64:], row.bw)) for gj, m in zip(g, made)) % (1 << row.bw), row.bw)
    yield from each("commitment", made) + [("reveal request", request := enc(S) + F + salt + total)]
    yield aborts("the slow path before Reveal", "no gated Reveal has bound the nonce", Disclose, one[0], nonces[0], b"")
    yield aborts("an Answer before Reveal", "the nonce is not bound", Answer, *one, nonces[0][:], b"")
    before, (replies, bound) = one[1].ledger, zip(*[Reveal(P[i], key[i], n, request, ctx, M) for i, n in zip(S, nonces)])
    yield from each("gated reply" if lab else "opening", replies)
    yield "check: Reveal holds back 640 units over nu squared", set((before - one[1].ledger) * nu(S, one[0].lst) ** 2) == {640 << 32}
    yield aborts("a Reveal on a bound nonce", "the nonce is bound", Reveal, *one, bound[0][:], request, ctx, M + b(0))
    ops = xor(*replies) if lab else b"".join(replies)
    if lab:  # the slow path, which is needed only if the xor fails the digests
        yield from each("confirmation", tags := [Confirm(P[i], n) for i, n in zip(S, bound)]) + [("openings", ops)]
        yield aborts("a false tag on the slow path", "a tag is false", Disclose, one[0], bound[0], flip(to(S[0], S, tags), 0))
        yield aborts("another party's nonce on the slow path", "another party made the nonce", Disclose, P[S[1]], bound[0], to(S[1], S, tags))
        yield "check: the slow path gives the openings", ops == b"".join(Disclose(P[i], n, to(i, S, tags)) for i, n in zip(S, bound))
    challenge = challenge_of(kid, mu, lab, S, F, salt, total, ops, row)[1]
    if not lab: yield from [("commitment hash", challenge[2]), ("binding", bind(row.bw, kid + mu + request, challenge[2]))]
    yield from each("response", replies := [Answer(P[i], key[i], n, ops) for i, n in zip(S, bound)])
    z = R.centre(sum(map(below_q, replies)), Q)  # Combine adds X^kappa later, which is the same wherever z can pass
    yield "signature", (sig := R.Combine([z], pk, challenge, b"", None) or b"")
    yield "check: the signature verifies", R.Verify(pk, key[0].terms, 150, ctx, M, sig) and not R.MLDSA_Verify(pk, M + b(0), sig, ctx)
    yield aborts("a second Reveal on a nonce", "the state is gone", Reveal, *one, nonces[0], request, ctx, M)
    yield aborts("a second Answer on a nonce", "the state is gone", Answer, *one, bound[0], ops)

# ---------- The vector file ----------
def steps(val):  # val(word) reads the input on the next line
    R.CONFIG.domain, D, key, gated, fresh = val("domain"), b(1, 2, 3, 4), {}, {}, lambda: val("seed")
    sk, kseed = [R.KeyGen_internal(fresh()) for _ in D], [fresh() for _ in D]
    raw, eks = val("list head") + b"".join(k.pk for k in sk), [KeyGen_internal(s[:32], s[32:])[0] for s in kseed]
    lst = make_list(raw, digest := G("kem-keys", R.rho() + b"".join(eks)).read(64), eks)
    P = {i: Obj(sk=sk[i - 1], kseed=kseed[i - 1], lst=lst, i=i, epoch=9, count=0) for i in D}
    yield from [("list hash", lst.lid), ("rho", R.rho())]
    seeds, claims = [fresh() for i in D], [Claim(P[i], lst.lid, bytes(32)) for i in D[1:]]
    yield "stored seed", sealed(kseed[0])
    yield from each("claim", claims)
    yield aborts("a Claim on another list", "another list", Claim, P[2], flip(lst.lid, 0), bytes(32))
    yield aborts("a false claim", "a claim is false", Pair, P[2], flip(claims[1] + claims[2], -9), seeds[1])
    yield aborts("claims in each other's place", "a claim is false", Pair, P[2], claims[2] + claims[1], seeds[1])
    yield aborts("a Pair with no claims", "bad length", Pair, P[1], b"", seeds[0])
    yield from each("pair reply", pairs := [Pair(P[i], b"".join(claims[i - 1:]), seeds[i - 1]) for i in D])
    yield "secret", Decaps(KeyGen_internal(kseed[1][:32], kseed[1][32:])[1], read(pairs[0], 1568, 3 * 4877 - 1568)[0])
    sent = lambda i: column(lst, pairs, i)
    yield "waiting state", (waiting := Waiting(P[2]))
    yield "check: the waiting state loads", Load(lst, waiting, b(0)) == (2, {1: bytes(32)} | P[2].pair)
    yield aborts("a waiting state less its first byte", "the check value is false", Load, lst, waiting[1:])
    yield aborts("a false pair message", "a pair message is false", Join, P[4], flip(sent(4), 0))
    yield from each("stored keys", stored := [Join(P[i], sent(i)) for i in D])
    yield "check: stored keys load", all(Load(lst, stored[i - 1]) == (i, P[i].K) for i in D)
    yield aborts("a torn store", "the check value is false", Load, lst, stored[0][:-64] + bytes(32) + stored[0][-32:])
    yield from NewKey(P, key, lst, D, val("terms"), b(1) * 32, fresh)
    yield "check: the certificate passes", CheckCertificate(raw, digest, key[0].cert) == (key[0].pk, key[0].terms)
    yield aborts("a changed certificate", "a vouch is false", CheckCertificate, raw, digest, flip(key[0].cert, 9))
    ledgers = lambda: each("ledger", [u64(*key[i].ledger) for i in D])
    for S in (D[:3], D): yield from Session(P, key, S, val("context"), val("message"), b(2) * 32, fresh); yield from ledgers()
    yield "enter request", (enter := key[0].enter[1] + b(4) * 32)
    yield aborts("a false share at Enter", "the share is false", Enter, P[1], flip(enter, -64 - 3680), b"")
    inv, key[1] = Enter(P[1], enter, fresh())
    tags = [Give(P[j], key[j], give := b(1) + inv + u64(2 ** 40)) for j in D[1:]]  # the amount shows only in the request
    yield aborts("an empty Take", "bad length", Take, P[1], key[1], inv)
    Take(P[1], key[1], request := inv + b"".join(b(j) + give[65:] + t for j, t in zip(D[1:], tags)))
    yield from [("invitation", inv), ("give request", give)] + each("gift tag", tags) + [("take request", request)] + ledgers()
    yield aborts("a second Take", "the key holds no such invitation", Take, P[1], key[1], request)
    inv, new = Enter(P[1], enter, bytes(64))
    yield aborts("an old Take", "the key holds no such invitation", Take, P[1], new, request)
    request = flip(inv + b"".join(b(j) + u64(a) + Give(P[j], key[j], b(1) + inv + u64(a)) for j, a in zip(D, (7, 5, 3, 9))), 64 + 81)
    Take(P[1], new, request)
    yield from [("take request", request), ("spare budget", u64(new.ledger.min())), ("reserves", u64(*map(reserve, range(1, 6))))]
    six = lambda u: (*u, 0, 0)[:6]
    yield "rows", b"".join(struct.pack("<16I", r.Dmax, *six(r.uy1), *six(r.uy2), r.bw, r.B, r.R) for r in ROWS)
    yield from NewKey(P, gated, lst, D, val("terms"), b(1) * 32, fresh)
    yield from Session(P, gated, D[:3], b"", b"third", b(3) * 32, fresh, (5, 6, 7))
    yield "check: no line is left over", val(None) is None
    # Cases that the file lacks: a restarted signer, sets that are not 1, 2, ..., refusals, and gifts that differ
    for keys, S, n in ((key, D, None), (key, D[1:], None), (gated, b(1, 3, 4), (6, 8, 0))):
        yield from (s for s in Session(P, keys, S, b"", b"", bytes(32), lambda: bytes(64), n) if s[0].startswith("check"))
    yield aborts("Commit on a key of the other form", "the key has the other form", Commit, P[1], gated[1], b"")
    (inv, new), (made, nonce) = Enter(P[1], enter, bytes(64)), Commit(P[1], key[1], bytes(64))
    ask, request = enc(D) + b"".join(gated[0].life.values()) + u64(6, 9, 9, 9), (enc(D[:3]) + made[:64] * 3 + bytes(2144), b"", b"")
    yield aborts("a used number", "the number is out of range", Commit, P[1], gated[1], b"", ask)
    yield aborts("a nonce of an earlier life", "another key or life made the nonce", Reveal, P[1], new, nonce[:], *request)
    yield aborts("a ledger under the reserve", "the ledger is under the reserve", Reveal, P[1], key[1], nonce, *request)
    for false, want in ((0, 7 + 3), (1, 7)):  # the own gift is 7, and a false tag drops the gift of 9
        request = inv + b"".join(b(j) + u64(a) + Give(P[j], key[j], b(1) + inv + u64(a)) for j, a in zip(D, (7, 5, 3, 9)))
        Take(P[1], new, flip(request, -1) if false else request)
        yield f"check: gifts of 7, 5, 3 and 9 with {false} false tags yield {want}", set(new.ledger) == {want}
        inv, new = Enter(P[1], enter, bytes(64))
def run(path):  # yields (name, passed) in the order of the file
    lines = iter([f"line {k}, {l.strip()}".split(" =") for k, l in enumerate(open(path), 1) if l[0] != "#"])
    def row(word): name, value = next(lines); assert word in name, name; return name, bytes.fromhex(value)
    try:
        for word, value in steps(lambda word: row(word)[1] if word else next(lines, None)):
            name, want = (word, True) if word.startswith("check") else row(word)
            yield name, want == (H(value, 32) if name.endswith("digest") and word != "binding" else value)
    except Abort as why: yield f"{next(lines, ['the end'])[0]} (an honest step aborts: {why})", False

PLANTS = [("a KEM ciphertext keeps 4 bits of v", "DV", 4), ("the free places start at i + 1", "SHIFT", 1),
    ("pair keys are the secrets as they are", "pair_key", lambda ss, lid, i, j: ss),
    ("a pair key drops the list", "pair_key", lambda ss, lid, i, j: G("pair-key", ss + b(i, j)).read(32)),
    ("a pair key names the receiver first", "pair_key", lambda ss, lid, i, j: G("pair-key", ss + lid + b(j, i)).read(32)),
    ("a claim drops the place", "claim", lambda lid, i: lid), ("a claim drops the list", "claim", lambda lid, i: b(i)),
    ("the check value skips the first byte", "sealed", lambda x: x + G("store", x[1:]).read(32)),
    ("agree drops sum", "agree", lambda k, kid, i, j, total: G("agree", k + kid + b(i, j)).read(32)),
    ("keep drops the share", "keep_tag", lambda p, stmt, F, share: G("keep", p.K[p.i] + b(p.i) + stmt + F).read(32)),
    ("a weight of the row is 263 in place of 262", "ROWS", [Obj(**vars(ROWS[1]) | dict(uy2=(1, 7, 49, 346, 263)))]),
    ("bind drops the commitment hash", "bind", lambda bw, rq, ctilde: G("bind", b(bw) + rq).read(64)),
    ("the signs of masks are swapped", "mask_sign", lambda i, j: 1 if j < i else -1),
    ("the peak is 300", "PEAK", 300), ("the peak is 641", "PEAK", 641), ("the reserve is zero", "reserve", lambda nu_S: 0),
    ("a ledger starts at B", "start", lambda B, nu_D: B << 32), ("the charge is 1 / nu", "charge", lambda e, nu_S: -(-e // nu_S)),
    ("gift drops the amount", "gift", lambda k, kid, j, i, inv, amt: G("gift", k + kid + b(j, i) + inv).read(32)),
    ("Take drops T - 2 gifts", "DROP", 2), ("the signs of covers are swapped", "cover_sign", lambda i, j: 1 if j < i else -1),
    ("the label drops the numbers", "label", lambda kid, request: G("label", kid + request[:1 + 65 * request[0]]).read(64)),
    ("gated nonces are rotated", "spin", lambda *args, spin=spin: spin(*args[:5], b""))]
def plant(k):  # runs in a process of its own; names the first line of the file that fails, or else the first check
    globals()[PLANTS[k][1]] = PLANTS[k][2]
    return min((name for name, passed in run(sys.argv[1]) if not passed), key=lambda n: n.startswith("check"), default=None)
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    good, planted = [], "--plant" in sys.argv
    for name, passed in run(sys.argv[1]):  # before plants this run is the control
        good.append(passed)
        if not (planted and passed): print("pass" if passed else "FAIL", name, flush=True)
    for k, name in enumerate(multiprocessing.Pool(maxtasksperchild=1).imap(plant, range(len(PLANTS))) if planted and all(good) else []):
        good.append(name), print(f"{PLANTS[k][0]}:", f"fails at '{name}'" if name else "NO LINE FAILS", flush=True)
    sys.exit("some result is not as expected" if not all(good) else print("all as expected"))
