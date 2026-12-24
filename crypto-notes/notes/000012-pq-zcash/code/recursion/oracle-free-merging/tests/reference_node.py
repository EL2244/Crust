# reference_node.py: the second half of reference.py
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)
class Vars:      # the challenge of round 2
    def __init__(v, q, T): x = K(G(q, 64 + 16 * (668 + 16 * T.G))[64:]); v.a, v.b, v.c, v.row, v.lane, v.place, v.other, v.pa, v.pb = np.split(x, np.cumsum([64, 64, 128, 2, 26, 64, 256, 64])); v.pb = v.pb.reshape(T.G, 16, 8)
    def at(v, c): return mul(v.a[c % 64], v.b[c // 64])
    def ties(v, w): return mul(mul(v.lane[:, None], v.place[None]).reshape(-1, 8)[:1621], v.row[w])
spare = lambda j: 1604 + (j + 12) % 16
def fixed(n, family):      # (U + xi_3 U')(xi)
    T, v = n.T, n.v; U = np.zeros((1621, 8), np.uint16); wa = dot(v.a, n.LA)
    for j in range(T.G):
        for i in range(4): U[1600:1604] ^= mul(mul(mul(mul(wa, v.b[j]), v.c[i]), n.LB[4 * j + i]), BETA[:4])          # E0
        w = mul(mul(v.pb[j], n.xi3), n.LB[4 * j]); U[:1600] ^= mul(w[:13, None], BETA[None]).reshape(-1, 8)[:1600]; U[1620] ^= mul(w[12], BETA[64])
    for w in range(min(T.W, [0, 2, 1, 2][family])): U ^= mul(v.ties(w), mul(n.LA[0], n.LB[T.rows + w]))                # E8, P4, P5
    cell = np.concatenate([mul(n.LA, n.LB[4 * T.G]), mul(n.LA, n.LB[4 * T.G + 1])]); conj = [BETA]
    for j in range(15): conj.append(mul(conj[-1], conj[-1]))
    read = [dot(cell, c) for c in conj]      # reads Y^(2^j) off the bit rows of wide row 0
    if family > 1:
        for j in range(16): U[spare(j)] ^= mul(v.other[56], read[j])                                                   # E10
    if family == 1:
        t = v.ties(0); gate = 0; group = 128
        for i, l in enumerate(LEAF):
            for a, b in l['gates']:
                for side, comp in enumerate((a, b)):
                    e = num(l['dual'][comp % 16])
                    for j in range(16): U[group + 16 * (l['step'] * side + comp // 16) + j] ^= mul(mul(t[64 * side + gate], frob(e, j)), read[j])      # P5
                gate += 1
            group += 32 * l['step']
            for j in range(16): U[group + j] ^= mul(v.other[96 + i], read[j])                                          # P6
            group += 16
    return U
def multipliers(n):      # psi_i(z_p) + beta_64 psi-hat_i(z_p), by place in the column
    T = n.T; ch = (T.r + 64) // 64; s = np.frombuffer(G(n.q1, 64 + (T.nb + 68) * ch * 128 * T.seed)[64:], np.uint8).reshape(T.nb + 68, ch, 2 * T.seed, 64)
    s = np.ascontiguousarray(s.transpose(0, 1, 3, 2)).view('<u2').reshape(T.nb + 68, 64 * ch, T.seed)[:, :T.r + 1]; psi = mul(s[:T.nb, None], s[None, T.nb:])
    to_bin = inverse2(bits(basis(n.theta, 128))); gam = []
    for c in range(T.f):
        for x in range(T.rows):
            g = mul(n.LA, n.LB[x])
            if x >= 4 * T.G: y = x - 4 * T.G; g = g ^ mul(BETA[64 * (y % 2):64 * (y % 2) + 64], n.LB[T.rows + y // 2])
            gam.append(mul(g, n.mix[c]))
    coef = (bits(np.array(gam)).astype(np.float32) @ to_bin % 2).reshape(T.lanes, T.mu, 64, 128); main = T.lanes - T.nb + 1
    place = np.array([[68 * (u // 16) + 4 * (u % 16) + g if u < main else 68 * (u - main) + 64 + g for g in range(4)] for u in range(T.lanes)]); out = []
    for p in n.pos:
        X = basis_b(p, max(T.r + 1, 256)); o = np.zeros((68 * T.nb, 8), np.uint16); o[:, :T.seed] = total(mB(psi, X[:T.r + 1, None]), 2).reshape(-1, T.seed); hat = 0
        for ph in range(T.mu):
            Y = X[:128] if T.mu == 1 else X[0:256:2] ^ (X[1:256:2] if ph == 0 else 0)      # the dual of 1 is 1 + X, that of X is 1
            val = np.packbits((coef[:, ph] @ bits(Y[:, None]) % 2).astype(np.uint8), axis=-1, bitorder='little').view('<u2').reshape(T.lanes, 4, 16); hat = hat ^ total(mB(val, DUAL), 2)
        o[place, 4] = hat; out.append(o[:T.col // 2])
    return out
sums = lambda points, n: np.pad(total(np.array([basis_b(x, n) for x in range(points)]))[:, None], ((0, 0), (0, 7)))
def native(n, child):      # the native value of a slot over a node or over nothing
    T, v = n.T, n.v; N = 64 * T.G; W = np.zeros((N, 2, 72, 8), np.uint16); sel = np.zeros((N, 4, 8), np.uint16); wide = np.zeros((2, 196, 8), np.uint16); one = ZERO.copy()
    C = child.T if child else None; prev = (C.prev if C else []) + [-1] * N; pads = dict(enumerate(C.pad)) if C else {}; phi = lambda j: N - 17 + j
    for j in range(1, 17): pads[phi(j)] = pad(3 if j < 15 else 4 if j == 15 else 5)
    def block(c, s, w):
        W[c, 0, s:s + len(w)] ^= w
        if prev[c] >= 0: W[prev[c], 1, s:s + len(w)] ^= w
    packs = lambda r, k, cnt: mul(mul(v.c[k:k + cnt], r)[:, None], B16[None]).reshape(-1, 8)
    def fix(c, out, lo, hi, val):
        w = packs(v.at(c), 60 if out else 52, 8)[lo:hi]
        if out: W[c, 1, lo:hi] ^= w
        else: block(c, lo, w)
        if val: one[:] ^= total(sym(np.frombuffer(val, '<u2'), w))
    def string(i, first, width, w):
        c, per, _ = C.at[i]; w = mul(w[:, None], B16[None, :width]).reshape(-1, 8); s = first
        while len(w): k = per - s % per; block(c + s // per, s % per, w[:k]); s += k; w = w[k:]
    rho = mul(v.b[:T.G, None], v.a[None]).reshape(-1, 8)
    for c in range(N):
        block(c, 68, mul(v.c[43:47], rho[c]))                                                                           # E2
        if pads.get(c) is not None: w = mul(mul(rho[c], v.c[47]), B16[:4]); block(c, 64, w); one ^= mul(w[0], num(pads[c]))      # E3
    def select(j, r, k): block(phi(j), 0, packs(r, k, 4)); sel[phi(j)] ^= mul(v.c[k:k + 4], r)
    for j in range(1, 16):                                                                                              # the predicate
        r = rho[phi(j)]; w = packs(r, 48, 4); W[phi(j), 1, :31] ^= w[:31]; one ^= w[31]
        if j < 14: select(j + 1, r, 48)
        else: block(phi(j + 1), 32, w)
    r = rho[phi(16)]; select(1, r, 64); block(phi(16), 0, packs(r, 64, 4)); fix(phi(16), 0, 31, 32, b'\1\0'); select(16, r, 72)
    if C:
        x, o = child, v.other; block(phi(16), 0, packs(r, 68, 4)); string(0, 32 * C.sub, 8, mul(v.c[68:72], r)); M = multipliers(x); om = 0
        for q, p in enumerate(x.pos):
            for k in range(C.depth + 1):                                                                                # E4
                a = C.pc(q, k - 1) if k else C.cc(q, C.nb - 1); w = packs(rho[a], 48, 4); W[a, 1, :32] ^= w; block(C.pc(q, k) if k < C.depth else C.at[0][0] + (p >> k) // 2, 32 * (p >> k & 1), w)
            fix(C.cc(q, C.nb - 1), 0, C.col // 2 - 68 * (C.nb - 1), 64, None); w = mul(M[q], o[q])
            for b in range(C.nb): block(C.cc(q, b), 0, w[68 * b:68 * b + 68])                                           # E6
            om = om ^ sym(basis_b(p, max(C.ng, C.nz)), o[q])
        for i, (c, per, k) in enumerate(C.at):
            fix(c + k - 1, 1, 0, 31, x.d[i]); left = C.len[i] // 2 - per * (k - 1)                                      # E5, tails
            if left < 64: fix(c + k - 1, 0, left, 64, None)
        string(1, 0, C.seed, om[:C.ng]); z = mul(om[:C.nz], BETA[64]); t0 = v.ties(0); cnt = len(z[C.mu - 1::C.mu])
        for j in range(16): z[C.mu - 1::C.mu] ^= mul(basis(frob(x.theta, (128 - j) % 128), cnt), t0[spare(j)])           # E8, the Y_j
        string(C.R - 1, 0, 1, z); X1, X2, X4, XT = basis(x.xi1, 316), basis(x.xi2, C.n2), powers(x.xi4, 2 * C.m - 1), basis(x.theta, 1621); J = 2 * C.m - 1
        def vector(c, i, first, on_gates, lin_):                                                                        # E8, E9, E10
            t = v.ties(c); t[1604:1620] = 0; string(i, first, 8, t ^ lin_ ^ mul(XT, mul(o[56], ONE if C.eight else x.mix[c]))); wide[c, :195] ^= mul(X4[:195], on_gates)
        for c in range(C.f):                                                                                            # E7
            e = o[32 + 6 * c:38 + 6 * c]; string(2, 8 * 380 * c, 8, np.concatenate([mul(sums(64, 316), e[0]) ^ mul(X1, e[2]), mul(x.A, e[1]) ^ mul(X1[:64], mul(e[2], x.xi3))]))
            string(0, 32 * C.sub, 8, mul(x.port, e[0])); one ^= mul(e[1], x.omega[c]); string(3, 8 * C.n2 * c, 8, mul(sums(C.side, C.n2), e[2]) ^ mul(X2, e[3]))
            w = mul(X4, e[4]); w[C.m - 1] ^= e[3]; at = J * c if C.eight else (J + 1621) * c; string(4, 8 * at, 8, w)
            if C.eight: string(5, 0, 8, mul(basis(point(c), 13), mul(e[4], x.value[c])))
            else: vector(c, 4, 8 * (at + J), mul(e[4], x.value[c]), mul(x.U[FAMILY[x.types[c]]], e[3]))
        if C.eight: string(5, 0, 8, mul(basis(x.xi5, 13), o[57])); vector(0, 6, 0, o[57], total(np.array([mul(x.U[i], mul(X4[196 + i], o[57])) for i in range(4)])))
    tp = powers(n.xi4, T.m)[::-1]; one ^= mul(mul(total(v.a), total(v.b[:T.G])), dot(v.c[:4], BETA[:4])); s = mul(mul(one, tp[0]), mul(n.LA[0], n.LB[0]))
    for j in range(T.G):
        for side in range(2): s ^= mul(dot(total(mul(W[64 * j:64 * j + 64, side], tp[None, 1 + 72 * side:73 + 72 * side]), 1), n.LA), n.LB[4 * j + 3 * side])
        s ^= mul(dot(total(mul(sel[64 * j:64 * j + 64], tp[None, 191:195]), 1), n.LA), n.LB[4 * j])
        for i in range(3):                                                                                              # E1
            c = v.c[4 + 13 * i:17 + 13 * i]; w = np.concatenate([mul(c[:9, None], B16[None]).reshape(-1, 8)[:68], c[9:]])
            s ^= mul(mul(dot(v.a, n.LA), v.b[j]), mul(dot(w, tp[73:145]), n.LB[4 * j + i]) ^ mul(dot(w, tp[1:73]), n.LB[4 * j + i + 1]))
    for w in range(T.W): s ^= mul(dot(wide[w], tp[:196]), mul(n.LA[0], n.LB[T.rows + w]))
    return s ^ (tp[196 + FAMILY[C.num if C else 0]] if T.eight else ZERO), tp[195]
class Rec: pass
def pop(x, k): need(len(x) >= k, 'length'); return bytes(x.pop() for _ in range(k))
def derive(log, values):      # reads one occurrence off the list log
    take = lambda k: pop(log, k); n = Rec(); n.type = take(1)[0]; need(n.type == 1 or n.type in TYPE, 'type')
    if n.type == 1:
        tx = take(524); n.height = n.slots = 0; name = b'p'
        for i, l in enumerate(LEAF):
            x = h(blocks(tx[:79], T_TXID))[:62] if i else tx; fill = lambda b: b + bytes(-len(b) % 64); q = fill(l['id'] + le(len(x), 4)) + fill(x)
            for r in range(4): dg = take(62); lk = hashlib.sha256(q + dg + bytes([r + 1, 0])).digest(); need(int.from_bytes(lk[:4], 'little') % 2 ** l['grind'][r] == 0, 'grinding of a leaf'); q += fill(dg) + fill(lk)
            name += l['id'] + lk
        n.name = blake3(name, key=blake3(b'oracle-free merging: G').digest()).digest(); return n
    T = n.T = TYPE[n.type]; n.height, marks = take(2); need(not marks & ~((2 ** T.f - 1) * 17) and not marks & marks >> 4, 'marks'); n.d = [take(62) for _ in T.len]; om = take(16 * T.f); n.omega = K(om); nonce = [take((b + 13) // 8) for b in T.b]
    kids, n.types, sizes, names, n.value = [], [], [], [], []
    for c in range(T.f):
        if marks >> c & 1: t, sz = take(1)[0], int.from_bytes(take(2), 'little'); names.append(take(32)); n.value.append(K(take(16))[0]); kids.append('dead'); need(t and (t > 1 or sz == 0), 'dead slot')
        else:
            k = None if marks >> 4 + c & 1 else derive(log, values); t, sz = (k.type, k.slots) if k else (0, 0); kids.append(k); n.value.append(K(pop(values, 16))[0] if t == 1 else None)
            need(not k or k.height < n.height, 'height'); names.append(G(T.id + bytes([18, n.height, t, c]) + le(sz, 2) + (k.name if k else bytes(32)) + n.d[0]))
        need(t in ADMITS[T.num], 'type'); n.types.append(t); sizes.append(sz)
    n.slots = T.f + sum(sizes); need(n.slots <= 8190 and n.height <= 64 and any(k and k != 'dead' for k in kids), 'caps'); mask = {}
    for i in range(T.R):
        inner = G(lk + bytes([3 + i]) + n.d[i] + (om if i == 2 else b'')) if i else G(T.id + bytes([3, n.height]) + b''.join(bytes([t]) + le(s, 2) + m for t, s, m in zip(n.types, sizes, names)) + n.d[0])
        q = inner + nonce[i].ljust(4, b'\0') + bytes([T.b[i]]); a = G(q, 192); lk = a[:32]; need(int.from_bytes(a[32:36], 'little') % 2 ** T.b[i] == 0, 'grinding of a node'); k = K(a[64:])
        if i == 0: n.q1 = q
        if i == 1: n.v = Vars(q, T); n.port = mul(n.v.c[72:76], n.v.at(64 * T.G - 1)); n.A = total(np.array([sym(basis_b(x, 64), n.v.pa[x]) for x in range(64)]))
        if i == 2: n.xi1, n.xi3 = k[0], k[1]; n.LA = lagrange(k[0], 64)
        if i == 3: n.xi2 = k[0]; n.LB = lagrange(k[0], T.side); mask = {c: K(G(lk + bytes([19, c]) + (x.name if x else bytes(32)))[:16])[0] for c, x in enumerate(kids) if x != 'dead'}
        if i == 4: n.xi4 = k[0]
        if i == 4 + T.eight: n.xi5 = k[1]; n.mix = lagrange(k[1], 4) if T.eight else powers(k[1], 2)
        if i == T.R - 2: n.theta = k[2]; need(k[2][4:].any(), 'theta')
        if i == T.R - 1: e = [j * T.ell // T.t for j in range(T.t + 1)]; n.pos = [e[j] + (int.from_bytes(a[64 + 4 * j:68 + 4 * j], 'little') * (e[j + 1] - e[j]) >> 32) for j in range(T.t)]
    n.U = {f: fixed(n, f) for f in (range(4) if T.eight else {FAMILY[t] for t in n.types})}
    for c, x in enumerate(kids):
        if n.value[c] is None: s, t0 = native(n, x); n.value[c] = s ^ mul(mask[c], t0)
    n.name = G(lk + bytes([16]) + np.array(n.value).tobytes()); return n
def check(n, body, anchor):
    T = n.T; cut = np.cumsum(T.len + [T.t * T.col]); m = [body[a:b] for a, b in zip([0, *cut], [*cut, len(body)])]; cols, paths = m[-2:]; need(len(paths) == 64 * T.t * T.depth, 'length'); tau = b''
    for i in range(T.R): tau += blocks(m[i], 10 + i, i in (0, T.R - 1)); need(h(tau)[:62] == n.d[i], 'digest'); tau += b'\x1f\x80'
    g, z, M = K(m[1], T.seed), K(m[T.R - 1], 1), multipliers(n); need(m[0][-64:] == anchor, 'anchor')
    for q, p in enumerate(n.pos):
        col = cols[q * T.col:(q + 1) * T.col]; o = h(blocks(col, 1))
        for k in range(T.depth): s = paths[64 * (q * T.depth + k):][:64]; o = h(blocks(s + o if p >> k & 1 else o + s, 2))
        need(o == m[0][64 * (p >> T.depth):][:64], 'path'); X = basis_b(p, max(T.ng, T.nz))
        need((total(sym(X[:T.ng], g)) ^ mul(total(sym(X[:T.nz], z)), BETA[64]) == total(sym(np.frombuffer(col, '<u2'), M[q]))).all(), '(6)')
    m3, m4, m5 = K(m[2]), K(m[3]), K(m[4]); X1, X4, XT = basis(n.xi1, 316), powers(n.xi4, 2 * T.m - 1), basis(n.theta, 1621); J = 2 * T.m - 1; same = lambda a, b, why: need((a == b).all(), why); right = ZERO
    if T.eight: jp, v = K(m[5]), K(m[6]); same(dot(gates(v), X4[:196]) ^ total(np.array([mul(X4[196 + i], dot(n.U[i], v)) for i in range(4)])), dot(jp, basis(n.xi5, 13)), '(4)'); right = dot(v, XT)
    for c in range(T.f):
        p1, pp, p2 = m3[380 * c:380 * c + 316], m3[380 * c + 316:380 * c + 380], m4[T.n2 * c:T.n2 * (c + 1)]; at = J * c if T.eight else (J + 1621) * c; j = m5[at:at + J]
        same(dot(p1, sums(64, 316)), dot(n.port, K(anchor)), '(1)'); same(dot(pp, n.A), n.omega[c], '(1)'); same(dot(p2, sums(T.side, T.n2)), dot(p1, X1) ^ mul(n.xi3, dot(pp, X1[:64])), '(2)')
        if T.eight: lin_, s = ZERO, dot(jp, basis(point(c), 13))
        else: v = m5[at + J:at + J + 1621]; lin_, s = dot(n.U[FAMILY[n.types[c]]], v), dot(gates(v), X4[:196]); right = right ^ mul(n.mix[c], dot(v, XT))
        same(j[T.m - 1] ^ lin_, dot(p2, basis(n.xi2, T.n2)), '(3)'); same(dot(j, X4), mul(n.value[c], s), '(4)')
    zz = z[T.mu - 1::T.mu, 0]; same(total(sym(TR[zz], basis(n.theta, len(zz)))), right, '(5)')
def run(k, edit=None):
    log, body, values = (bytearray(open(f'{d}/{k}.{e}', 'rb').read()) for e in ('log', 'body', 'values'))
    if edit:      # flips bits of a byte; with no bits, cuts the file there; with no place, adds a byte
        f, at, bits = (*edit, 1)[:3]; x = (log, body, values)[f]
        if at is None: x.append(0)
        elif bits: x[at] ^= bits
        else: del x[at:]
    try: rest = list(log[68:][::-1]); left = list(values[::-1]); n = derive(rest, left); need(not rest and not left, 'length'); check(n, bytes(body), bytes(log[:64])); return f'accepted: top of type {n.type}, height {n.height}, size {n.slots}'
    except Refused as e: return f'refused at {e}'
for T in TYPE.values(): print('type', T.num, 'Check takes', T.calls, 'calls')
wrong = 0
for k in range(5): r = run(k); wrong += r[0] != 'a'; print('object', k, r, flush=True)
for what, k, e in [('height', 0, (0, 69)), ('an evaluation', 0, (0, 68 + 3 + 372)), ('the fee', 0, (0, 68 + 421 + 1 + 455)), ('a native value', 0, (2, 0)), ('a native value one level down', 1, (2, 16)), ('a column', 0, (1, -30000)), ('the anchor', 0, (0, 5)),
                   ('a short log', 0, (0, -1, 0)), ('a long log', 0, (0, None)), ('too few values', 0, (2, -1, 0)), ('too many values', 0, (2, None)), ('an unknown type', 0, (0, 68, 8)), ('a mark of a slot that the type lacks', 0, (0, 70, 4))]: r = run(k, e); wrong += r[0] != 'r'; print('control,', what + ':', r, flush=True)
sys.exit(wrong)
