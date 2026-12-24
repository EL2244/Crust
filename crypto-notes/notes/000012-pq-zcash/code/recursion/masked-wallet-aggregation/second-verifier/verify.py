#!/usr/bin/env python3
"""verify.py [-t] IMAGE LIST SEAL : a verifier for the masked seal, after the two pages and circuit/FILES.md.
With -t it also prints the widest fields of the tags that it used."""
import sys, struct, hashlib
from functools import lru_cache
from gf128 import mul   # mul(a, b): product in GF(2)[x]/(x^128+x^7+x^2+x+1) of two integers
class Refuse(Exception): pass
def need(c, why):
    if not c: raise Refuse(why)
# ===== helpers, hashing, image, list, transcript =====

def u32s(b, off, n): return list(struct.unpack_from('<%dI' % n, b, off))
def u64(b, off): return struct.unpack_from('<Q', b, off)[0]
def ceil_div(a, b): return -(-a // b)
def clog2(x): return max(0, (x - 1).bit_length())
def le(b): return int.from_bytes(b, 'little')

# ---------- field helpers ----------
def sq(a): return mul(a, a)

def fpow(a, e):
    r = 1
    while e:
        if e & 1: r = mul(r, a)
        a = sq(a); e >>= 1
    return r

def inv(a):
    need(a != 0, "inverse of 0")
    return fpow(a, (1 << 128) - 2)

def _solve_artin(c):
    """Solve y^2 + y = c (an F2-linear system); return the root whose bit 0 is zero."""
    piv = {}                                     # pivot bit -> (image, combination)
    for j in range(128):
        v, comb = sq(1 << j) ^ (1 << j), 1 << j
        while v:
            hb = v.bit_length() - 1
            if hb not in piv: piv[hb] = (v, comb); break
            v ^= piv[hb][0]; comb ^= piv[hb][1]
    y = 0
    while c:
        hb = c.bit_length() - 1
        need(hb in piv, "no Cantor root")
        c ^= piv[hb][0]; y ^= piv[hb][1]
    return y ^ (y & 1)                           # kernel is {0,1}: pick bit 0 = 0

BETA = [1]
for _i in range(1, 32): BETA.append(_solve_artin(BETA[-1]))

def omega(x):
    r, i = 0, 0
    while x:
        if x & 1: r ^= BETA[i]
        x >>= 1; i += 1
    return r

E_BASIS = [mul(mul(BETA[c % 8], BETA[8] if (c >> 3) & 1 else 1), BETA[16] if (c >> 4) & 1 else 1)
           for c in range(32)]

def from_B_coords(v):
    """32-bit symbol -> element of B.  bit c of the stored symbol is the coefficient of e_c."""
    r = 0
    for c in range(32):
        if (v >> c) & 1: r ^= E_BASIS[c]
    return r

def eq_table(r):
    """eq(r, i) for all i; the first challenge is the low bit of i."""
    t = [1]
    for rj in r:
        t = [mul(v, 1 ^ rj) for v in t] + [mul(v, rj) for v in t]
    return t

# ---------- G and tags ----------
PERSON = b"pq-proof-tower-G"
K_SESSION, K_ABSORB, K_DRAW, K_PIECE, K_NODE, K_LIST, K_FILES, K_CDIG, K_ROOT = 0, 1, 2, 4, 5, 6, 7, 8, 9

WIDEST = [0] * 5   # most trees, height, j, grinding bits and transcript steps met
def tag(kind, tree=0, height=0, j=0, grind=0, index=0):
    # kind in the low half of byte 0, tree in the high half; a field out of range is an error
    assert kind < 10 and kind != 3 and tree < 16
    for i, x in enumerate((tree + 1, height, j, grind, index + 1 if kind in (1, 2, 9) else 0)):
        WIDEST[i] = max(WIDEST[i], x)
    return struct.pack('<BBBBI', kind | tree << 4, height, j, grind, index)

def G(tg, cv, data):
    need(len(tg) == 8 and len(cv) == 32 and len(data) <= 88, "G input")
    h = hashlib.blake2b(tg + cv + data.ljust(88, b'\0'), digest_size=64, person=PERSON)
    return h.digest()

def digest(tg, cv, data): return G(tg, cv, data)[:32]
Z32 = bytes(32)

# ---------- Merkle trees (kinds 5, 6, 7 share the node rule) ----------
def tree_depth(width): return max(1, clog2(width))

def merkle_root(kind, leaves, tree=0):
    """Full tree; nodes past the width are the zero digest."""
    level, h = list(leaves), 0
    depth = tree_depth(len(leaves))
    while h < depth:
        h += 1
        nxt = []
        for i in range(ceil_div(len(level), 2)):
            a = level[2 * i]
            b = level[2 * i + 1] if 2 * i + 1 < len(level) else Z32
            nxt.append(digest(tag(kind, tree, h, 0, 0, i), Z32, a + b))
        level = nxt
    return level[0]

def leaf_tree_root(kind, blob):
    """Trees of kinds 6 and 7: 96-byte leaves, cv = first 32 bytes, data = the rest.
    tree number 0, leaf tag has height 0 and index = leaf number."""
    blob = blob + bytes((-len(blob)) % 96)
    leaves = [digest(tag(kind, 0, 0, 0, 0, i), blob[96 * i:96 * i + 32], blob[96 * i + 32:96 * i + 96])
              for i in range(max(1, len(blob) // 96))] if blob else [digest(tag(kind), Z32, b'')]
    return merkle_root(kind, leaves)

def circuit_digest(image):
    root = leaf_tree_root(K_FILES, image)
    return digest(tag(K_CDIG), root, struct.pack('<Q', len(image)))

# ---------- programs ----------
NONE = 2 ** 32 - 1
WIRE_FMT = '<BxBx13I'   # type, hint kind, map, k, source, 4 lanes, X(start,count), L(..), P(..)

class Program:
    def __init__(self, b):
        (self.calls, self.hints, self.npub, self.rec_bytes, self.info, self.emap) = u32s(b, 0, 6)
        off = 24
        sizes = [24, 56, 4, 4, 8, 8, 16, 16, 48]
        arrs = []
        for sz in sizes:
            cnt = u64(b, off); off += 8
            arrs.append(b[off:off + cnt * sz]); off += cnt * sz
        ops, wires, X, Z, L, P, C, M, LC = arrs
        self.ops = list(struct.iter_unpack('<4IQ', ops))
        self.wires = []
        for w in struct.iter_unpack(WIRE_FMT, wires):
            self.wires.append(dict(type=w[0], hkind=w[1], map=w[2], k=w[3], src=w[4], lanes=w[5:9],
                                   X=(w[9], w[10]), L=(w[11], w[12]), P=(w[13], w[14])))
        self.X = [v[0] for v in struct.iter_unpack('<I', X)]
        self.zero = [v[0] for v in struct.iter_unpack('<I', Z)]
        self.L = list(struct.iter_unpack('<2I', L))
        self.P = list(struct.iter_unpack('<2I', P))
        self.consts = [le(C[16 * i:16 * i + 16]) for i in range(len(C) // 16)]
        self.maps = [[le(M[16 * j:16 * j + 16]) for j in range(m * 128, m * 128 + 128)]
                     for m in range(len(M) // (16 * 128))]
        self.lcs = []
        for i in range(len(LC) // 48):
            ls = u32s(LC, 48 * i, 6); w = le(LC[48 * i + 32:48 * i + 48])
            self.lcs.append((ls, w))
        self.n_table_consts = self.info // 256
        need(off == len(b) and len(M) % (16 * 128) == 0, "program length")

    def terms(self, w):          # X wires, L (wire, coefficient), P pairs of a sum
        d = self.wires[w]
        s, c = d['X']; xs = self.X[s:s + c]
        s, c = d['L']; ls = self.L[s:s + c]
        s, c = d['P']; ps = self.P[s:s + c]
        return xs, ls, ps

    # lane numbering
    def owns(self, o):
        """In lane of a call or of a hint."""
        if o % 2: return False
        m, l = o // 50, (o % 50) // 2
        if m < self.calls: return True
        return l < 24 and (m - self.calls) * 12 + l // 2 < self.hints

    def all_in_lanes(self):
        out = [50 * m + 2 * l for m in range(self.calls) for l in range(25)]
        for h in range(self.hints):
            m = self.calls + h // 12
            out += [50 * m + 2 * (2 * (h % 12)), 50 * m + 2 * (2 * (h % 12) + 1)]
        return sorted(out)

# ---------- positions and kappa (Section S1) ----------
def positions_and_kappa(prog):
    M64 = (1 << 64) - 1
    defs = {}               # later lane -> (const, earlier lane or None)
    first_use = {}          # Out lane -> remembered half
    for ls, w in prog.lcs:
        for half, c in (((ls[0], ls[1], ls[4]), w & M64), ((ls[2], ls[3], ls[5]), w >> 64)):
            lanes = set()
            for o in half:
                if o != NONE: lanes ^= {o}
            ins = sorted(o for o in lanes if o % 2 == 0)
            outs = [o for o in lanes if o % 2 == 1]
            if len(ins) == 1 and len(outs) == 1:
                if outs[0] not in first_use:
                    first_use[outs[0]] = (frozenset(lanes), c)
                else:
                    rl, rc = first_use[outs[0]]
                    lanes ^= set(rl); c ^= rc
                    ins = sorted(o for o in lanes if o % 2 == 0)
                    outs = [o for o in lanes if o % 2 == 1]
            if not outs and 1 <= len(ins) <= 2:
                later = ins[-1]
                if prog.owns(later) and later not in defs:
                    defs[later] = (c, ins[0] if len(ins) == 2 else None)
    kappa, pos, npos = {}, {}, 0
    for o in prog.all_in_lanes():        # increasing lane number; earlier lanes resolved first
        if o in defs:
            c, e = defs[o]
            if e is None: kappa[o], pos[o] = c, None
            else:
                # an earlier lane outside calls/hints is taken as constant 0 without position
                kappa[o], pos[o] = c ^ kappa.get(e, 0), pos.get(e)
        else:
            kappa[o], pos[o] = 0, npos; npos += 1
    return pos, kappa, npos

# ---------- schedule ----------
class Schedule:
    def __init__(self, b):
        self.nstages, self.lg_sites_less6, self.lg_room = u32s(b, 0, 3)
        off = 12
        def arr():
            nonlocal off
            cnt = struct.unpack_from('<I', b, off)[0]; off += 4
            a = u32s(b, off, cnt); off += 4 * cnt
            return a
        self.weighted = arr()
        self.stages = []
        for l in range(6):
            sums, us, starts, ws, owners = arr(), arr(), arr(), arr(), arr()
            starts = starts or (0,)
            need(len(starts) == len(us) + 1 and starts[0] == 0 and starts[-1] == len(ws) == len(owners),
                 "schedule arrays")
            opens = [(owners[j], us[f], ws[j]) for f in range(len(us)) for j in range(starts[f], starts[f + 1])]
            self.stages.append(dict(sums=sums, us=us, starts=starts, ws=ws, owners=owners, opens=opens))
        need(off == len(b), "schedule length")
        self.E = [len(s['us']) for s in self.stages]

def check_program(prog, sch):
    """Numbers in range, earlier wires only, lanes of calls and hints only, and room on the cube."""
    need(prog.maps[0] == [1 << i for i in range(128)], "map 0")
    lane = lambda o: o == NONE or o < 50 * prog.calls or prog.owns(o)
    for i, d in enumerate(prog.wires):
        if d['type'] == 1:
            need(all(sum(d[k]) <= len(a) for k, a in (('X', prog.X), ('L', prog.L), ('P', prog.P))), "terms")
            xs, ls, ps = prog.terms(i)
            need(d['k'] < len(prog.consts) and all(c < len(prog.consts) for _, c in ls), "constant")
            need(all(x < i for x in xs + [x for x, _ in ls] + [x for p in ps for x in p]), "later wire")
        elif d['type'] == 2: need(d['k'] < 9, "public word")
        else: need(d['type'] in (0, 3) and d['map'] < len(prog.maps) and all(map(lane, d['lanes'])), "view")
    need(all(lane(o) for ls, _ in prog.lcs for o in ls), "lane constraint")
    need((sch.nstages, sch.lg_sites_less6, sch.lg_room) == (5, 5, 14), "schedule head")
    need(prog.calls + ceil_div(prog.hints, 12) <= 1 << 11, "too many sites")
    need(len(prog.zero) + len(prog.lcs) <= 1 << 14, "too many constraints")

def check_schedule(prog, sch):
    """The two load-time tests of Section 2."""
    weighted, expanded, pending = set(), set(), {}
    def give(w):
        need(w not in expanded, "weight after expansion")
        weighted.add(w)
    for w in prog.zero: give(w)
    for l in range(5, -1, -1):
        st = sch.stages[l]
        for s in st['sums']:
            need(prog.wires[s]['type'] == 1, "expanding a non-sum")
            need(s in weighted and s not in expanded, "sum expanded twice or unweighted")
            expanded.add(s)
            xs, ls, ps = prog.terms(s)
            for x in xs: give(x)
            for x, _ in ls: give(x)
            for a, b2 in ps:
                key = (s, min(a, b2), max(a, b2))   # a product matches in either order
                pending[key] = pending.get(key, 0) + 1
        for s, u, w in st['opens']:
            key = (s, min(u, w), max(u, w))
            need(s in expanded and pending.get(key, 0) > 0, "opening without its product")
            pending[key] -= 1
            give(u); give(w)
    need(all(v == 0 for v in pending.values()), "unopened products")
    for w in weighted:
        if prog.wires[w]['type'] == 1: need(w in expanded, "weighted sum never expanded")
    need(sorted(weighted) == list(sch.weighted), "weighted wires differ")
    need(sch.E[0] == 0, "stage 0 opens products")

# ---------- formats ----------
PLACES_RESERVED = 3072            # low + pad ranges
class Level: pass

class Format:
    def __init__(self, num, raw, adv):
        f = u32s(raw, 0, 60)
        need(f[0] == le(b"seal") and f[1] == 1 and f[2] == 4 and f[6] == 130, "format head")
        self.num, self.n, self.nlev, self.positions = num, f[3], f[5], f[7]
        self.bp = f[4] + 5
        self.network = f[8] | (f[9] << 32); self.branch = f[10] | (f[11] << 32)
        n = self.n
        need(self.nlev in (3, 4), "levels")
        need(n in (16, 32, 64) or (0 < n <= 8192 and n % 128 == 0), "slots")
        self.nbar = clog2(n)
        self.delta = 1 if n >= 128 else 0
        need(min(7, self.nbar) + self.bp == 14 + self.delta, "bits of p'")
        self.n_u = ceil_div(self.positions, 1 << self.bp)
        self.A_units = ceil_div(n, 128)
        self.unit = 1 << (8 + self.delta)
        self.levels = []
        for L_ in range(self.nlev):
            v = f[12 + 8 * L_:20 + 8 * L_]
            lv = Level()
            lv.R = v[0] + (7 if L_ == 0 else 0)
            lv.Nf, lv.t, lv.gp, lv.g, lv.samples, lv.extra = v[1], v[2], v[3], v[4], v[5], v[6]
            lv.last = (L_ == self.nlev - 1)
            need((L_ == 0 or lv.R in (4, 5)) and (lv.extra > 0) == lv.last, "folds and seeds")
            lv.r0 = lv.extra - 1 if lv.last else None
            a = [u64(adv, 40 * L_ + 8 * j) for j in range(5)]
            if lv.last: lv.A, lv.r0_adv = a[0], lv.r0
            else: lv.a, lv.j, lv.D, lv.L, lv.u = a
            self.levels.append(lv)
        need(self.levels[0].R == 8 and f[19] == 15, "level 0")
        # rows and columns
        later = sum(lv.R for lv in self.levels[1:])
        used = PLACES_RESERVED + (1 + self.A_units * self.n_u) * self.unit
        k = ceil_div(used, 1 << later) << later
        for L_, lv in enumerate(self.levels):
            if L_ > 0:
                need(k % (1 << lv.R) == 0, "k not divisible"); k >>= lv.R
                nu -= lv.R
            else:
                nu = max(17, clog2(k))
            lv.k, lv.nu = k, nu
            lv.N = lv.Nf << (nu - 4)
            need(2 <= k <= (1 << nu), "k vs nu")
            want = 14 if L_ == 0 else (0 if lv.last else lv.R + 3)
            need(lv.samples == want, "sample count")
            lv.col_bytes = 528 if L_ == 0 else (256 if lv.R == 4 else 512)
            lv.col_pieces = ceil_div(lv.col_bytes, 88)
            lv.tree = L_                  # tree number = level number

# ---------- image ----------
class Image:
    def __init__(self, b):
        self.raw = b
        head = [u64(b, 8 * i) for i in range(128)]
        need(head[0] == le(b"pq-image"), "image magic")
        for i, v in zip((3, 7, 10, 15, 44, 56, 108, 120), (19, 1, 1, 2, 15, 2, 15, 1)):
            need(head[i] == v, "image head %d" % i)
        need(head[14] == 13, "index bits")
        self.network, self.branch, self.nformats = head[8], head[9], head[12]
        lens = head[24:43]
        off, self.sec = 1024, []
        for ln in lens:
            self.sec.append(b[off:off + ln]); off += ceil_div(ln, 64) * 64
        need(off == len(b), "image length")
        self.digest = circuit_digest(b)
        self.prog = Program(self.sec[4])
        self.sched = Schedule(self.sec[5])
        check_program(self.prog, self.sched)
        check_schedule(self.prog, self.sched)
        need(self.prog.n_table_consts == 1 << 14 <= len(self.prog.consts), "table constants")
        self.pos, self.kappa, self.npos = positions_and_kappa(self.prog)
        need(len(self.sec[0]) == 240 * self.nformats, "number of formats")
        self.formats = [Format(i, self.sec[0][240 * i:240 * i + 240], self.sec[9][240 * i:240 * i + 240])
                        for i in range(self.nformats)]
        need(all(f.n < g.n for f, g in zip(self.formats, self.formats[1:])), "order of formats")
        for f in self.formats:
            need(f.positions == self.npos, "positions differ")
            need(f.network == self.network and f.branch == self.branch, "network")

# ---------- the list ----------
class List:
    def __init__(self, b, image):
        self.nc, ntail = u32s(b, 0, 2)
        ent = b[8:]
        need(len(ent) == 32 * (2 * self.nc + ntail) and self.nc >= 1, "list length")
        E = [ent[32 * i:32 * i + 32] for i in range(len(ent) // 32)]
        self.d = E[0:2 * self.nc:2]; self.item = E[1:2 * self.nc:2]
        for x in self.d + self.item: need(x != Z32, "zero digest")
        tail = E[2 * self.nc:]
        need(len(tail) >= 1, "empty tail")
        if tail[-1] == b'\xff' * 32:
            nb = ceil_div(self.nc, 16)
            need(len(tail) == (1 << 13) + nb + 1, "bounded tail length")
            anchors = tail[:1 << 13]
            bb = b''.join(tail[1 << 13:(1 << 13) + nb])
            self.bound = [struct.unpack_from('<H', bb, 2 * i)[0] for i in range(self.nc)]
            # a bound >= 2^13 can never pass Chk, so the list is refused at once
            for u in self.bound: need(u < 1 << 13, "bound too large")
        else:
            need(1 <= len(tail) <= 1 << 13, "plain tail length")
            anchors = list(tail)
            self.bound = [len(tail) - 1] * self.nc
        self.na = len(anchors)
        anchors += [anchors[-1]] * ((1 << 13) - len(anchors))
        # T_l(j): halves of anchor j, as words
        self.T = [[le(a[16 * l:16 * l + 16]) for a in anchors] for l in range(2)]
        self.ntail = ntail
        self.root = leaf_tree_root(K_LIST, ent)
        fm = [f for f in image.formats if f.n >= self.nc]
        need(fm, "too many groups")
        self.fmt = fm[0]
        # public words per slot: d (4), item (4), bound (1), 64 bits each
        self.pub = []
        for i in range(self.fmt.n):
            g = min(i, self.nc - 1)
            w = [u64(self.d[g], 8 * j) for j in range(4)] + [u64(self.item[g], 8 * j) for j in range(4)]
            self.pub.append(w + [self.bound[g]])

def session_id(image, lst, salt):
    need(len(salt) == 32, "salt")
    data = lst.root + struct.pack('<I', lst.nc) + bytes([lst.fmt.num]) + lst.ntail.to_bytes(3, 'little') + salt
    return digest(tag(K_SESSION), image.digest, data)

# ---------- transcript over the seal's bytes ----------
class Transcript:
    def __init__(self, seal, image, lst):
        self.b, self.pos = seal, 32
        need(8192 <= len(seal) - 32 < 1 << 18, "seal length")
        self.sid = session_id(image, lst, seal[:32])
        self.state, self.step, self.queue = self.sid, 0, []

    def read(self, n):
        need(self.pos + n <= len(self.b), "seal truncated")
        r = self.b[self.pos:self.pos + n]; self.pos += n
        return r

    def done(self): need(self.pos == len(self.b), "trailing bytes")

    def _call(self, kind, data, j=0, grind=0):
        return G(tag(kind, 0, 0, j, grind, self.step), self.state, data)

    def _absorb4(self):
        data = b''.join(w.to_bytes(16, 'little') for w in self.queue)
        self.state = self._call(K_ABSORB, data)[:32]; self.step += 1; self.queue = []

    def absorb(self, w):                 # a known word (e.g. the constants 0..129)
        self.queue.append(w)
        if len(self.queue) == 4: self._absorb4()

    def word(self):                      # a prover word; clear and padded words are read alike
        w = le(self.read(16)); self.absorb(w); return w

    def words(self, n): return [self.word() for _ in range(n)]

    def absorb_constants(self):          # after step 0
        for c in range(130): self.absorb(c)

    def root(self, tree, height):
        r = self.read(32)
        if self.queue:
            self.queue += [0] * (4 - len(self.queue)); self._absorb4()
        self.state = self._call(K_ROOT, r + tag(K_NODE, tree, height, 0, 0, 0))[:32]; self.step += 1
        return r

    def nonce(self, g):
        nb = g // 8 + 1
        v = le(self.read(nb))
        if nb < 4 and v == (1 << (8 * nb)) - 1:
            v2 = le(self.read(4)); need(v2 >= v, "nonce encoding"); v = v2
        return v

    def draw(self, nch, g):
        """Draw nch challenges with g grinding bits; returns words."""
        need(len(self.queue) <= 3, "queue")
        data = b''.join(w.to_bytes(16, 'little') for w in self.queue).ljust(48, b'\0')
        # the nonce is written as 8 bytes little-endian at byte 48
        data += struct.pack('<Q', self.nonce(g))
        self.queue = []
        out0 = self._call(K_DRAW, data, 0, g)
        # the grinding bits are the low g bits of bytes 48..63, read little-endian
        need(le(out0[48:64]) & ((1 << g) - 1) == 0, "grinding")
        ch = [le(out0[32:48])]
        j = 1
        while len(ch) < nch:
            o = self._call(K_DRAW, data, j, g)
            ch += [le(o[16 * i:16 * i + 16]) for i in range(4)]; j += 1
        self.state = out0[:32]; self.step += 1
        return ch[:nch] if nch else []

    # ----- columns -----
    def leaf(self, lv, x, colb):
        cv = self.sid
        for l in range(lv.col_pieces):
            cv = digest(tag(K_PIECE, lv.tree, lv.col_pieces - 1 - l, 1 if l == 0 else 0, 0, x),
                        cv, colb[88 * l:88 * l + 88])
        return cv

    def open_columns(self, lv, root, xs):
        """Read the distinct columns in rising order and the missing siblings; check the root."""
        xs = sorted(set(xs))
        cols = {x: self.read(lv.col_bytes) for x in xs}
        known = {x: self.leaf(lv, x, cols[x]) for x in xs}
        depth, width = tree_depth(lv.N), lv.N
        for h in range(depth):
            for i in sorted(known):
                s = i ^ 1
                if s not in known:
                    known[s] = self.read(32) if s < width else Z32
            nxt = {}
            for i in sorted(known):
                p = i >> 1
                if p not in nxt:
                    nxt[p] = digest(tag(K_NODE, lv.tree, h + 1, 0, 0, p), Z32, known[2 * p] + known[2 * p + 1])
            known, width = nxt, ceil_div(width, 2)
        need(known.get(0) == root, "Merkle root")
        return cols

def decode_column(lv, level_no, colb):
    """Column bytes -> words.  Level 0: (128 symbols of f as elements of B, word of pi)."""
    if level_no == 0:
        f = [from_B_coords(sum(colb[32 * (r // 8) + (r % 8) + 8 * e] << (8 * e) for e in range(4)))
             for r in range(128)]
        return f, le(colb[512:528])
    if lv.R == 4:
        out = []
        for j in range(16):
            w = 0
            for d in range(4):
                sym = sum(colb[4 * j + d + 64 * e] << (8 * e) for e in range(4))
                w ^= mul(1 << d, from_B_coords(sym))
            out.append(w)
        return out
    return [le(colb[16 * j:16 * j + 16]) for j in range(32)]

def split64(w): return w & ((1 << 64) - 1), w >> 64   # low 64-bit number first

# ===== the claim, rounds, IP, steps 1 to 3 =====

RED = (1 << 128) | 0x87                       # x^128 + x^7 + x^2 + x + 1

def xmul(a):                                  # a * x, by shift and reduction (no product)
    a <<= 1
    return a ^ RED if a >> 128 else a

def one_tilde(r, n): return present(tuple(r), n)

@lru_cache(4)
def present(r, n):                          # 1~(r) = sum_{i<n} eq(r, i)
    return sum_words(eq_table(r)[:n])

def sum_words(ws):
    s = 0
    for w in ws: s ^= w
    return s

# ---------- the claim: v, and lambda on pads (kept as a log, resolved lazily) ----------
class Claim:
    """v* = v + <lambda, pi>.  Scaling lambda is O(1): updates are logged, and lambda
    is resolved by one backward pass over the log."""
    def __init__(self, tr):
        self.tr, self.v, self.log, self.next_pad = tr, 0, [], 1024

    def padded(self):                         # a sent word plus the next pad
        return self.tr.word(), self.new_pad()

    def new_pad(self):                        # a pad with no sent word (idle entry)
        p = self.next_pad; self.next_pad += 1
        need(p < PLACES_RESERVED, "out of pads")
        return p

    def clear(self): return self.tr.word()

    def scale(self, c0):                      # v, lambda := c0 v, c0 lambda
        if c0 != 1:
            self.v = mul(c0, self.v); self.log.append(('s', c0))

    def add_pad(self, p, c):                  # lambda[p] += c
        if c: self.log.append(('a', p, c))

    def update(self, c0, terms, public=0):
        """v := c0 v + sum c_j m_j + public; lambda := c0 lambda + c_j at pad of m_j."""
        self.scale(c0)
        for c, (w, p) in terms:
            self.v ^= mul(c, w); self.add_pad(p, c)
        self.v ^= public

    def lam(self):                            # resolve lambda as a dict pad -> coefficient
        out, m = {}, 1
        for e in reversed(self.log):
            if e[0] == 's': m = mul(m, e[1])
            else: out[e[1]] = out.get(e[1], 0) ^ mul(e[2], m)
        return out

def draw1(tr, g): return tr.draw(1, g)[0]

# ---------- the three rounds of degree 2 (5 grinding bits) ----------
def sum_round(cl):
    m, m2 = cl.padded(), cl.padded()
    y = draw1(cl.tr, 5)
    cl.update(y, [(1, m), (y ^ sq(y), m2)])
    return y

def eq_round(cl, r, j):
    m, m2 = cl.padded(), cl.padded()
    y = draw1(cl.tr, 5)
    cl.update(1, [(r[j] ^ y, m), (r[j] ^ sq(y), m2)])
    r[j] = y
    return y

def cross_round(cl):
    m, m2 = cl.padded(), cl.padded()
    y = draw1(cl.tr, 5)
    cl.update(y, [(1, m), (sq(y), m2)])
    return y

# ---------- IP(E) ----------
def IP(cl, E, g_gamma=4):
    """Returns (y(e), y'(e) for e<E, varpi, gamma, a).  New claim:
    sum_e (gamma y(e) A_e + a y'(e) B_e) + varpi Lambda."""
    idle = cl.new_pad()                       # idle pad before the cross rounds' pads
    rounds, Ep = [], E + 1
    while Ep > 1:
        rounds.append((Ep, cross_round(cl)))
        Ep = ceil_div(Ep, 2)
    varpi = 1
    for _, y in rounds: varpi = mul(varpi, y)
    a = cl.clear()
    gamma = draw1(cl.tr, g_gamma)
    ya, yb = [1], [1]                         # multipliers by position, built backwards
    for Ep, y in reversed(rounds):
        h = ceil_div(Ep, 2)
        na, nb = [0] * Ep, [0] * Ep
        for p in range(h):
            na[p], nb[p] = ya[p], mul(y, yb[p])        # first half: A x1, B xy
            if p + h < Ep:
                na[p + h], nb[p + h] = mul(y, ya[p]), yb[p]   # second half: A xy, B x1
        ya, yb = na, nb
    cl.v ^= mul(gamma, a)
    cl.add_pad(idle, mul(gamma, ya[E]))
    return ya[:E], yb[:E], varpi, gamma, a

# ---------- lane weights: accumulate per (lane, half, map), expand once ----------
def expand_acc(prog, acc):
    """(lane, half, map) -> coefficient  ==>  lane -> 64 words (weight of bit z)."""
    out = {}
    for (lane, half, mp), c in acc.items():
        if not c: continue
        row = out.setdefault(lane, [0] * 64)
        if mp == 0:                           # identity: c * x^(64 half + z) by shifts
            w = c
            for _ in range(64 * half): w = xmul(w)
            for z in range(64):
                row[z] ^= w; w = xmul(w)
        else:
            M = prog.maps[mp]
            for z in range(64): row[z] ^= mul(c, M[64 * half + z])
    return out

def steps123(tr, image, lst):
    prog, sch, fmt = image.prog, image.sched, lst.fmt
    n, nbar = fmt.n, fmt.nbar
    cl = Claim(tr)
    tbase = len(prog.consts) - (1 << 14)

    def const(idx):
        if idx >= tbase:                      # table constant 2j+l stands for T_l(j)
            j2 = idx - tbase
            return lst.T[j2 % 2][j2 // 2]
        return prog.consts[idx]

    # ---- step 1: constraints ----
    ch = tr.draw(nbar + 14, 9)
    r = ch[:nbar][::-1]                       # drawn top bit first; r[j] is bit j
    theta = ch[nbar:]
    tpow = [1]                                # theta^j = prod theta_b^{j_b}
    for t in theta: tpow = tpow + [mul(x, t) for x in tpow]
    nz = len(prog.zero)
    o_lin = {}
    for j, w in enumerate(prog.zero):
        o_lin[w] = o_lin.get(w, 0) ^ tpow[j]
    lc_w = [tpow[nz + j] for j in range(len(prog.lcs))]
    sumw = {}                                 # weight of a sum when expanded (for its products)

    def expand(s):
        o = o_lin.pop(s, 0); sumw[s] = o
        d = prog.wires[s]
        if o:
            cl.v ^= mul(mul(o, const(d['k'])), one_tilde(r, n))
        xs, ls, _ = prog.terms(s)
        for x in xs: o_lin[x] = o_lin.get(x, 0) ^ o
        for x, ci in ls: o_lin[x] = o_lin.get(x, 0) ^ mul(o, const(ci))

    # ---- step 2: stages 5..1 ----
    order = list(range(3, nbar)) + [2, 1, 0]
    for l in range(5, 0, -1):
        st = sch.stages[l]
        for s in st['sums']: expand(s)
        for j in order: eq_round(cl, r, j)
        E = sch.E[l]
        ya, yb, varpi, gamma, a = IP(cl, E, g_gamma=5)
        need(varpi != 0, "varpi is 0")
        iv = inv(varpi)
        cl.scale(iv)
        for e, u in enumerate(st['us']):
            cA = mul(mul(gamma, ya[e]), iv)
            cB = mul(mul(a, yb[e]), iv)
            o_lin[u] = o_lin.get(u, 0) ^ cA
            for jj in range(st['starts'][e], st['starts'][e + 1]):
                w, s = st['ws'][jj], st['owners'][jj]
                o_lin[w] = o_lin.get(w, 0) ^ mul(cB, sumw[s])

    # ---- step 3: split ----
    for s in sch.stages[0]['sums']: expand(s)
    eqr = eq_table(r)
    one = sum_words(eqr[:n])
    acc = {}                                  # (lane, half, map) -> coefficient

    def put(lane, half, mp, c):
        if lane == NONE or not c: return
        k = (lane, half, mp); acc[k] = acc.get(k, 0) ^ c

    for w, o in o_lin.items():
        if not o: continue
        d = prog.wires[w]
        if d['type'] == 2:                    # public word k, summed over i<n
            t = 0
            for i in range(n):
                if lst.pub[i][d['k']]: t ^= mul(eqr[i], lst.pub[i][d['k']])
            cl.v ^= mul(o, t)
        elif d['type'] in (0, 3):             # view: map of (l0+l1 | l2+l3)
            ln = d['lanes']
            put(ln[0], 0, d['map'], o); put(ln[1], 0, d['map'], o)
            put(ln[2], 1, d['map'], o); put(ln[3], 1, d['map'], o)
        else:
            need(False, "unexpanded sum at step 3")
    for (ls, c), o in zip(prog.lcs, lc_w):    # lane constraint as one word, map 0
        cl.v ^= mul(mul(o, c), one)
        for x in (ls[0], ls[1], ls[4]): put(x, 0, 0, o)
        for x in (ls[2], ls[3], ls[5]): put(x, 1, 0, o)

    acc_in = {k: c for k, c in acc.items() if k[0] % 2 == 0}
    acc_out = {k: c for k, c in acc.items() if k[0] % 2 == 1}
    r1 = list(r)
    v1 = cl.padded()                          # the In term, set aside
    cl.update(1, [(1, v1)])

    # eleven sum rounds fold m, low bit first
    rp = [sum_round(cl) for _ in range(11)]
    eqm = eq_table(rp)
    acc2 = {}
    for (lane, half, mp), c in acc_out.items():
        m, lz = lane // 50, (lane % 50) // 2
        k = (lz, half, mp); acc2[k] = acc2.get(k, 0) ^ mul(eqm[m], c)
    Urows = expand_acc(prog, acc2)
    U = [0] * 1600                            # index 64 l + z, lane l = x + 5y
    for lz, row in Urows.items(): U[64 * lz:64 * lz + 64] = row

    return dict(claim=cl, r1=r1, r=list(r), rp=rp, acc_in=acc_in, U=U,
                v1=v1[0], v1_pad=v1[1])

# ===== steps 4 to 6 =====

# Keccak-f constants: round constants RC_l, and rho offsets ROT[x][y]
KECCAK_RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61],
       [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
LIVE = 64 * 23                                # live sites per slot

def lane_ix(x, y): return 64 * (x % 5 + 5 * (y % 5))

def keccak_LT(V):
    """U := L^T V for L = pi o rho o theta, on 1600 words (index 64(x+5y)+z). Additions only."""
    P = [0] * 1600                            # pi^T: U[x,y] = V[y, 2x+3y]
    for x in range(5):
        for y in range(5):
            s, d = lane_ix(y, 2 * x + 3 * y), lane_ix(x, y)
            P[d:d + 64] = V[s:s + 64]
    Rr = [0] * 1600                           # rho^T: U[x,y,z] = P[x,y,z+rot]
    for x in range(5):
        for y in range(5):
            d, k = lane_ix(x, y), ROT[x][y]
            for z in range(64): Rr[d + z] = P[d + (z + k) % 64]
    D = [[sum_words(Rr[lane_ix(x, y) + z] for y in range(5)) for z in range(64)] for x in range(5)]
    out = [0] * 1600                          # theta^T
    for x in range(5):
        for y in range(5):
            d = lane_ix(x, y)
            for z in range(64):
                out[d + z] = Rr[d + z] ^ D[(x + 1) % 5][z] ^ D[(x - 1) % 5][(z + 1) % 64]
    return out

def layer_order(nbar):
    """Variables of step 4 as indices into the point (i bits, then m bits at nbar+j)."""
    d = max(0, 7 - nbar)
    M = lambda j: nbar + j
    o = [0, 1, 2] + [M(j) for j in range(4)] + list(range(7, nbar))
    o += [M(j) for j in range(6 + d, 11)] + [M(4), M(5)]
    for j in (6, 3, 4, 5): o.append(j if j < nbar else M(6 + j - nbar))
    return o

def steps456(tr, image, lst, s):
    prog, fmt = image.prog, lst.fmt
    n, nbar = fmt.n, fmt.nbar
    cl, U = s['claim'], s['U']
    pt = list(s['r']) + list(s['rp'])         # point (r, r') over (i, m)
    order = layer_order(nbar)

    # ---- step 4: layers 23..0 ----
    for l in range(23, -1, -1):
        # remove the round constant (lane 0), times the live indicator at (r, r')
        rcw = sum_words(U[z] for z in range(64) if (KECCAK_RC[l] >> z) & 1)
        if rcw:
            live = mul(one_tilde(pt[:nbar], n), sum_words(eq_table(pt[nbar:])[:LIVE]))
            cl.v ^= mul(rcw, live)
        for j in order: eq_round(cl, pt, j)
        # chi as an inner product of 960 terms; entry 192y + 64j + z
        # A_e is the lone factor Theta_1, Theta_3, Theta_4; B_e the bracket beside it
        ya, yb, varpi, gamma, a = IP(cl, 960)
        Upp = [0] * 1600
        for y in range(5):
            for z in range(64):
                Ux = [U[lane_ix(x, y) + z] for x in range(5)]
                T = lambda x: lane_ix(x, y) + z
                brackets = [(1, [(Ux[0], 2), (Ux[4], 0)]),
                            (3, [(Ux[1], 2), (Ux[2], 4)]),
                            (4, [(Ux[3], 0)])]
                for j, (xa, bs) in enumerate(brackets):
                    e = 192 * y + 64 * j + z
                    Upp[T(xa)] ^= mul(gamma, ya[e])
                    cb = mul(a, yb[e])
                    for cu, xb in bs:
                        if cu: Upp[T(xb)] ^= mul(cb, cu)
                for x in range(5):            # Lambda = sum (U_x + U_{x+3}) Theta_x, times varpi
                    c = Ux[x] ^ Ux[(x + 3) % 5]
                    if c: Upp[T(x)] ^= mul(varpi, c)
        U = keccak_LT(Upp)                    # now a claim about S_l

    # ---- step 5: end batching ----
    r1 = s['r1']; r2, rp2 = pt[:nbar], pt[nbar:]
    mu = draw1(tr, 4)
    cl.update(mu, [(1, (s['v1'], s['v1_pad']))])
    pos, kappa = image.pos, image.kappa

    # j = 1: the weight of bit z of a lane is c times the image of that bit under its map
    image_of = lambda half, mp: prog.maps[mp][64 * half:64 * half + 64]
    K1 = 0
    for (o, half, mp), c in s['acc_in'].items():
        kap = kappa.get(o, 0)
        if kap: K1 ^= mul(c, sum_words(w for z, w in enumerate(image_of(half, mp)) if (kap >> z) & 1))
    # j = 2: U2(o, z) = mu eq(r', m) U[l, z] on live sites; mu applied at the end
    eqm = eq_table(rp2)
    K2, C2 = 0, {}                            # (position, lane in site) -> sum of eq(r', m)
    for m in range(LIVE):
        cm = eqm[m]
        for l in range(25):
            o = 50 * m + 2 * l
            if not prog.owns(o): continue
            kap = kappa.get(o, 0)
            if kap:
                kl = sum_words(U[64 * l + z] for z in range(64) if (kap >> z) & 1)
                if kl: K2 ^= mul(cm, kl)
            p = pos.get(o)
            if p is not None: C2[(p, l)] = C2.get((p, l), 0) ^ cm
    # constants kappa, read as c 1(i), into v
    cl.v ^= mul(K1, one_tilde(r1, n)) ^ mul(mul(mu, K2), one_tilde(r2, n))

    # 21 sum rounds: z5..z0, then p14..p0
    ys = [sum_round(cl) for _ in range(21)]
    bz = [ys[5 - k] for k in range(6)]
    bp = [ys[6 + 14 - k] for k in range(15)]
    eqz, eqp = eq_table(bz), eq_table(bp)
    # U~1(b), U~2(b)
    by_map = {}
    for (o, half, mp), c in s['acc_in'].items():
        if pos.get(o) is not None: by_map[half, mp] = by_map.get((half, mp), 0) ^ mul(c, eqp[pos[o]])
    U1t = sum_words(mul(c, sum_words(mul(e, w) for e, w in zip(eqz, image_of(*k)))) for k, c in by_map.items())
    Ul = [sum_words(mul(eqz[z], U[64 * l + z]) for z in range(64) if U[64 * l + z]) for l in range(25)]
    U2t = 0
    for (p, l), c in C2.items():
        if c and Ul[l]: U2t ^= mul(eqp[p], mul(c, Ul[l]))
    U2t = mul(mu, U2t)

    # the weight as terms: (point over row bits then place bits, table over all units)
    # point = 7 row coordinates (rho low bit first), then 8+delta place coordinates
    unit, bpb = fmt.unit, fmt.bp
    ring = PLACES_RESERVED // unit
    NU = ring + 1 + fmt.A_units * fmt.n_u
    mi = min(7, nbar)
    row_pt = [bz[3], bz[4], bz[5], bp[2], bp[3], bp[4], bp[5]]
    eq_u = eq_table(bp[bpb:15])

    def point(rj):
        h = bp[5:bpb] + rj[3:mi]              # h0 = p5 sits in the row
        return row_pt + rj[0:3] + h[1:]

    Omega = []
    for rj, ut in ((r1, U1t), (r2, U2t)):
        tab = [0] * NU
        eq_a = eq_table(rj[mi:nbar])
        for a_ in range(fmt.A_units):
            ca = mul(ut, eq_a[a_])
            for u in range(fmt.n_u):
                tab[ring + 1 + a_ * fmt.n_u + u] = mul(ca, eq_u[u])
        Omega.append((point(rj), tab))

    # mix in the ring unit: a' (padded), mu'
    ap = cl.padded()
    mup = draw1(tr, 4)
    cl.update(1, [(mup, ap)])
    tab = [0] * NU; tab[ring] = mup
    Omega.append((point(r1), tab))            # Omega = Omega_0 + mu' Omega_1

    # ---- step 6: ring switch ----
    Xi = [cl.clear() for _ in range(32)]
    vs = tr.draw(33, 4)
    eqb = eq_table([bz[0], bz[1], bz[2], bp[0], bp[1]])   # c = (z0, z1, z2, p0, p1)
    pub = mul(vs[32], sum_words(mul(eqb[c], Xi[c]) for c in range(32)))
    cur = list(Xi)
    for j in range(32):                       # sum_c e_c Xi_c^(2^j)
        pub ^= mul(vs[j], sum_words(mul(E_BASIS[c], cur[c]) for c in range(32)))
        cur = [sq(x) for x in cur]
    cl.update(vs[32], [], pub)

    # claim is <alpha, f>, alpha = sum_{j<32} varsigma_j Omega^(2^j)
    return dict(claim=cl, varsigma=vs[:32], Omega=Omega, units=NU, ring=ring, unit=unit)

# ===== step 0, steps 7 to 9, parameter test, main =====
from fractions import Fraction
from math import comb

def eq_ff(a, b):
    """eq(a, b) for two field points: prod (a_j b_j + (1 + a_j)(1 + b_j))."""
    p = 1
    for x, y in zip(a, b):
        p = mul(p, mul(x, y) ^ mul(1 ^ x, 1 ^ y))
    return p

def fold_vec(vals, ys):
    """Fold a table on its low bits at ys, low bit first: sum_j eq(ys, j) vals[j]."""
    et = eq_table(ys)
    return sum_words(mul(et[j], v) for j, v in enumerate(vals) if v)

def x_powers(x, K):
    """X_I(omega(x)) for I < K, as prod_j omega(x >> j)^(I_j)."""
    t, j = [1], 0
    while len(t) < K:
        w = omega(x >> j)
        t = t + [mul(v, w) for v in t]; j += 1
    return t[:K]

def poly_at(coeffs, x):
    """sum_I c_I X_I(omega(x))."""
    xp = x_powers(x, len(coeffs))
    return sum_words(mul(c, p) for c, p in zip(coeffs, xp) if c)

# ---------- weights: sums of tensor products over place bits ----------
# ('t', coef, pairs, table): w(I) = coef * prod_b pairs[b][I_b] * table[I >> len(pairs)]  (table None: 1)
# ('s', dict):               w(I) = dict[I]   (lambda on the pad places)

def fold_weights(comps, ys):
    """Fold every weight on its low place bits at ys, low bit first."""
    out = []
    for c in comps:
        if c[0] == 's':
            d = c[1]
            for y in ys:
                nd = {}
                for I, v in d.items():
                    f = mul(v, y if I & 1 else 1 ^ y)
                    nd[I >> 1] = nd.get(I >> 1, 0) ^ f
                d = nd
            out.append(('s', d))
            continue
        _, coef, pairs, tab = c
        pairs = list(pairs)
        for y in ys:
            if pairs:
                p0, p1 = pairs.pop(0)
                coef = mul(coef, mul(1 ^ y, p0) ^ mul(y, p1))
            elif tab is not None:
                tab = [mul(1 ^ y, tab[2 * i]) ^ (mul(y, tab[2 * i + 1]) if 2 * i + 1 < len(tab) else 0)
                       for i in range(ceil_div(len(tab), 2))]
            # no pairs and no table: w is constant, and (1+y)+y = 1
        out.append(('t', coef, pairs, tab))
    return out

def weights_dot(comps, h):
    """sum_I w(I) h(I) over I < len(h)."""
    K, total = len(h), 0
    for c in comps:
        if c[0] == 's':
            for I, v in c[1].items():
                if I < K: total ^= mul(v, h[I])
            continue
        _, coef, pairs, tab = c
        if not coef: continue
        t = [coef]
        for p0, p1 in pairs:
            if len(t) >= K and tab is None:                 # higher bits are 0 for I < K
                t = [mul(x, p0) for x in t]; continue
            t = [mul(x, p0) for x in t] + [mul(x, p1) for x in t]
        b, mask = len(pairs), (1 << len(pairs)) - 1
        for I in range(K):
            if tab is None:
                if I >= len(t): break
                w = t[I]
            else:
                ti = I >> b
                if ti >= len(tab) or not tab[ti]: continue
                w = mul(t[I & mask], tab[ti])
            if w and h[I]: total ^= mul(w, h[I])
    return total

# ---------- Lemma 3: the parameter test, on loading ----------
def param_test(fmt):
    q = 1 << 128
    def eps2(A, N, t): return (Fraction(A - 1) * (Fraction(1, N) + Fraction(1, 1 << 64))) ** t
    for L_, lv in enumerate(fmt.levels):
        if lv.last:
            need(lv.k + 3 * lv.r0 < lv.A <= lv.N, "test: A")
            need(eps2(lv.A, lv.N, lv.t) <= Fraction(1 << lv.gp, 1 << 132), "test: eps2 last")
            eps1 = Fraction(1 << lv.R, q) ** (lv.r0 + 1) * Fraction(comb(lv.N, lv.k + 2 * lv.r0 + 1), comb(lv.A - lv.r0 - 1, lv.k + lv.r0))
            need(eps1 <= Fraction(1 << lv.g, q), "test: eps1")
            continue
        R, k, N, nu = lv.R, lv.k, lv.N, lv.nu
        tau = R + 3                               # tau is taken as R + 3 by definition
        need(2 <= k < N and k <= 1 << nu and lv.D >= 1, "test: shape")
        need(k + (R + 1) * lv.j <= lv.a <= N, "test 1")
        need(N * lv.a + lv.L * N * (k - 1) < (lv.L + 1) * lv.a ** 2, "test 2")
        need(lv.L ** 3 * (R + nu - 1) ** tau <= min(lv.u ** R * lv.D ** 3, q - 1), "test 3")
        extra = 2 if L_ == 0 else 0
        need(Fraction(N, lv.j + 1) + lv.D + 1 + lv.u + R + extra <= 1 << lv.g, "test 4")
        need(eps2(lv.a + (R - 1) * lv.j, N, lv.t) + Fraction(1, q) <= Fraction(1 << lv.gp, 1 << 132), "test 5")

# ---------- step 0: commit and coded samples ----------
def step0(tr, fmt):
    lv = fmt.levels[0]
    root = tr.root(lv.tree, tree_depth(lv.N))
    nu, S = lv.nu, lv.samples
    ch = tr.draw(S * (8 + nu), lv.g + 4)
    smp = []
    for i in range(S):
        z = ch[(8 + nu) * i:(8 + nu) * (i + 1)]
        rows, place = z[:7] + [z[7 + nu]], list(z[7:7 + nu])   # 7 rows, nu places, 8th row
        w = omega(i)
        place[8], place[9] = w, sq(w) ^ w                      # ninth and tenth place coordinates
        smp.append(dict(rows=rows, place=place))
    for sm in smp: sm['v'] = tr.word()                         # all values, then all slopes
    for sm in smp: sm['s'] = tr.word()
    tr.absorb_constants()                                      # the words 0..129
    return root, smp

# ---------- step 7: folds of the rows, then of the pads ----------
def step7(tr, fmt, s, smp):
    cl, g = s['claim'], fmt.levels[0].g + 4
    ys = []
    for j in range(8):
        if j < 7: m, m2 = cl.padded(), cl.padded()
        else: e0, e2 = cl.clear(), cl.clear()
        if j > 0:
            for sm in smp: sm['s'] = cl.clear()
        y = draw1(tr, g)
        if j < 7:
            cl.update(y, [(1, m), (y ^ sq(y), m2)])
        else:                                                  # sum over the eighth variable, clear
            cl.v = e0 ^ mul(y, cl.v) ^ mul(y ^ sq(y), e2)
        for sm in smp: sm['v'] ^= mul(y ^ sm['rows'][j], sm['s'])
        ys.append(y)
    lam, y8 = cl.lam(), ys[7]
    # alpha'' = (1+y8) alpha' + y8 lambda, alpha = sum_j varsigma_j Omega^(2^j)
    comps = []
    for point, tab in s['Omega']:
        P, T = list(point), list(tab)
        for j in range(32):
            coef = mul(mul(s['varsigma'][j], 1 ^ y8), eq_ff(P[:7], ys[:7]))
            if coef and any(T):
                comps.append(('t', coef, [(1 ^ c, c) for c in P[7:]], list(T)))
            P = [sq(x) for x in P]; T = [sq(x) if x else 0 for x in T]
    comps.append(('s', {p: mul(y8, c) for p, c in lam.items() if c}))
    return cl.v, ys, comps

# ---------- steps 8 and 9: the levels ----------
def draw_points(tr, lv, nsamples):
    tw = ceil_div(lv.t, 2)
    if lv.last:
        ch, ws, sch = [], tr.draw(tw, lv.gp), []
    else:
        d = tr.draw(lv.t + tw + nsamples, lv.gp)
        ch, ws, sch = d[:lv.t], d[lv.t:lv.t + tw], d[lv.t + tw:]
    nums = []
    for w in ws: nums += list(split64(w))
    return ch, [x % lv.N for x in nums[:lv.t]], sch

def fold_column(L_, lv, colb, ys):
    if L_ == 0:
        f, pi = decode_column(lv, 0, colb)
        psi = fold_vec(f, ys[:7])
        return mul(1 ^ ys[7], psi) ^ mul(ys[7], pi)
    return fold_vec(decode_column(lv, L_, colb), ys)

def levels(tr, fmt, root0, v, ys, comps, smp):
    roots, cur_ys = [root0], ys
    for L_ in range(fmt.nlev - 1):
        lv, nx = fmt.levels[L_], fmt.levels[L_ + 1]
        roots.append(tr.root(nx.tree, tree_depth(nx.N)))          # commit g as the next table
        new_smp = []
        if not nx.last:
            nz = nx.R + nx.nu
            ch = tr.draw(nx.samples * nz, nx.g + 4)
            for i in range(nx.samples):
                z = ch[nz * i:nz * (i + 1)]
                new_smp.append(dict(rows=z[:nx.R], place=z[nx.R:]))
            for sm in new_smp: sm['v'] = tr.word()
            for sm in new_smp: sm['s'] = tr.word()
        else:                                                     # step 9: seeds and g'
            r0 = nx.r0
            sd = tr.draw(2 * (r0 + 1), nx.g + 4)
            xi, xi2 = sd[:r0 + 1], sd[r0 + 1:]
            gprime = tr.words(nx.k + r0)
        # points of this level, and the challenges of its samples
        ch, xs, sch = draw_points(tr, lv, len(smp))
        cols = tr.open_columns(lv, roots[L_], xs)
        for c, x in zip(ch, xs):
            v ^= mul(c, fold_column(L_, lv, cols[x], cur_ys))
            comps.append(('t', c, [(1, omega(x >> b)) for b in range(lv.nu)], None))
        for c, sm in zip(sch, smp):
            v ^= mul(c, sm['v'])
            comps.append(('t', c, [(1 ^ z, z) for z in sm['place']], None))
        # R+ sum rounds fold j, low bit first (all words clear)
        nys = []
        for j in range(nx.R):
            m, m2 = tr.word(), tr.word()
            if not nx.last and j > 0:
                for sm in new_smp: sm['s'] = tr.word()
            y = draw1(tr, 6 if nx.last else nx.g + 4)
            v = m ^ mul(y, v) ^ mul(y ^ sq(y), m2)
            for sm in new_smp: sm['v'] ^= mul(y ^ sm['rows'][j], sm['s'])
            nys.append(y)
        comps = fold_weights(comps, nys)
        smp, cur_ys = new_smp, nys
    # step 9: the whole folded row, then the points of the last level
    lv = fmt.levels[-1]
    h = tr.words(lv.k)
    _, xs, _ = draw_points(tr, lv, 0)
    cols = tr.open_columns(lv, roots[-1], xs)
    r0 = lv.r0
    for x in xs:
        U = decode_column(lv, fmt.nlev - 1, cols[x])
        xp = x_powers(x, r0 + 1)
        lhs = poly_at(gprime, x)
        rhs, p = 0, list(xi)                                      # p_j = xi_j xi'_j^i
        for i in range(1 << lv.R):
            Mi = sum_words(mul(pj, xp[j]) for j, pj in enumerate(p))
            rhs ^= mul(Mi, U[i])
            p = [mul(pj, xi2[j]) for j, pj in enumerate(p)]
        need(lhs == rhs, "multiplier test")
        need(poly_at(h, x) == fold_vec(U, cur_ys), "folded column")
    need(v == weights_dot(comps, h), "final inner product")

# ---------- main ----------
def verify(image_b, list_b, seal_b):
    image = Image(image_b)
    for f in image.formats: param_test(f)
    lst = List(list_b, image)
    fmt = lst.fmt
    tr = Transcript(seal_b, image, lst)
    root0, smp = step0(tr, fmt)
    s = steps123(tr, image, lst)
    s = steps456(tr, image, lst, s)
    v, ys, comps = step7(tr, fmt, s, smp)
    levels(tr, fmt, root0, v, ys, comps, smp)
    tr.done()

def main():
    tags = sys.argv[1:2] == ['-t']
    if len(sys.argv) != 4 + tags:
        print("usage: verify.py [-t] IMAGE LIST SEAL"); sys.exit(2)
    data = [open(p, 'rb').read() for p in sys.argv[1 + tags:]]
    try:
        verify(*data)
        print("accepted", "(trees %d, height %d, j %d, grinding %d, steps %d)" % tuple(WIDEST) if tags else "")
    except Refuse as e:
        print("refused:", e); sys.exit(1)
    except (struct.error, IndexError, KeyError, ValueError) as e:
        print("refused: malformed input (%s)" % e); sys.exit(1)

if __name__ == "__main__":
    main()
