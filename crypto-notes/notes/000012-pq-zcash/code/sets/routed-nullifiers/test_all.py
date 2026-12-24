import pytest, random, os
from ledger import *
def F(kind=(32, 2), **k): return Fmt(idlen=kind[0], B=kind[1], Wi=2, Ki=2, K=3, bits=[4, 4, 0], E=2, G=2, D=1, dtile=5, dblk=3, **k)
KINDS = [(32, 2), (23, 2), (32, 3)]   # identifier bytes, bridge epochs
def tip(c): return c.anch[c.t]
def coinbase(c, w, v, certs=()):
    n = w.note(v); c.block([], list(certs), public=[(cm_of(n), v)]); return n
def noise(c, w, k=3):
    A = tip(c); d = [w.dummy(A.e) for _ in range(k)]; return prove_tx(c.f, A, ([x[0] for x in d], []), ([x[1] for x in d], []))
def spend(c, w, n, edit=None, mut=(), v=None, amt=0, **k):
    A = tip(c); ins = w.inputs(c, n, **k)
    if ins is None: return None, None
    if edit: ins = edit(ins)
    o = w.note(n.v if v is None else v); return o, prove_tx(c.f, A, ([x[0] for x in ins], [(cm_of(o), amt)]), ([x[1] for x in ins], [o]), mut)
def renew(c, w, n, ck=None, amt=0):
    A = tip(c); ins = w.inputs(c, n, ck=ck, final="ckpt", slots=1); x = ins[-1][1]
    return x["new"], prove_tx(c.f, A, ([ins[0][0]], [(ck_of(*x["new"], x["mk"]), amt)]), ([x], [0]))
def run(c, w, k, whole=True):
    for _ in range(k): c.block([noise(c, w)], c.due(whole))
def start(*kind, **k):
    c = Chain(F(*kind, **k)); w = Wallet(c.f); run(c, w, 1); return c, w, coinbase(c, w, 5)

def test_field():   # Rabin irreducibility test
    def frob(k):
        x = 2
        for _ in range(k): x = gmul(x, x)
        return x
    def gcd(a, b):
        while b:
            while a.bit_length() >= b.bit_length(): a ^= b << (a.bit_length() - b.bit_length())
            a, b = b, a
        return a
    assert frob(FB) == 2 and all(gcd(1 << FB | 0x87, frob(FB // q) ^ 2) == 1 for q in (2, 3))
@pytest.mark.parametrize("n", [0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 200])
def test_tile(n):
    it = [(random.getrandbits(3), os.urandom(32)) for _ in range(n)]; t = Tile(1, 0, 1, 3, b"x", it)
    for l, i in it: assert client_open(t.rec, l, 3, t.serve(l, 3), tkey(l, 3, i)) is None
    for l in range(8):
        for pb in (0, 2, 3):
            k = tkey(l, 3, os.urandom(32)); x = client_open(t.rec, l >> 3 - pb, pb, t.serve(l >> 3 - pb, pb), k)
            assert check_absent(t.rec, k, x, 5)
    for l, i in it:   # no leaf and gap excludes a member
        assert not any(check_absent(t.rec, tkey(l, 3, i), (j, t.arr[g_*j:g_*j+g_+1], g, path(t.L, j)), 5) for j in range(t.nl) for g in range(g_))
    if n > 8:
        j, a, p, q = t.serve(3, 3)
        _, b, u, v = t.serve(0, 0); k = 3 << KB - 3 | 5   # the last adds a leaf before the first, which shows an absent key
        for bad in [(j, a[:1] + [a[1] ^ 1] + a[2:], p, q), (j + 1, a, p, q), (j, a[:-g_], p, q), (-1, [0, k, k] + b, u, v)]:
            with pytest.raises((AssertionError, KeyError)): client_open(t.rec, 3, 3, bad, 3 << KB - 3 | 5)
@pytest.mark.parametrize("kind", KINDS)
@pytest.mark.parametrize("whole", [True, False])
def test_every_age(kind, whole):
    c, w, n = start(kind)
    for age in range(45):
        d = c.fork(); v = Wallet(c.f); v.nk, v.auth, v.pk = w.nk, w.auth, w.pk
        o, tx = spend(d, v, n); assert d.block([tx], d.due(whole))[-1:] == [tx]
        if tip(c).f == 0: assert not v.log                     # young note: no server
        assert not {x for x, _ in v.log} & {y.id for y in c.f.S.A(tx["h"] // c.f.E)}
        if age % 4 == 0:
            for _ in range(16):                                # every later attempt fails, in the window or in a tile
                _, t2 = spend(d, v, n); assert t2 is None or t2 not in d.block([t2], [])
                run(d, w, 1, whole)
        run(c, w, 1, whole)
@pytest.mark.parametrize("kind", KINDS)
def test_checkpoint(kind):
    c, w, n = start(kind); ck = None; cks = [None]
    for _ in range(5):
        run(c, w, 6, False); ck, tx = renew(c, w, n, ck); assert tx in c.block([tx], c.due(False)); cks.append(ck)
    assert len(w.inputs(c, n, ck=ck)) == 1 and len(w.inputs(c, n)) > 3
    _, tx = spend(c, w, n, ck=cks[2]); assert tx in c.block([tx], [])
    for _ in range(14):
        for k in cks:
            _, t2 = spend(c, w, n, ck=k); assert t2 is None or t2 not in c.fork().block([t2], [])
        run(c, w, 1)
@pytest.mark.parametrize("kind", KINDS)
def test_bad_witness(kind):
    c, w, n = start(kind); run(c, w, 13, False); f = c.f
    def ed(fn):
        def g(ins): ins = [(e, dict(x)) for e, x in ins]; return fn(ins) or ins
        return g
    def skip(i): j, r, s, x = i[-1][1]["cover"]; x = list(x); x[[bool(y) for y in x].index(True)] = None; i[-1][1]["cover"] = j, r, s, x
    def last(i): j, r, s, x = i[-1][1]["cover"]; x = list(x); x[max(k for k in range(f.K) if x[k])] = None; i[-1][1]["cover"] = j, r, s, x
    def beyond(i): r, q = i[0][1]["new"]; i[0][1]["new"] = r, q + 1; i[1][1]["ck"] = r, q + 1
    def fake(i): j, r, s, x = i[-1][1]["cover"]; i[-1][1]["cover"] = j, tuple(y._replace(b=y.b + 1) for y in r), s, x
    def lab(i): e = bytearray(i[-1][0]); e[f.idlen] ^= 1; i[-1] = bytes(e), i[-1][1]
    def ident(i): e = bytearray(i[-1][0]); e[0] ^= 1; i[-1] = bytes(e), i[-1][1]
    def nk(i): i[-1][1]["nk"] = os.urandom(32)
    def pos(i):
        for _, x in i: x["pos"] += 1
    def mu(i):
        for _, x in i: x["mu"], x["amt"] = 0, 0
    assert len(w.inputs(c, n)) == 2 and spend(c, w, n)[1]["pi"]
    for fn in (skip, last, beyond, fake, lab, ident, nk, pos, mu, lambda i: i[1:], lambda i: i[::-1]): assert spend(c, w, n, edit=ed(fn))[1]["pi"] is None
    e = w.inputs(c, n)[-1][0]; assert prove_tx(f, tip(c), ([e], []), ([dict(mode="dummy", r=w.nk)], []))["pi"] is None
    _, tx = spend(c, w, n); run(c, w, f.G); assert not c.block([tx], [])          # anchor expired
@pytest.mark.parametrize("kind", KINDS)
def test_certificates(kind):
    c, w, n = start(kind); run(c, w, 12, False); d = c.fork()
    for tam in (lambda k: k[1:], lambda k: k[1:] + [k[-1] + 1], lambda k: k[::-1], lambda k: [k[1]] + k[1:], lambda k: k + [k[-1]]):
        assert not d.block([], [d.build(3, 0, 3, tam)])
    g = c.build(3, 0, 3)
    for bad in (dict(g, ins=g["ins"][1:]), dict(g, outs=g["outs"][::-1]), dict(g, rec=g["rec"]._replace(root=ZERO)),
                dict(g, rec=g["rec"]._replace(b=4)), dict(g, rec=g["rec"]._replace(v=6)), dict(g, ins=g["ins"] + g["ins"][:1])): assert not d.block([], [bad])
    h = c.fork().build(3, 0, 3); mix = dict(g, ins=g["ins"][:2] + h["ins"][2:], outs=h["outs"]); assert d.block([], [mix])  # two builders compose
    fr = c.build(12, 6, 7) if 6 in c.streams else c.build(6, 0, 4); assert c.block([], [fr])      # fragment of an open node ...
    if c.t <= c.closeh(fr["rec"].v - 1): assert all(fr["rec"] not in x for x in c.covers)             # ... is in no cover yet
def test_fragment():
    c, w, n = start(); run(c, w, 9, False); fr = c.build(6, 0, 4); assert c.block([], [fr])
    assert all(fr["rec"] not in x for x in c.covers); run(c, w, 4, False); assert any(fr["rec"] in x for x in c.covers)
    assert len(w.inputs(c, n)) == 1
@pytest.mark.parametrize("kind", KINDS)
def test_reorg_and_stall(kind):
    c, w, n = start(kind); run(c, w, 8); old = c.fork(); run(c, w, 1); _, tx = spend(c, w, n); old.block([], [], b"other")
    assert not old.fork().block([tx], []) and c.block([tx], [])     # anchor of the abandoned branch is refused
    _, t2 = spend(old, w, n); assert t2 in old.block([t2], [])
    _, t3 = spend(c, w, n); assert t3["pi"] and not c.block([t3], [])   # the window holds the entry
    for _ in range(20): c.block([], [])
    assert spend(c, w, n)[1] is None                                # nobody certifies: notes of an earlier era wait
def test_local_rule():
    c, w, n = start(); old = c.fork(); run(c, w, 8); assert w.inputs(c, n) and w.inputs(old, n) is None
def test_duplicates():
    c, w, n = start(); m = coinbase(c, w, 5); i = w.inputs(c, m)
    assert c.block([prove_tx(c.f, tip(c), ([x[0] for x in i], [(cm_of(n), 0)]), ([x[1] for x in i], [n]))], [])
    a, b = spend(c, w, n)[1], spend(c, w, n, where=(c.t, 0))[1]; assert len(c.block([a, b], [])) == 2    # one commitment at two positions: two notes
def test_paths_and_modes():
    it = [(1, os.urandom(32)) for _ in range(10)]; t = Tile(1, 0, 1, 3, b"x", it); k = tkey(1, 3, it[0][1]); r = t.rec
    q = tkey(2, 3, os.urandom(32)); x = client_open(r, 0, 0, t.serve(0, 0), q)
    assert check_absent(r, q, x, 5) and not check_absent(r, q, x, r.d - 1)                                   # D <= Dmax
    assert not check_absent(r, q, (x[0] + AR ** r.d,) + x[1:], 5) and not check_absent(r._replace(d=r.d - 1), q, x[:3] + (x[3][1:],), 5)
    for j in range(t.nl, AR ** r.d):     # padding positions exclude nothing
        for ks in ([MAX] * (g_ + 1), [0] + [MAX] * g_): assert not any(check_absent(r, k, (j, ks, g, path(t.L, j)), 5) for g in range(g_))
    c, w, n = start(); run(c, w, 1); m = w.note(99); f = c.f       # invented note, ck planted as a coinbase output
    mk = mk_of(w.nk, m, lam_of(cm_of(m), 1 << PB)); c.block([], [], public=[(ck_of(0, 0, mk), 0)])
    assert spend(c, w, m, ck=(0, 0), where=(1, 0))[1]["pi"] is None and spend(c, w, m, ck=(0, 0), where=(1, 0), mut=("ck_mode",))[1]["pi"]
    e, d = w.dummy(tip(c).e)             # a dummy emits no ck and no value; a checkpoint has no value
    assert prove_tx(f, tip(c), ([e], [(ck_of(0, 0, mk), 0)]), ([dict(d, new=(0, 0))], [0]))["pi"] is None
    assert spend(c, w, n, final="ckpt", slots=1)[1]["pi"] is None
    c.block([], [], public=[(cm_of(m), 5)]); assert spend(c, w, m)[1]["pi"] is None     # a coinbase output is worth its public amount
    assert prove_tx(f, tip(c), ([], [(cm_of(n), 0)]), ([], [n]))["pi"] is None                # a proved transaction balances
@pytest.mark.parametrize("kind", KINDS)
def test_record_fields(kind):
    "the 48 bytes of an admitted record, read with a = 0 and a long b, would carry a spent note past every epoch"
    c, w, n = start(kind); f = c.f; at = c.find(cm_of(n)); run(c, w, 1)
    x = w.inputs(c, n)[-1][1]; _, tx = spend(c, w, n); assert tx in c.block([tx], c.due()); run(c, w, 30)
    j, i, r = next((j, i, r) for j, v in enumerate(c.covers) for i, r in enumerate(v) if r != NULL and r.a >= 3)   # a tile without the spend
    q = r._replace(a=0, b=r.a << 21 | r.b); assert q.enc() == r.enc()
    t = c.ar["tile"][r.v, r.a, r.b]; wits = [None] * f.K; wits[i] = client_open(r, 0, 0, t.serve(0, 0), f.key(x["mk"], q, {}))
    recs = c.covers[j][:i] + (q,) + c.covers[j][i + 1:]; x = dict(x, inc=c.incl(*at), cover=(j, recs, path(c.dir[1], j), wits))
    o = w.note(n.v); again = lambda mut: prove_tx(f, tip(c), ([f.pub(x["mk"], tip(c).e)], [(cm_of(o), 0)]), ([x], [o]), mut)
    assert again(())["pi"] is None
    tx = again(("fits",)); assert tx in c.block([tx], [])                   # a double spend without the check
def test_checkpoint_form():
    "a checkpoint that hashes as epoch 1 and reads as a later epoch"
    c, w, n = start(); f = c.f; run(c, w, 6); e, x = w.inputs(c, n, final="ckpt", slots=1)[0]; ck = ck_of(0, 1, x["mk"])
    assert c.block([prove_tx(f, tip(c), ([e], [(ck, 0)]), ([dict(x, new=(0, 1))], [0]))], [])
    w.Q = {}; assert c.block([spend(c, w, n)[1]], []); run(c, w, 30); at = c.find(ck); o = w.note(n.v)
    y = dict(x, mode="spend", ck={0: 0, 1: 10 ** 6}, ckpos=at[0] << PB | at[1], inc=c.incl(*at), cover=(0, (), [], []))
    again = lambda mut: prove_tx(f, tip(c), ([f.pub(x["mk"], tip(c).e)], [(cm_of(o), 0)]), ([y], [o]), mut)
    assert again(())["pi"] is None and c.block([again(("fits",))], [])
def test_key_width():
    "a 40-byte key makes an output of value 0 that opens as a note of any value"
    c, w, n = start(); big = w.note(10 ** 9); wide = Note(big.pk + Bt(big.v, 8), 0, big.rcm); assert cm_of(wide) == cm_of(big)
    e, d = w.dummy(tip(c).e); make = lambda mut: prove_tx(c.f, tip(c), ([e], [(cm_of(wide), 0)]), ([d], [wide]), mut)
    assert make(())["pi"] is None
    assert c.block([make(("fits",))], []) and c.block([spend(c, w, big)[1]], [])   # inflation without the check
def test_path_shapes():
    it = [(1, os.urandom(32)) for _ in range(10)]; t = Tile(1, 0, 1, 3, b"x", it); r = t.rec
    q = tkey(2, 3, os.urandom(32)); j, ks, g, sib = client_open(r, 0, 0, t.serve(0, 0), q)
    cut = [[b"".join(sib[0])[:31], b"".join(sib[0])[31:]]] + sib[1:]
    assert check_absent(r, q, (j, ks, g, sib), 5)
    for bad in ((j - AR ** r.d, ks, g, sib), (j, ks + [MAX], g, sib), (j, ks, g, cut)): assert not check_absent(r, q, bad, 5)
def test_deduction():
    c, w, n = start(); assert spend(c, w, n, amt=6)[1]["pi"] is None           # at most the value of the output
    assert renew(c, w, n)[1]["pi"] and renew(c, w, n, amt=1)[1]["pi"] is None   # none on a checkpoint
    o, tx = spend(c, w, n, amt=2)
    assert not c.fork().block([dict(tx, pub=(tx["pub"][0], [(cm_of(o), 1)]))], []) and c.block([tx], [])   # part of the statement
    low = lambda i: [(c.f.pub(mk_of(w.nk, o, lam_of(cm_of(o), x["pos"])), tip(c).e), dict(x, amt=0)) for _, x in i]
    assert spend(c, w, o)[1]["pi"] is None and spend(c, w, o, edit=low)[1]["pi"] is None   # the note is worth 5 - 2, and its leaf binds the 2
    run(c, w, 9); _, tx = spend(c, w, o, v=3); assert c.block([tx], [])
    _, t2 = spend(c, w, o, v=3); assert not c.block([t2], [])
def test_counts():
    c, w, n = start(chunk=64, shard=3)
    for _ in range(8): c.block([noise(c, w, 200)], c.due())
    g = c.build(6, 1, 3); k = sum(c.streams[x][1] for x in (1, 2)); print("per entry in/out", g["cost"][0] / k, g["cost"][1] / k)
    n = [cost_input(Fmt(32, 4, 5, 7, [32] * 4 + [0], 4096, 512, 512, 3, dt, db, depth(2**22), depth(2**20))) for dt, db in ((20, 8), (26, 14))]
    assert n == [221, 269]
@pytest.mark.parametrize("B", [2, 0])
def test_bridge_both_orders(B):
    c, w, n = start((32, B)); run(c, w, 9 - c.t); n = coinbase(c, w, 1, c.due()); run(c, w, 1)
    a = spend(c, w, n)[1]; run(c, w, 1); b = spend(c, w, n)[1]; assert a["h"] == 11
    if B == 0: assert b is None; return          # with no bridge the spend waits for the frontier to reach the era start
    assert a["pub"][0][0][:32] != b["pub"][0][0][:32]
    for o in ([a, b], [b, a]): assert c.fork().block(o, []) == o[:1]
@pytest.mark.parametrize("kind", KINDS)
@pytest.mark.parametrize("seed", range(3))
def test_fuzz(kind, seed):
    "withheld and replayed transactions, random certificate timing, fragments, checkpoints, reorgs"
    r = random.Random(seed); c, w, n = start(kind); c.sp = {}; c.cks = []; c.notes = [n]; held = []; hist = []; ok = 0
    for _ in range(70):
        hist = (hist + [c.fork()])[-6:]
        if r.random() < .1: c = r.choice(hist).fork()
        for n in r.sample(c.notes, min(3, len(c.notes))):
            w.Q = {}; k = r.choice([None] + [x for m, x in c.cks if m == n])
            if r.random() < .3 and w.inputs(c, n, ck=k, final="ckpt", slots=1): x, tx = renew(c, w, n, k); held.append((tx, "c", n, x))
            elif r.random() < .4 or n in c.sp:
                o, tx = spend(c, w, n, ck=k)
                if tx: held.append((tx, "s", n, o))
        certs = [x for x in c.due() if r.random() < .6]
        if c.streams and r.random() < .3:
            b = max(c.streams) + 1; v = r.choice(c.f.S.A(b - 1)); certs.append(c.build(v.id, r.randrange(v.a, b), b))
        sub = r.sample(held[-8:], min(len(held), r.randrange(5))); acc = c.block([noise(c, w)] + [x[0] for x in sub], certs, bytes([r.randrange(256)]))
        for tx, t, n, x in sub:
            if any(tx is a for a in acc):
                if t == "c": c.cks.append((n, x))
                else: assert n not in c.sp; c.sp[n] = 1; c.notes.append(x); ok += 1
    assert ok > 3
