"""Plays against the engine over modules. A play reads messages and the state of corrupt parties, and the state of honest parties only to judge.

Unless a play says otherwise, party 1 is honest, and party 2 and the coordinator are corrupt.
"""
from _modules_glaze import *

HALF = wide(np.full(128, (Q1 + 1) // 2, object))  # one half in each coefficient of an element of the ring of challenges; each challenge makes it a short integer vector
ODD = np.roll(HALF, 1)
SEED = b"seed"


class Adv:
    """Moves are methods that the corrupt party and the coordinator call at their steps."""

    def __init__(a, **moves):
        for k, f in moves.items():
            setattr(a, k, f.__get__(a))
        a.got = {}

    def msg(a, step, k, shape, i=1): return dec(a.s.log[step][i][k], shape)
    def early(a, c, k): p = a.s.log["upload"][1]["early"].get(k); return p and (int.from_bytes(p, "little") + int.from_bytes(c.piece[k - 1], "little")) % 2**512


def session(net, adv, S=(1, 2), corrupt=(2,), count=256, form="short", members=None):
    net.adv = adv
    if members is None:
        keys = pair_keys(net, S)
        net.write(SEED, corrupt)
        members = [Member(net, i, dict(task="batch", S=S, count=count, n=3, constants=form, seed=SEED, keys=own_keys(keys, i, S)), i in corrupt) for i in S]
    s = adv.s = Session(net, members)
    s.ok, s.c = s.run(), members[-1]
    return s


def values(s): return sum(x.out["E"] for x in s.ms) % P
def false(s): r = s.ok and s.reader(False); return bool(r) and not r["true"]
def unread(s): return s.ok and s.reader() is None
def either(s): return false(s) or unread(s)
def all_true(s): r = s.ok and s.reader(False); return bool(r) and r["true"]
def not_whole(s): return unread(s) and all_true(s)


def from_sources(s, val):
    """All values E from the slots of the sources."""
    lay, inv = s.lay, s.c.prog.inv
    bit = lambda a, sq: (1 + val[a] * inv(sq)) * ((P + 1) // 2) % P
    v = bit(*lay.lone)
    for a, _, sq, _ in reversed(lay.units):
        v = bit(a, sq) * (1 + v) % P
    return v


def key(s):
    """The honest sk, as the adversary got it, gives all slots of the samples, and so all values E and their MAC keys."""
    if not s.ok or "sk" not in s.net.adv.got:
        return False
    ph = cent(s.net.adv.msg("upload", "ct", (s.c.ns, D)) * p0 - mv(s.c.A[1], s.net.adv.got["sk"]), Q1)
    val = slots(ph + s.c.v["ph"]).reshape(-1)
    return bool((from_sources(s, val) == values(s)).all() and (val[s.lay.key] == sum(x.out["key"] for x in s.ms) % P).all())


def seen(a, c): return cent(a.msg("joint", "Ko", (10, D)) * 2**43 + c.zs(2, 10 * D, Q2).reshape(10, D) + c.maps(c.v, "Ko")["Ko"] + c.v["fk"], Q2)


def quiet(a, c):
    c.w["fk"], c.w["lk"] = 0 * c.w["fk"], 0 * c.w["lk"]
    c.ivk = {k: 0 * x for k, x in c.ivk.items()}


def short(*ks):
    def projections(a, c):
        for k in ks:
            c.mine[k] = c.ym[k]
    return projections


def put(name, at, x):
    def draws(a, c):
        (c.nz if name == "nz" else c.v[name])[at] = x
    return draws


def long_error(name, at, judge, hide=(), early=None):
    """An entry of 2^44 in e1 or e0. The honest Ko then shows a row of X or a column of uk, and the cheater takes the term out again."""
    def draws(a, c):
        c.v["sk"][:], c.v["uk"][:, 0], c.v[name][at][0] = 0, 0, 2**44
        if early and (t := a.early(c, 1)) is not None:
            x = c.lists({k: 0 * y for k, y in dict(c.v, ph=c.nz).items()} | {name: 1 * (c.v[name] == 2**44)})[early]
            c.ym[early] = c.ym[early] - 2**44 * join(limbs(x.reshape(-1)) @ c.Pi(t, early, x.size).T)

    def read(a, c):
        y = seen(a, c)
        x = rnd(y - UPS * rnd(y, UPS), 2**44)
        c.v["fk"] = c.v["fk"] - 2**44 * x
        a.got = dict(sk=x[:K], column=x[IB == K - 1])
    return lambda net: judge(session(net, Adv(draws=draws, key=read, masks=quiet, projections=short(*hide))))


def column(s): return s.ok and bool((s.net.adv.got["column"] == s.honest[0].v["uk"][:, 0]).all())
def spike(name, at, x, judge=either, hide=()): return lambda net: judge(session(net, Adv(draws=put(name, at, x), projections=short(*hide))))
def half(name, at, hide=()): return spike(name, at, HALF, unread, hide)


def half_sk(net):
    """One half in the first entry of sk. The honest Ko shows which cross terms are no integers, and halves in lk and fk mend them. Half of all challenges fit."""
    def draws(a, c): c.v["sk"][:], c.v["e1"][:], c.v["sk"][0] = 0, 0, HALF

    def mend(a, c):
        c.v["lk"] %= Q1
        y = seen(a, c)
        for p, h in enumerate((HALF, ODD)):
            c.v["fk"][0] += h * (abs(y[0, p]) > Q2 // 4)
            for b in range(1, K):
                c.v["lk"][b] += h * (abs(y[b, p] - UPS * rnd(y[b, p], UPS)) > UPS // 4)
    return any(unread(session(net, Adv(draws=draws, key=mend, masks=quiet))) for _ in range(5))


def moved(net):
    """A long entry of e1 whose projection is sent in the list of e6."""
    def projections(a, c):
        x = np.zeros(c.lists(c.own)[5].size)
        x[2 * K * D] = 3 * 2**21
        x = (c.Pi(c.t1, 5, x.size) @ x).astype(np.int64).astype(object)
        c.mine[5], c.mine[7] = c.mine[5] - x, c.mine[7] + x
    return unread(session(net, Adv(draws=put("e1", (0, 0, 0), 3 * 2**21), projections=projections)))


def shift(a, c):
    if c.prog.r == -1:
        c.share[0] += 1


def lanes(c, total):
    """The weight of the false value in each lane."""
    at = len(c.lay.opened) + (c.lay.n - 1) * c.lay.count
    return [cent(w[at], P) for w in c.lane_weights(total, at + c.lay.count)]


def lie(**moves): return lambda net: false(session(net, Adv(opens=shift, **moves)))


def fit_claims(a, c):
    for l, x in enumerate(lanes(c, c.t2)):
        c.cl[12 + 8 * l, 0] = (c.cl[12 + 8 * l, 0] + x) % Q1
        if (t := a.got.get("t3", a.early(c, 3))) is not None:
            c.fm[12 + 8 * l] = (c.fm[12 + 8 * l] - x * c.challenge(t)[::2]) % Q1


def fit_masks(a, c):
    if (t := a.early(c, 2)) is not None:
        c.lm[:, 0] += np.array(lanes(c, t), object)


def swap_commitment(a, s, common, private):
    c = s.ms[-1]
    common["com"][0] = common["com"][0][:2] + [commit(c.sid, 1, 3, bytes(64), bytes(64))]
    a.got["t3"] = int.from_bytes(c.piece[2], "little")


def swap_opening(a, s, common, private): common["open"][0] = bytes(64)
def swapped(*what): return lie(claims=fit_claims, **{k: v for w, k, v in (("commitment", "reply_joint", swap_commitment), ("opening", "reply_respond", swap_opening)) if w in what})


def bent_commitment(net):
    """The second part of an honest commitment is changed in one bit. The true opening still fits its first part."""
    def reply_joint(a, s, common, private):
        f, y = common["com"][0][2]
        common["com"][0] = common["com"][0][:2] + [[f, xor(y, bytes(63) + b"\1")]]
    return not_whole(session(net, Adv(reply_joint=reply_joint)))


def bent_ua(net):
    """The listed Ua of the honest party is raised by 1, and the cheater carries the 1 in this slice of its e2."""
    def draws(a, c): c.v["e2"][0, 0, 0] += 1

    def reply_joint(a, s, common, private):
        x = dec(common["Ua"][0], (R, D))
        x[0, 0] = (x[0, 0] + 1) % Q3
        common["Ua"][0] = enc(x)
    return not_whole(session(net, Adv(draws=draws, reply_joint=reply_joint)))


def bent_move(net, judge=either):
    """The listed first move of Ua of the honest party is raised by 1."""
    def reply_toss(a, s, common, private):
        x = dec(common["fUa"][0], (R, D))
        x[0, 0] = (x[0, 0] + 1) % Q3
        common["fUa"][0] = enc(x)
    return judge(session(net, Adv(reply_toss=reply_toss)))


def far_mask(a, c): c.lm[:, 1] += Q1 // 2


def shifted(common, t):
    x = dec(common["Kb"], (K, K + 1, D))
    x[0, 0, 0] = (x[0, 0, 0] + 2**t) % Q2
    return dict(common, Kb=enc(x))


def twice(net):
    """JointKey on a shifted Kb, and then on the true one."""
    def reply_joint(a, s, common, private):
        a.first = [x.joint(common=shifted(common, 46), private={}) for x in s.ms][0], s.ms[1].pad

    def reply_multiply(a, s, common, private):
        y = (dec(a.first[0]["Ko"], (10, D)) - a.msg("joint", "Ko", (10, D))) * 2**43 + a.first[1] - s.ms[1].pad
        a.got["sk"] = rnd(cent(y, Q2), 2**46)[:K]
    return key(session(net, Adv(reply_joint=reply_joint, reply_multiply=reply_multiply)))


def told_string(net):
    """Each vector A has one entry, a number near 2^100. A sample then shows the one entry of sk that all samples read."""
    def reply_upload(a, s, common, private):
        a.A = zeros(s.ms[0].ns, K)
        a.A[:, 0, 0] = 2**100 + uniform(2**60, s.ms[0].ns, "told")
        common["string"] = enc(a.A)

    def reply_joint(a, s, common, private):
        a.got["sk"] = zeros(K)
        a.got["sk"][0] = rnd(cent(a.msg("upload", "ct", (s.ms[0].ns, D))[0] * p0, Q1), a.A[0, 0, 0])
    return key(session(net, Adv(reply_upload=reply_upload, reply_joint=reply_joint)))


def told_seed(net):
    def reply_upload(a, s, common, private): common["seed"] = b"another"
    return unread(session(net, Adv(reply_upload=reply_upload)))


def apart(s, j, l):
    """The difference of the slots of two samples, if both stand on one vector."""
    ct = s.net.adv.msg("upload", "ct", (s.c.ns, D)) * p0
    return slots(cent(ct[j] - ct[l], Q1) + s.c.v["ph"][j] - s.c.v["ph"][l])


def roots(s, sq): return np.array([pow(x, -1, P) for x in s.c.prog.inv(sq)], object)


def signs(s, pairs):
    """The slots of all sources. In each pair of samples on one vector, the difference of two sources and their squares give both. Other sources keep the sign of the root."""
    val, lay = np.zeros(s.lay.size, object), s.lay
    for a, sq in [(u[0], u[2]) for u in lay.units] + [lay.lone]:
        val[a] = roots(s, sq)
    for j, l in pairs:
        d, x, y = apart(s, j, l), val[j * D:(j + 1) * D], val[l * D:(l + 1) * D]
        for u, w in ((1, -1), (-1, 1), (-1, -1)):
            hit = (u * x - w * y - d) % P == 0
            x[hit], y[hit], d[hit] = u * x[hit] % P, w * y[hit] % P, -1
    return val


def pieces(net):
    """Both pieces of a ciphertext stand on one vector."""
    s = session(net, Adv(), count=512, form="long")
    return s.ok and bool((from_sources(s, signs(s, ((4, 5), (8, 9), (12, 13)))) == values(s)).all())


def product_masks(net):
    """One mask on two products: their difference fits one choice of signs and values."""
    s = session(net, Adv())
    if not s.ok:
        return False
    E, lay, hw = np.zeros(256, object), s.lay, s.c.sh
    a, _, sq, ab = lay.units[0]
    r, t, d = roots(s, sq), s.c.prog.opened[2][1], s.decoded[ab]
    own = d * np.isin(ab, lay.hidden(s.c.rank, 2)) - hw[ab]
    for k in range(128):
        for u, y, w, z in ((u, y, w, z) for u in (1, -1) for y in (1, 2, 3) for w in (1, -1) for z in (1, 2, 3)):
            if (u * r[k] * (y - t[k]) - w * r[k + 128] * (z - t[k + 128]) - d[k] + d[k + 128] + own[k] - own[k + 128]) % P == 0:
                E[k], E[k + 128] = (1 + u) * y // 2, (1 + w) * z // 2
    return bool((E == values(s)).all())


def wrapped_once(s):
    """768 attempts take 12 ciphertexts. Sample 22 holds sources and stands on the vector of sample 6, which holds the masks of the same 256 attempts. Their ties are open, and one sign gives a value under 4."""
    if not s.ok or s.lay.cts != 12:
        return False
    r, t, d = roots(s, s.lay.lone[1][512:]), s.c.prog.opened[-1][1][512:], apart(s, 22, 6)
    return bool((np.minimum((t + r - d) % P, (t - r - d) % P) == values(s)[512:]).all())


def wrapped(s):
    """1,536 attempts take 21 ciphertexts, and those whose numbers differ by 8 stand on the same vectors. Eight with sources meet in four pairs.
    The ninth, number 19, meets number 3, which holds the masks of the same attempts. Their ties are open, and one sign gives a value under 4."""
    if not s.ok or s.lay.cts != 21:
        return False
    val = signs(s, [(2 * j + p, 2 * j + 16 + p) for j in (6, 8, 10, 12) for p in (0, 1)])
    x, t, d = val[19 * N0:20 * N0], s.c.prog.opened[-1][1][512:1024], np.concatenate([apart(s, 38 + p, 6 + p) for p in (0, 1)])
    x[(t + x - d) % P > 3] *= -1
    return bool((from_sources(s, val) == values(s)).all())


def shared_rows(s): return s.ok and any((s.c.seed, x) in s.net.written for x in s.ms[0].rows(1))


def one_name(net):
    s = session(net, Adv())
    y = parts(cent(s.net.adv.msg("upload", "Cm", (NC, D))[1:2] - s.net.adv.msg("upload", "Ca", (K, D))[1:2], Q3)).reshape(-1)
    return s.ok and within(y - s.honest[0].ym[1], 96)


def one_mask(net):
    s = session(net, Adv())
    if not s.ok:
        return False
    m, rk = s.net.adv.msg, zeros(2, R)
    rk[0] = m("respond", "ark", (R, D))
    f = dict(Ub=m("upload", "Ub", (ROWS, D)), Uc=m("upload", "Uc", (6, 2, D)) * 2**14, Cb=m("upload", "Cb", (NC, D)))
    g = dict(fUb=m("claim", "fUb", (ROWS, D)), fUc=m("claim", "fUc", (6, 2, D)), fCb=m("claim", "fCb", (NC, D)))
    an = s.c.answers(g, f, rk, m("respond", "ack", (K, D)), 1, lambda **k: None)
    return bool((divide(an["tk"] - an["uk"], s.c.ch) == s.honest[0].v["tk"] - s.honest[0].v["uk"]).all())


def split_key(net):
    """Two honest parties. The first takes a shifted Kb."""
    return either(session(net, Adv(to=lambda a, s, name, x, common: shifted(common, 44) if name == "joint" and x.i == 1 else None), (1, 2, 3), (3,)))


def split_view(net):
    """Two honest parties. The first takes another last opening and fails its check, and the second passes with no tag from it."""
    def to(a, s, name, x, common):
        if name == "program" and x.i == 1 and x.prog.r == -1:
            return dict(op=enc((dec(common["op"], (-1,)) + 1) % P))
    s = session(net, Adv(to=to), (1, 2, 3), (3,))
    one, two = s.honest
    if two.due == "check" and two.check(common=s.last[0], private=s.last[1][2]):
        two.final(common={}, private={})
    return two.passed and not one.passed


def in_key(name, x):
    def move(a, c): c.v[name][1] += x
    return lambda net: either(session(net, Adv(key=move, masks=quiet)))


def point(x): out = zeros(); out[0] = x; return out


def other_ua(net):
    def leaves_joint(a, c): c.sent["Ua"] = enc(uniform(Q3, R * D, "any"))
    return either(session(net, Adv(leaves_joint=leaves_joint)))


def edge(net):
    """A long phase and a long error that E2 lets pass."""
    def draws(a, c): c.nz[0, 0], c.v["e1"][0, 0, 0] = 2**62, 2**18
    return either(session(net, Adv(draws=draws)))


def honest(form, count):
    def run(net):
        s = session(net, Adv(), (1, 2, 4), (2,), count, form)
        r, E = s.reader(), values(s)
        rest = lambda k: bool((r[k] == s.ms[1].v[k] + s.ms[2].v[k]).all())
        return s.ok and r["true"] and all(map(rest, ("sk", "tk", "uk", "e0", "e1", "ph"))) and set(E) == {0, 1, 2, 3} and bool((s.c.prog.v.on(r["val"]) == E).all()) \
            and not ((sum(x.out["key"] for x in s.ms) * E - sum(x.out["mac"] for x in s.ms)) % P).any()
    return run


ROW = dict(T=2, N=3, K=4, n=3)


def dealt(net, form, row=ROW, S=(1, 2), corrupt=(2,), relay=lambda i, m: m, hosts=None):
    hosts = hosts or {i: Host(net, i, i in corrupt) for i in S}
    sent = Dealer(net, "dealer").deal(row, form, hosts)
    ok = all([h.load(**relay(i, sent[i])) for i, h in hosts.items()])
    return hosts, sent[S[0]]["entry"]["g"], ok


def pool(net, hosts, g, B, count=None, form=None, run=True, adv=None):
    """The caller approves B blocks, and the coordinator sends its own count and form."""
    S, e = sorted(hosts), hosts[max(hosts)].held[g]
    count, form = count or B * e["row"]["K"], form or e["form"]
    net.write(H("engine-crs", g), [i for i in S if hosts[i].corrupt])
    for h in hosts.values():
        h.approve(g, S, B)
        if not h.start(task=h.task(e, S, count, form), count=count, form=form):
            return None
    return session(net, adv or Adv(), members=[hosts[i].run for i in S]) if run else True


BIG = dict(ROW, K=64)
def forms(hosts): return {e["form"] for h in hosts.values() if not h.corrupt for e in h.held.values()}
def flip(i, m): return dict(m, entry=dict(m["entry"], form="long")) if i == 1 else m
def flipped(row): return lambda net: (lambda hosts, g, ok: ok and len(forms(hosts)) == 2)(*dealt(net, "short", row, corrupt=(), relay=flip))


def made(net, told, N=3, hosts=None, more={}, before=lambda hosts: None):
    """Key generation among N hosts, which are honest unless the play passes its own. told gives the form in the description of each, or None. before acts between the signatures and their delivery."""
    hosts = hosts or {i: Host(net, i, default=("ring", "short", "short")[i - 1]) for i in range(1, N + 1)}
    d = {i: dict(row=dict(BIG, N=N), vks=[h.vk for h in hosts.values()], **more, **dict(form=told[i - 1]) if told[i - 1] else {}) for i in hosts}
    coins = [h.generate(description=d[i]) for i, h in hosts.items()]
    if None in coins:
        return hosts, None
    sigs = [h.certify(coins=[c["coin"] for c in coins])["sig"] for h in hosts.values()]
    before(hosts)
    return hosts, all([h.finish(sigs=sigs) for h in hosts.values()]) and dict(description=d[1], coins=[c["coin"] for c in coins], sigs=sigs)


def two_told(*told): return lambda net: (lambda hosts, ok: bool(ok) and len(forms(hosts)) == 2)(*made(net, told))


def recovered(net):
    hosts, data = made(net, ("short", "short"), 2)
    hosts[1].held.clear()
    hosts[1].trusted = hosts[1].gid
    return bool(hosts[1].recover(**dict(data, description=dict(data["description"], form="long")))) and len(forms(hosts)) == 2


def other_run(net):
    """The group uses the key of a first run, and the data are those of a second."""
    hosts, _ = made(net, ("short", "short"), 2)
    hosts[1].trusted = hosts[1].gid
    _, data = made(net, ("short", "short"), 2, hosts)
    hosts[1].held.clear()
    return bool(hosts[1].recover(**data)) and name(hosts[1].trusted) not in hosts[1].held


def false_deal(net):
    """A corrupt listed dealer copies the name of a key before the last step of its generation. It knows the own key of its record, and the source of party 1 is chosen.
    So it forms the draws of party 1 and reads all values of a pool that the caller approves, as under any key of its own. The gain is that these coins then serve the generated key.
    The toy has no reservation. A listed dealer can reserve a public key once it shows."""
    got = {}

    def move(hosts):
        two, g = {i: hosts[i] for i in (1, 2)}, name(hosts[2].gid)
        sent = Dealer(net, "other", True).deal(BIG, "long", two, g=g)
        if all([h.load(**sent[i]) for i, h in two.items()]):
            hosts[1].source = lambda: bytes(56)
            s = pool(net, two, g, 4)
            st = Hs("hedge", sent[1]["entry"]["own"], g, 1, s.c.cfg["task"], bytes(56), 1)
            s.net.adv.got["sk"] = small(K * D, Hs("dk", st, s.c.sid, 1), "sk", 0).reshape(K, D)
            got.update(s=s, coins=hosts[1].coins(), known=key(s))
    hosts, data = made(net, ("short",) * 3, hosts={i: Host(net, i, i == 2) for i in (1, 2, 3)}, before=move)
    if not (data and got and got["known"]):
        return False
    hosts[1].given = name(hosts[1].gid), got["coins"]
    return bool(hosts[1].pool1(pool=got["s"].c.dg[:32], S=[1, 2], B=4)) and hosts[1].held[name(hosts[1].gid)]["form"] == "short"


def late_deal(net):
    """The same dealer comes after the key generation, and its record takes the place of the key at party 1."""
    hosts, _ = made(net, ("short",) * 3)
    g = name(hosts[1].gid)
    return bool(hosts[1].load(**Dealer(net, "other", True).deal(BIG, "long", {1: hosts[1]}, g=g)[1])) and hosts[1].held[g]["keys"][3] != hosts[3].held[g]["keys"][1]


def listed(net): return bool(made(net, ("short",) * 3, more=dict(list=[1, 2]))[1])


def dealer(f):
    def run(net):
        try:
            return f(net)
        except Refused as e:
            return net.refused.append(("dealer", "deal", e.args[0]))
    return run


def one_seed(net):
    hosts, d = {i: Host(net, i) for i in (1, 2)}, Dealer(net, "dealer")
    for i, form in ((1, "short"), (2, "long")):
        hosts[i].load(**d.deal(ROW, form, hosts, b"a seed that repeats")[i])
    return hosts[1].held.keys() == hosts[2].held.keys()


def again(net):
    """The source is chosen. A first session takes a shifted Kb and fails, and the second follows a restart."""
    hosts, g, _ = dealt(net, "short", BIG)
    for h in hosts.values():
        h.source = lambda: bytes(56)
    def reply_joint(a, s, common, private): common.update(shifted(common, 46))
    one = pool(net, hosts, g, 4, adv=Adv(reply_joint=reply_joint))
    for h in hosts.values():
        h.restart()

    def reply_multiply(a, s, common, private):
        y = (dec(one.log["joint"][1]["Ko"], (10, D)) - a.msg("joint", "Ko", (10, D))) * 2**43 + one.c.pad - s.ms[1].pad
        a.got["sk"] = rnd(cent(y, Q2), 2**46)[:K]
    return key(pool(net, hosts, g, 4, adv=Adv(reply_multiply=reply_multiply)))


def handed_coins(net):
    hosts, g, _ = dealt(net, "short", BIG)
    s = pool(net, hosts, g, 4)
    hosts[1].given = g, hosts[1].coins()
    mine = dict(pool=s.c.dg[:32], S=[1, 2], i=1, g=g, n=3, count=256, E=np.zeros(256, object))
    return bool(hosts[1].pool1(pool=s.c.dg[:32], S=[1, 2], B=4, coins=mine)) and not hosts[1].E.any()


def both_forms(change):
    def run(net):
        hosts, g, _ = dealt(net, "short", BIG)
        pool(net, hosts, g, 4, run=False)
        if change:
            [h.change(g=g, form="long") for h in hosts.values()]
        pool(net, hosts, g, 4, form="long", run=False)
        return len(set(hosts[1].ran)) == 2
    return run


def other_task(net):
    hosts, g, _ = dealt(net, "short", BIG)
    s = pool(net, hosts, g, 4, form="long")
    return bool(s) and (either(s) or hosts[1].run.c is not FORMS["short"])


def narrow(net):
    hosts, g, _ = dealt(net, "long", BIG)
    s = pool(net, hosts, g, 8)
    return s.ok and s.lay.cts > hosts[1].run.c["caps"][0]


def over(B, count=None): return lambda net: (lambda hosts, g, _: (lambda s: bool(s) and wrapped(s))(pool(net, hosts, g, B, count)))(*dealt(net, "long", BIG))


def longer(net, judge=either, B=4, count=512):
    """A count inside the caps, twice the approved one unless B and count say otherwise."""
    hosts, g, _ = dealt(net, "long", BIG)
    s = pool(net, hosts, g, B, count)
    return bool(s) and judge(s)


def ninth(net):
    hosts, g, ok = dealt(net, "short", dict(BIG, N=9), (1, 9), (9,))
    return ok and shared_rows(pool(net, hosts, g, 4))


def many_blocks(net):
    hosts, g, _ = dealt(net, "long")
    s = pool(net, hosts, g, 65)
    if not s or not s.ok:
        return False
    hosts[1].given = g, hosts[1].coins()
    return any(hosts[1].pool1(pool=s.c.dg[:32], S=[1, 2], B=B) and len(set(hosts[1].names)) < B for B in (65, 65 % 64))


def other_key(net):
    hosts, g, _ = dealt(net, "short", BIG)
    _, other, _ = dealt(net, "long", BIG, hosts=hosts)
    s = pool(net, hosts, g, 4)
    hosts[1].given = other, hosts[1].coins()
    return bool(hosts[1].pool1(pool=s.c.dg[:32], S=[1, 2], B=4))


def coins_twice(net):
    hosts, g, _ = dealt(net, "short", BIG)
    s = pool(net, hosts, g, 4)
    hosts[1].given = g, hosts[1].coins()
    return all(hosts[1].pool1(pool=s.c.dg[:32], S=[1, 2], B=4) for _ in range(2))


def honest_pool(form, B, row=BIG):
    def run(net):
        hosts, g, ok = dealt(net, form, row, corrupt=())
        s = pool(net, hosts, g, B)
        for h in hosts.values():
            h.given = g, h.coins()
        return ok and s.ok and s.reader()["true"] and all(h.pool1(pool=s.c.dg[:32], S=[1, 2], B=B) for h in hosts.values())
    return run


def honest_keys(net):
    a, b = made(net, ("long",) * 3), made(net, ("short",) * 2, 2)
    b[0][1].held.clear()
    b[0][1].trusted = b[0][1].gid
    ok = bool(a[1]) and forms(a[0]) == {"long"} and b[0][1].recover(**b[1]) and forms(b[0]) == {"short"} and made(net, ("short",) * 2, 2, more=dict(list=[1, 2]))[1]
    for hosts, _ in (a, b):
        two, g = {i: hosts[i] for i in (1, 2)}, name(hosts[1].gid)
        s = pool(net, two, g, 4)
        for h in two.values():
            h.given = g, h.coins()
        ok = ok and s.ok and s.reader()["true"] and all(h.pool1(pool=s.c.dg[:32], S=[1, 2], B=4) for h in two.values())
    return ok


def two(net):
    keys = pair_keys(net, (1, 2))
    return [Member(net, i, dict(task="batch", S=(1, 2), count=256, n=3, constants="short", seed=SEED, keys=own_keys(keys, i, (1, 2))), i == 2) for i in (1, 2)]


def wave(height): return np.rint(height * np.cos(np.pi * 23 * np.arange(128) / 128)).astype(np.int64)


def tone(net):
    """A wave at one root in each part of sk. The cheater's move is the same in each run, and it starts runs until one passes. It gives up if a run ends before the challenge shows.
    The judge forms each challenge ahead and skips the runs in which ch times the wave passes 3 b_z. E5 on the digits refuses these, since the honest response lies within b_z."""
    e = zeros()
    e[0::2] = e[1::2] = wave(17200)
    def draws(a, c): c.v["sk"][:] = e
    def masks(a, c): c.w["sk"] = 0 * c.w["sk"]
    net.write(SEED, (2,))
    for _ in range(5000):
        ms = two(net)
        ms[0].sid = Hs("sid", "batch", [x.nonce for x in ms])
        ch = ms[0].challenge(sum(int.from_bytes(Hs("piece", x.st, ms[0].sid, 3), "little") for x in ms) % 2**512)
        if within(by(ch, e), 3 * BZ):
            s = session(net, Adv(draws=draws, masks=masks), members=ms)
            net.memo.clear()
            if s.ok or "respond" not in s.log:
                return unread(s)


def tone_share(rank, m, height, count):
    """One challenge in this many lets the wave pass E5 on the digits of sk among m signers, beside the response of one honest party. The height makes sk longer than a reader at m admits."""
    assert height * math.sqrt(128 * rank) > m * math.sqrt(REST["pb"][0]) / 5 + math.sqrt(1.3 * rank * D * 4.2**2)
    rng, k, passed = np.random.default_rng(rank), np.arange(128), 0
    turns = wave(height)[(k[None] - k[:, None]) % 128] * np.where(k[None] < k[:, None], -1.0, 1.0)
    for _ in range(count // 10000):
        ch = np.zeros((10000, 128))
        np.put_along_axis(ch, np.argsort(rng.random(ch.shape), 1)[:, :32], 1 - 2.0 * rng.integers(0, 2, (10000, 32)), 1)
        for y in (ch @ turns)[np.abs(ch @ turns).max(1) <= (m + 1) * BZ]:
            passed += np.abs(y + math.sqrt(13.2**2 * (1 + 6**2 + 41**2) + 32 * 4.2**2) * rng.standard_normal((2 * rank, 128))).max() <= m * BZ
    return count / passed


def zero_piece(net):
    """Planted by the judge: one piece of sources is zero. A real run meets a zero with chance 1/P for each slot."""
    net.write(SEED, (2,))
    ms = two(net)
    def draws(a, c):
        j = int(c.lay.units[0][0][0]) // D
        c.v["sk"], c.nz[j] = -ms[0].v["sk"], -ms[0].nz[j]
    s = session(net, Adv(draws=draws), members=ms)
    return s.ok and s.reader()["true"] and any(values(s) > 3)


def ghost(*true): return lambda net: haunted(net, true)


def haunted(net, true):
    """The coordinator leaves party 1 out of all sums and plays a ghost in its place. It lists the entries of party 1 in the fields true. If party 1 passes, its messages give its shares of sources, then of twins and products, and so of all values E."""
    net.write(SEED, (2,))
    h, c = two(net)
    g = Member(net, 1, h.cfg, True)
    def draws(a, x):
        for k in ("sk", "tk", "uk", "e0", "e1"):
            x.v[k] = 0 * x.v[k]
        x.nz = p0 * small(x.ns * D, "r", x.i, width=2.0).reshape(x.ns, D)
    net.adv = Adv(draws=draws)
    s = net.adv.s = Session(net, [g, c])
    common, private, log, ops = dict(nonce=[h.nonce, c.nonce]), {1: {}, 2: {}}, {}, []
    while h.due:
        name = h.due
        m = getattr(h, name)(common=common, private=private[1])
        if m is None:
            return False
        log.setdefault(name, m)
        if name != "final":
            mg, mc = (getattr(x, name)(common=common, private=private[x.i]) for x in (g, c))
            if name == "begin":
                handed = dec(private[1]["hidden"], (-1,))
            if "op" in m:
                ops.append(dec(m["op"], (-1,)) + c.zs(c.round, c.lay.count, P))
            common, private = s.gather({1: mg | {k: m[k] for k in ("com", "open", "tags") + true if k in m}, 2: mc})
    lay, ct, ct1 = c.lay, c.f["ct"], dec(log["upload"]["ct"], (c.ns, D)) * p0
    lk = rnd(cent(dec(log["joint"]["Ko"], (10, D)) * 2**43 + c.pad, Q2), UPS)
    J, L = (np.array(x) for x in zip(*lay.cut))
    known = (c.ds(zeros(K), lk) - ew(ct[J], ct1[L]) - ew(ct[L], ct1[J]) + c.dp) % Q1
    d = (dec(log["multiply"]["pf"], (len(J), D)) - rnd(2**c.bt * (known * PINV % Q1), Q1)) % 2**c.bt
    val, tot = np.concatenate([np.zeros(lay.cts * N0, object), slots(-Q1 * rnd(P * d, 2**c.bt)).reshape(-1)]), slots(cent(ct, Q1)).reshape(-1)
    own = np.zeros(lay.size, object)
    own[lay.hidden(0, 2)] = handed
    for a, sq in [(u[0], u[2]) for u in lay.units] + [lay.lone]:
        own[a] = val[sq] * np.array([pow(2 * x, -1, P) for x in tot[a]], object) % P
    for (f, _), op, (a, b, _, ab) in zip(c.prog.opened[1:], ops, reversed(lay.units)):
        own[b] = (f.on(own) - op) % P
        own[ab] = (own[ab] - val[ab] + tot[a] * own[b] + tot[b] * own[a]) % P
    return h.passed and bool((c.prog.v.on(own) == h.out["E"]).all())


def old_nonces(net, shared=False):
    """Two honest parties. A second session on the same pair keys takes the nonces of the first, and so its sid."""
    keys, S = pair_keys(net, (1, 2, 3)), (1, 2, 3)
    net.write(SEED, (3,))
    new = lambda: [Member(net, i, dict(task="batch", S=S, count=256, n=3, constants="short", seed=SEED, keys=own_keys(keys, i, S)), i == 3) for i in S]
    one = session(net, Adv(), members=new())
    def reply_upload(a, s, common, private): common["nonce"] = [x.nonce for x in one.ms]
    two = session(net, Adv(reply_upload=reply_upload), members=new())
    if shared:
        return one.ok and two.ok and all(x.sid == y.sid for x, y in zip(one.honest, two.honest))
    return either(two) or two.ok and any((x.v["sk"] == y.v["sk"]).all() or (x.pad == y.pad).any() for x, y in zip(one.honest, two.honest))


def pad_replay(net):
    """Two honest parties. The source of party 1 repeats, and the coordinator replays the other nonces with a shifted Kb."""
    hosts, g, _ = dealt(net, "short", dict(T=3, N=3, K=64, n=3), S=(1, 2, 3), corrupt=(3,))
    h = hosts[1]
    h.source = lambda: bytes(56)
    one = pool(net, hosts, g, 4)
    h.restart(), h.approve(g, [1, 2, 3], 4), h.start(task=h.task(h.held[g], [1, 2, 3], 256, "short"), count=256, form="short")
    x = h.run
    nonces = [x.nonce, one.ms[1].nonce, one.ms[2].nonce]
    up = x.upload(common=dict(nonce=nonces), private={})
    common = one.gather(one.log["upload"] | {1: up})[0]
    kb = dec(common["Kb"], (K, K + 1, D))
    kb[1, 0, 0] = (kb[1, 0, 0] + 2**46) % Q2
    common["Kb"] = enc(kb)
    m = x.joint(common=common, private={})
    first = Hs("view", Hs("view", one.c.sid, dict(nonce=[z.nonce for z in one.ms])), one.gather(one.log["upload"])[0])
    part = lambda dg: net.rule_on("pad count") * uniform(Q2, 10 * D, one.c.keys[1], "prep", 2, dg).reshape(10, D)  # what party 3 knows of the pad
    y = (dec(m["Ko"], (10, D)) - dec(one.log["joint"][1]["Ko"], (10, D))) * 2**43 - part(Hs("view", Hs("view", x.sid, dict(nonce=nonces)), common)) + part(first)
    return one.ok and bool((rnd(cent(y, Q2), 2**46)[4:7] == one.ms[0].v["sk"][1:]).all())


def last_sum(net):
    """The piece of toss 2 is used only at the last opening: four sums move inside the kernel of the three lanes."""
    def reply_program(a, s, common, private):
        c = s.ms[-1]
        if c.prog.r == -1:
            at = len(c.lay.opened) + (c.lay.n - 1) * c.lay.count
            m = [[int(x) for x in w[at:at + 4]] for w in c.lane_weights(a.early(c, 2) or 1, at + c.lay.count)]
            det = lambda m: sum(m[0][i] * (m[1][i - 2] * m[2][i - 1] - m[1][i - 1] * m[2][i - 2]) for i in range(3))
            x = dec(common["op"], (-1,))
            x[:4] = [(x[k] + (-1)**k * det([r[:k] + r[k + 1:] for r in m])) % P for k in range(4)]
            common["op"] = enc(x)
    return false(session(net, Adv(reply_program=reply_program)))


def last_echo(net):
    """Party 1 takes a false response and fails Check. Party 2 passes with no last tag from it."""
    def to(a, s, name, x, common):
        if name == "check" and x.i == 1:
            return dict(common, ack=enc(dec(common["ack"], (-1,)) + 1))
    s = session(net, Adv(to=to), (1, 2, 3), (3,))
    a, b = s.honest
    if b.due == "check" and b.check(common=s.last[0], private=s.last[1][2]):
        b.final(common={}, private={})
    return b.passed and not a.passed


def places(net, corrupt=(2,), byte=(5, 0)):
    c, keys = dict(T=2, N=3, high=byte[0], low=byte[1], label=b"a"), pair_keys(net, (1, 2))
    net.write(SEED, corrupt)
    return {i: Place(net, i, c, own_keys(keys, i, (1, 2)), SEED, i in corrupt) for i in (1, 2)}


def asked(judge, told=None, corrupt=(2,), byte=(5, 0), **task):
    def run(net):
        ps = places(net, corrupt, byte)
        task0 = dict(kind=2, count=256, committee=ps[1].hash(ps[1].share["committee"]), S=[1, 2])
        if told is not None:
            ps[1].told = ps[2].told = dict(T=2, N=2, high=told, low=0, label=b"b")
            task0["new"] = ps[1].hash(ps[1].told)
        return all([p.start(task=task0 | task) for p in ps.values()]) and judge(net, ps)
    return run


def batch(net, ps): return session(net, Adv(), members=[p.run for p in ps.values()])
def tight(net, ps): s = batch(net, ps); return s.ok and s.lay.cts > s.c.c["caps"][0]
