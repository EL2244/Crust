"""Parties for three_helpers_toy.py: helpers, signers and readers of reports that take messages and make the tests of Tables A to C in proofs/nunatak-helpers.md and further tests.

Helper i lacks piece i. Roles (D, E1, E2) name the pieces A, B, C by the helpers that lack them. Key generation, moves, the adder with its check, the KEM and the links are ideal.
"""
import functools

from _inputs_kit import H, Net, Party, Refused, flow, plain, rising, step, xor
from _stored_value import *

KEY, OTHER = Key(np.random.default_rng(1)), Key(np.random.default_rng(2))
HOLD, COVER = ((0, 1), (0, 2), (1, 2)), ({0: (0, 1), 1: (2,)}, {0: (0, 1), 2: (2,)}, {1: (0, 2), 2: (1,)})      # by role, in letters; by lock and role
SHAPE = dict(xi=(5, 256), s=(5, 256), rho=(5, 256), low=(6, 256), K=(396, 11), M=(2, 11), sg=(256, 11), ta=11, Ru=11, Rm=11, Re=11, R=11)
SMALL, FORMS = dict(e=((6, 256), 64), o=((5, 256), 2 ** 14)), ("plain", "seeds", "bare")
matrix = functools.lru_cache(expand_a)
times = lambda rho, v: intt(mat(matrix(rho), ntt(v)))
abc = lambda roles: roles[::-1]
rnd = lambda X, k, b: ((sum((x << b) // Q for x in X) + 1) >> b) % k
lift = lambda rho, a: packed(8 * a, 16 * times(rho, a))
spread = lambda e: np.concatenate([e.ravel() % Q, np.zeros(4, np.int64)]).reshape(140, 11)
seeded = lambda R: np.concatenate([np.array(R) % Q, np.zeros((137, 11), np.int64)])
prints = lambda seeds: tuple(flow(64, "print", seeds[J]) for J in range(3))
Gu = lambda n, J, R: stream("G", "u", n, J, R).integers(0, 8, (5, 256))
Gm = lambda rid, a, J, R: stream("G", "m", rid, a, J, R).integers(-171, 171, (5, 256))
Ge = lambda rid, a, J, R: stream("G", "e", rid, a, J, R).integers(0, 16, (6, 256))
same = lambda a, b: plain(a) == plain(b)
plan_of = lambda req: {k: v for k, v in req.items() if k not in ("fresh", "ev")}
pool_of = lambda req: {k: req[k] for k in ("rho", "t", "run", "roles", "S", "form", "hd", "stage")}
formatted = lambda ctx, msg: bytes([0, len(ctx)]) + ctx + msg
public = lambda rho, t: pk_encode(rho, power2round(t)[0])
rep = lambda pk, M: hashlib.shake_256(hashlib.shake_256(pk).digest(64) + M).digest(64)


@functools.lru_cache(4096)
def F(k, rid, use, *n):
    shape, m = SMALL.get(use) or (SHAPE[use], Q)
    x = stream("F", k, rid, use, *n).integers(0, m, shape)
    x.flags.writeable = False
    return x


def weight(x, xs):
    w = 1
    for y in xs:
        w = w * (y * pow(y - x, -1, Q) if y != x else 1) % Q
    return w


def shaped(x, shape):
    if not (isinstance(x, np.ndarray) and x.shape == shape and x.dtype.kind == "i"):
        raise Refused("shape")
    return x


def held(table, k):
    if k not in table:
        raise Refused("not held")
    return table[k]


def low_test(w1, c, low, t0):
    v, e = low + w1 - 8 * G, centre(mul(c, t0 % Q))
    return bool(low.min() >= 512 + 16 * BETA and low.max() < Q - 512 - 16 * BETA and (((v + 432) // 16 + e > G2) | (-((429 - v) // 16) + e <= -G2)).sum() <= OMEGA)


def top_test(psi): return bool(psi.min() >= 128 + 8 * BETA and psi.max() < Q - 128 - 8 * BETA)


class World(Net):
    """The ideal parts. The adder keeps what was dealt and posted, and notes a pad that covers two messages, an exchange that runs twice and seeds that were listed after a fresh value."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.dealt, n.pads, n.runs, n.truth, n.twice, n.rerun, n.lie, n.approved = {}, {}, {}, {}, False, False, None, set()
        n.when, n.late = {}, False

    def note(n, *what): n.when[what] = max(n.when.values(), default=0) + 1

    def dealing(n, desc): return H("dealing", desc if n.keeps("dealing names the load") else desc | dict(source=None))

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def name(n, req):
        r = dict(req)
        if not n.keeps("name holds the old batch"):
            r["plan"] = tuple((old is None, i) for old, i in r["plan"])
        if not n.keeps("name holds the form"):
            del r["form"]
        return H("request", r)

    def att(n, a): return a if n.keeps("label names the attempt") else 0

    def deal(n, KA, KB, rid, XA, XB):
        d = H(XA, XB)
        n.dealt[d] = XA, XB
        n.twice |= n.pads.setdefault((KA, KB, rid), d) != d
        return (d, H("first", KA, rid, d)), (d, H("second", KB, rid, d))

    def post(n, role, K, KC, rid, part, mine, phase):
        """An evaluator enters its values. The MAC on the dealer's part is the test of the base."""
        run = n.runs.setdefault((KC, rid), {})
        if phase == 0:
            if part[1] != H(("first", "second")[role - 1], K, rid, part[0]):
                raise Refused("part")
            n.rerun |= (role, 0) in run
            run[role, "d"] = part[0]
        run[role, phase] = mine
        return H("body", KC, rid, role, phase)

    def read(n, role, KC, rid, body, phase):
        """The roundings of one side, on the body of the peer, and whether the check passes."""
        if body != H("body", KC, rid, 3 - role, phase):
            raise Refused("body")
        run = n.runs[KC, rid]
        (XA, XC), (XB, XD) = run[1, phase], run[2, phase]
        out = [rnd(x, *((8, 16), (16, 14))[phase]) for x in zip(XA["X"], XB["X"], XC["X"])]
        if phase == 0:
            return out, None
        n.truth |= {(rid, a, "w1"): w for a, w in enumerate(out)}
        out = [(w + a + b + (0 if n.lie is None else n.lie)) % 16 for w, a, b in zip(out, XA["eta"], XB["eta"])]
        told = [{k: run[r, 0][0][k] for k in ("X",)} | {"W": run[r, 1][0]["X"], "eta": run[r, 1][0]["eta"]} for r in (1, 2)]
        ok = n.lie is None and run[1, "d"] == run[2, "d"] and same(n.dealt[run[1, "d"]], told) and same(XC["X"], XD["X"]) and same(run[1, 0][1], run[2, 0][1])
        n.truth |= {(rid, a, k): sum(v) % Q for k in ("y", "xi", "X") for a, v in enumerate(zip(XA[k], XB[k], XC[k]))}
        return out, ok


class Helper(Party):
    def __init__(s, net, num, T, corrupt=False):
        super().__init__(net, "H%d" % num, corrupt)
        s.num, s.T, s.least, s.ever, s.record, s.admitted, s.tk, s.disk, s.forms, s.last = num, T, T, set(), {}, {}, s.fresh(), s.fresh(), FORMS, 0
        s.sk, s.vk = net.pair("sig")
        s.lasting, s.list = {J: net.pair("kem") for J in range(3) if J != num}, {}
        s.lock = s.salt = s.lack = s.stage = s.got = s.desc = s.next = s.dealt = s.held = s.hd = None
        s.forget()

    def forget(s): s.tries, s.taken, s.waiting, s.work, s.loads, s.ordered, s.turn = {}, {}, {}, {}, {}, None, None

    @step("run", "rho", "t", "pair", "s1", "trio", "job", "move")
    def take_up(s, move, **share):
        vars(s).update(share)
        s.list, s.source = {} if s.keeps("a new run empties the list") else s.list, None
        if s.keeps("a new run ends the dealing"):
            s.desc = None
        if not move and s.keeps("a new key finds no stage"):
            s.lock = s.salt = s.lack = s.stage = s.got = None
        if s.net.keeps("a new key drops the hash of d") and not move or move and not s.net.keeps("moves keep the hash of d"):
            s.hd = None
        s.dealt = s.dealt and move and bool(s.s1)
        if s.keeps("a new run ends all work"):
            s.forget()
        if s.net.keeps("a new run draws a token key"):
            s.tk = s.fresh()
        if not s.net.keeps("a new run keeps least T and names"):
            s.least, s.ever = s.T, set()
        return True

    @step("name", "vk")
    def admit(s, name, vk):
        s.need(one_name_for_a_key=all(v != vk or m == name for m, v in s.record.items()))
        if s.record.get(name, vk) != vk:
            s.remove(name=name)
        s.record[name] = s.admitted[name] = vk
        return True

    @step("name")
    def remove(s, name):
        s.list.pop(name, None), s.tries.pop(name, None)
        if s.keeps("removal ends tries"):
            s.taken.pop(name, None)
        if s.keeps("removal ends the admission"):
            s.admitted.pop(name, None)
        return True

    @step("T", "forms")
    def settings(s, T, forms): s.T, s.least, s.forms = T, min(T, s.least), forms

    def save(s):
        x = {k: getattr(s, k) for k in ("num", "T", "forms", "least", "ever", "record", "admitted", "tk", "run", "rho", "t", "pair", "s1", "hd", "list", "lock", "salt", "lack", "stage", "got", "desc", "next", "dealt", "held", "last", "source", "trio", "job")}
        return x, H("stored", s.disk, x)

    @step("state", "tag")
    def load(s, state, tag):
        s.need(tag_on_the_store=tag == H("stored", s.disk, state))
        vars(s).update(state), s.forget()
        return True

    @step("name", "hello")
    def offer(s, name, hello):
        held(s.admitted, name)
        s.need(no_offer_while_listed=name not in s.list)
        keys = {J: s.net.pair("kem") if s.keeps("one-time keys") else k for J, k in s.lasting.items()}
        body = (s.run, s.num, name, hello, tuple(keys[J][1] for J in sorted(keys)))
        s.tries[name] = H(body), keys
        if s.keeps("an offer drops waiting seeds"):
            s.taken.pop(name, None)
        return body, s.net.sign(s.sk, "offer", dear(s.net, s.record[name]), body)

    @step("name", "od", "boxes", "sig")
    def take(s, name, od, boxes, sig):
        mine, keys = held(s.tries, name)
        if len(boxes) != 2:
            raise Refused("shape")
        s.need(link_of_a_reply=s.net.valid(s.record[name], sig, "reply", to(s.net, s.vk), od, boxes), reply_names_the_offer=od == mine)
        del s.tries[name]
        s.taken[name] = {J: xor(box, pad(s.net, s.net.decaps(keys[J][0], ct), mine, J)) for J, (ct, box) in zip(sorted(keys), boxes)}
        return {J: s.echo(J, s.num, "register", name, flow(64, "print", k)) for J, k in s.taken[name].items()}

    def echo(s, J, sender, *m): return H("echo", s.pair[J], s.run, sender, 3 - J - sender, J, m)

    @step("name", "echoes")
    def enter(s, name, echoes):
        seeds = held(s.taken, name)
        s.need(echo=all(echoes.get(J) == s.echo(J, 3 - J - s.num, "register", name, flow(64, "print", k)) for J, k in seeds.items()))
        s.list[name] = s.taken.pop(name)
        s.ever.add((name, s.record[name])), s.net.note(s.num, name)
        return True

    @step("asked")
    def report(s, asked):
        body = (s.num, public(s.rho, s.t), s.run, s.least, tuple(sorted(s.ever)), asked, s.trio, s.job)
        return body, s.net.sign(s.sk, "report", body)

    def check(s, req, *roles, kind=None):
        """The tests on a plan. Gives a copy of the seeds that it matched, and the own role. A load or a dealing has a kind and no attempts."""
        names = [j for j, _ in req["S"]]
        if s.num not in req["roles"] or req["roles"].index(s.num) not in roles:
            raise Refused("plan")
        numbers(s, req, kind)
        s.need(form_of_its_settings=kind or req["form"] in s.forms, own_stage=kind == "deal" or req["stage"] == s.stage)
        s.need(own_rho=req["rho"] == s.rho, own_t=same(req["t"], s.t), own_run=req["run"] == s.run, roles_at_a_helper=sorted(req["roles"]) == [0, 1, 2], T_names=len(names) >= s.T,
               rising_at_a_helper=rising(names), hash_of_d_at_a_helper=req["hd"] == s.hd)
        seeds = [held(s.list, j) for j in names]
        s.need(prints_at_a_helper=all(h[J] == flow(64, "print", k[J]) for (_, h), k in zip(req["S"], seeds) for J in k))
        return seeds, req["roles"].index(s.num)

    def sums(s, req, seeds, role):
        """Sums of streams by letter: of one piece, and under the masks of a part."""
        N = abc(req["roles"])
        one = lambda i, rid, use, *n: sum(F(held(k, N[i]), rid, use, *n) for k in seeds)
        mask = lambda rid, use, J, *n: sum(one(i, rid, use, J, role, *n) for i in (HOLD[role] if s.net.keeps("masks on both pieces") else (J,)))
        return one, mask

    def pieces(s, req, rid, seeds, role, g):
        """Both pieces of each new nonce and each attempt. Piece C of an attempt needs the rounding of its nonce."""
        N, (one, _), bare, out = abc(req["roles"]), s.sums(req, seeds, role), req["form"] == "bare", {}
        for i in HOLD[role]:
            pair, p = held(s.pair, N[i]), dict(X=[], W=[], eta=[], y=[], xi=[], o=[], Re=[])

            @functools.cache
            def nonce(n):
                xi = one(i, n[0], "xi", n[1]) % Q
                u = stream(pair, n, "u").integers(0, 8, (5, 256)) if bare else Gu(n, i, one(i, n[0], "Ru", n[1]) % Q)
                return xi + Q * ((u - xi) % 8), u
            p["X"] = [nonce((rid, k))[0] for k in range(req["new"])]
            for a, (old, k) in enumerate(req["plan"] if i < 2 or g else ()):
                X, u = nonce((old or rid, k))
                draw = lambda use, lo, hi, rows=6: stream(pair, rid, a, use).integers(lo, hi, (rows, 256))
                m, Re = draw("m", -171, 171, 5) if bare else Gm(rid, a, i, one(i, rid, "Rm", a) % Q), one(i, rid, "Re", a) % Q
                y = X // 8 - m - (2 * G * g[old or rid, k] + G if i == 2 else 0)
                W = (16 * ((times(s.rho, y) + draw("m2", -9, 9)) % Q) + draw("u2", 0, 16) + (i == 2) * 8 * G) % (16 * Q)
                for k2, v in zip(("W", "eta", "y", "xi", "o", "Re"), (W, Ge(rid, a, i, Re) if req["form"] == "seeds" else draw("eta", 0, 16), y, X % Q, u + 8 * m, Re)):
                    p[k2].append(v)
            out[i] = p
        return out

    def rows(s, req, rid, seeds, role, p, w):
        """The rows of the hand-off that this role sends."""
        N, (one, mask), form, mine = abc(req["roles"]), s.sums(req, seeds, role), req["form"], (0, 1) if role == 0 else (2,)
        locks = [J for J in range(3) if role in COVER[J]]
        K = {J: s.lock[N[J]] if s.lock else one(J, rid, "K") % Q for J in locks}
        e = lambda i, a: w[a] if i == 2 else 16 - p[i]["eta"][a]
        tail = lambda i, a: seeded([p[i]["Re"][a] * (i == J) for J in range(3)]) if form == "seeds" else spread(e(i, a))
        x = lambda i, a: np.concatenate([packed(p[i]["xi"][a], p[i]["W"][a] % Q), tail(i, a) * s.net.keeps("high bits under the lock")])
        out = dict(M={J: one(J, rid, "M") % Q for J in locks}, att=[])
        if not s.lock:
            v = {i: (lift(s.rho, s.s1[N[i]]) - (i == 2) * packed(0 * KEY.s1, 16 * s.t)) % Q for i in HOLD[role]}
            out["s"] = sum(s.s1[N[i]] - one(i, rid, "s") for i in mine) % Q
            out["sg"] = {J: (slotwise(K[J][:256], sum(v[i] for i in COVER[J][role]) % Q) - mask(rid, "sg", J)) % Q for J in locks}
        for a in range(len(req["plan"])):
            r = dict(low=sum(p[i]["W"][a] - one(i, rid, "low", s.net.att(a)) for i in mine) % Q,
                     ta={J: (inner(K[J], sum(x(i, a) for i in COVER[J][role]) % Q) - mask(rid, "ta", J, a)) % Q for J in locks})
            if form != "seeds":
                r["e"] = sum(e(i, a) - one(i, rid, "e", a) for i in mine) % 64
            if form == "bare":
                r["o"] = sum(p[i]["o"][a] - one(i, rid, "o", a) for i in mine) % 2 ** 14
            out["att"].append(r)
        return out

    @step("req", "olds")
    def deal(s, req, olds):
        seeds, role = s.check(req, 0)
        for n in {n for n in req["plan"] if n[0]}:
            s.need(old_request_at_the_dealer=s.net.name(held(olds, n)) == n[0] and same(pool_of(olds[n]), pool_of(req)))
        rid = s.net.name(req)
        p, N = s.pieces(req, rid, seeds, 0, None), abc(req["roles"])
        parts = s.net.deal(s.pair[N[0]], s.pair[N[1]], rid, *({k: p[i][k] for k in ("X", "W", "eta")} for i in (0, 1)))
        return parts, s.rows(req, rid, seeds, 0, p, None)

    @step("plan")
    def open(s, plan):
        if s.keeps("tests before the fresh value"):
            s.check(plan, 1, 2)
        f = s.fresh(64)
        s.waiting[f] = plan
        s.net.note(f)
        return f

    def token(s, n, g): return H("token", s.tk, n, g)

    @step("req", "olds", "part")
    def begin(s, req, olds, part):
        role = req["roles"].index(s.num) if s.num in req["roles"][1:] else 1
        mine = req["ev"][role - 1]
        s.need(own_fresh_value_of_an_evaluator=mine in s.waiting)
        plan = s.waiting.pop(mine, None) if s.keeps("an evaluator spends it") else s.waiting.get(mine)
        s.need(same_plan_at_an_evaluator=plan is None or same(plan, plan_of(req)))
        seeds, role = s.check(req, 1, 2)
        rid, g, N = s.net.name(req), {}, abc(req["roles"])
        for n in {n for n in req["plan"] if n[0]}:
            old, g[n], tokens = held(olds, n)
            shaped(g[n], (5, 256))
            s.need(hash_of_the_old_request=s.net.name(old) == n[0], same_pool_at_an_evaluator=same(pool_of(old), pool_of(req)), token=tokens[role - 1] == s.token(n, g[n]))
        s.net.late |= not s.corrupt and any(s.net.when[s.num, j] > s.net.when.get((mine,), np.inf) for j, _ in req["S"])
        p = s.pieces(req, rid, seeds, role, None)
        s.work[rid] = dict(req=req, seeds=seeds, role=role, g=g, K=s.pair[N[role - 1]], KC=s.pair[N[2]], phase=0)
        return s.net.post(role, s.pair[N[role - 1]], s.pair[N[2]], rid, part, tuple({"X": p[i]["X"]} for i in HOLD[role]), 0)

    @step("rid", "body")
    def exchange(s, rid, body):
        w = held(s.work, rid)
        req, role = w["req"], w["role"]
        out, ok = s.net.read(role, w["KC"], rid, body, w["phase"])
        if w["phase"] == 0:
            w["g"] |= {(rid, k): g for k, g in enumerate(out)}
            p = w["p"] = s.pieces(req, rid, w["seeds"], role, w["g"])
            w["phase"] = 1
            return s.net.post(role, w["K"], w["KC"], rid, None, tuple(dict(X=p[i]["W"], eta=p[i]["eta"], y=p[i]["y"], xi=p[i]["xi"]) for i in HOLD[role]), 1)
        del s.work[rid]
        early, told = not s.keeps("rows wait for deliver"), not s.keeps("verdicts wait for deliver")
        if not (ok or early or told):
            raise Refused("rows wait for deliver")
        seeds, p = w["seeds"], w["p"]
        if not s.net.keeps("seeds are kept"):
            seeds = [held(s.list, j) for j, _ in req["S"]]
            p = s.pieces(req, rid, seeds, role, w["g"])
        N, one = abc(req["roles"]), s.sums(req, seeds, role)[0]
        shown = {"seeds": [(x + e) % 16 for x, e in zip(out, p[2]["eta"])], "bare": [{i: H("R", rid, a, i, one(i, rid, "R", a) % Q) for i in HOLD[role]} for a in range(len(out))]}.get(req["form"], [])
        rows = s.rows(req, rid, seeds, role, p, out) | dict(g={n: (g, s.token(n, g)) for n, g in w["g"].items() if n[0] == rid}, shown=shown) if ok or early else None
        return rows, [verdict(s.net, k[N[role - 1]], k[N[2]], rid, role, shown) for k in seeds] if ok or told else None

    @step("d")
    def shift(s, d):
        """The part at the signers. Piece 0 moves by d, and all take a new name."""
        s.need(one_move=s.hd is None and s.stage is None)
        share, hd = {k: getattr(s, k) for k in ("run", "rho", "t", "pair", "s1", "trio", "job")} | dict(move=True), H("d", shaped(d, (5, 256)))
        share["s1"] = {J: (v - (J == 0) * d) % Q for J, v in s.s1.items()}
        share["run"] = H("part", s.run, hd) if s.net.keeps("the move has a new name") else s.run
        s.take_up(**share)
        s.hd = hd
        return True

    @step("names", "roles", "n")
    def describe(s, names, roles, n):
        """Form K. The caller gives the names and a rising number. Each other helper gets a hash of the lock key that it lacks."""
        desc = dict(n=n, rho=s.rho, t=s.t, run=s.run, source=s.source, T=s.T, roles=roles, form="deal", hd=None, S=tuple((j, held(names, j)) for j in sorted(names)))
        s.check(desc, 0, 1, 2, kind="deal"), [held(s.s1, J) for J in s.pair]
        did = s.net.dealing(desc)
        if not (same(desc, s.desc) and s.keeps("numbers rise")):
            s.need(numbers_rise=n > s.last)
            s.desc, s.next, s.held, s.last = desc, None, False, n
            if s.keeps("a description ends the load"):
                s.loads, s.ordered = {}, None
        return desc, {J: (h, s.net.sign(s.sk, "lock", s.trio[J], did, h)) for J, K in s.locks(did).items() for h in [H("lock", s.salts(did)[J], K)]}

    @step("hashes")
    def share_out(s, hashes):
        """Each signer gets values under pads, or keyed hashes of them."""
        desc = held(dict(desc=s.desc) if s.desc else {}, "desc")
        seeds, role = s.check(desc, 0, 1, 2, kind="deal")
        did, N, out = s.net.dealing(desc), abc(desc["roles"]), [{} for _ in seeds]
        s.need(two_hashes_of_a_lock_key=all(s.net.valid(s.trio[i], held(hashes, i)[1], "lock", s.vk, did, hashes[i][0]) for i in s.pair) and len({h for h, _ in hashes.values()} | {s.next} - {None}) == 1)
        s.next, s.dealt = hashes[max(hashes)][0], True
        label, lock = did if s.net.keeps("polynomials name the list") else s.run, s.locks(did)
        v = {i: (lift(s.rho, held(s.s1, N[i])) - (i == 2) * packed(0 * KEY.s1, 16 * s.t)) % Q for i in HOLD[role]}

        def point(value, key, use, x, *n): return (value + sum(F(key, label, use, "coefficient", i, *n) * pow(x, i, Q) % Q for i in range(1, desc["T"]))) % Q
        for i in HOLD[role]:
            J, coins = N[i], flow(32, "coins", s.tk, N[i]) if s.keeps("private coins") else s.pair[N[i]]
            part = slotwise(lock[J][:256], sum(v[c] for c in COVER[i][role]) % Q)
            for x, k in enumerate(seeds, 1):
                key, val = carrier(s.net, k, s.num, J, did), (point(s.s1[J], s.pair[J], "s", x), point(lock[J], s.pair[J], "K", x))
                sent = tuple((y + F(key, did, use, "pad")) % Q for y, use in zip(val, ("s", "K")))
                out[x - 1][J] = dict(part=(point(part, coins, "sg", x, s.num) + F(key, did, "sg", "pad")) % Q,
                                     share=(sent, H("mac", key, sent)) if s.num == sender(J) else H("hash", key, val))
        return out

    def locks(s, did): return {J: F(k, did, "K", "lasting") for J, k in s.pair.items()}
    def salts(s, did): return {J: flow(32, "salt", k, did) for J, k in s.pair.items()}

    @step("given", "lack", "stages")
    def repair(s, given, lack, stages):
        """A new helper takes each lock key with its salt from one survivor, its hash from the other, and the stage from both. The links and the hash of the third key are ideal."""
        s.need(hash_at_a_repair=all(h == H("lock", salt, K) for K, salt, h in given.values()), stage_at_a_repair=stages[0] == stages[1])
        s.lock, s.salt, s.lack, s.stage = {J: x[0] for J, x in given.items()}, {J: x[1] for J, x in given.items()}, lack, stages[1]
        return True

    @step("on")
    def hold(s, on):
        """A word of the caller, before a new number or a move."""
        s.held = on

    @step()
    def again(s): return s.got if s.keeps("receipts are given again") else None

    @step("receipts")
    def erase(s, receipts):
        if s.desc is None or s.next is None:
            raise Refused("not held")
        did = s.net.dealing(s.desc)
        s.need(a_hold_bars_the_erasure=not s.held, receipts_of_all=all(s.net.valid(held(s.record, j), receipts.get(j), "stored", did) for j, _ in s.desc["S"]))
        s.s1, s.lock, s.salt, s.lack, s.stage, s.got = {}, s.locks(did), s.salts(did), s.next, did, receipts
        s.desc = s.next = s.source = s.dealt = None
        if s.keeps("the erasure ends all work"):
            s.waiting, s.work, s.loads, s.ordered = {}, {}, {}, None
        return True

    @step("rid", "n")
    def order(s, rid, n):
        """A word of the caller: this load may run."""
        s.need(no_order_after_a_dealing=not s.dealt, numbers_rise=n > s.last)
        s.last = s.turn = n
        s.loads, s.ordered = {} if s.keeps("an order ends a load") else s.loads, rid
        if s.keeps("an order ends the description"):
            s.desc = None

    @step("req", "d")
    def parts(s, req, d):
        seeds, role = s.check(req, 0, 1, 2, kind="load")
        rid, (one, mask), N = H("load", req), s.sums(req, seeds, role), abc(req["roles"])
        s.need(ordered_load=rid == s.ordered)
        if not s.lock:
            raise Refused("not held")
        rho = {i: one(i, rid, "rho") % Q for i in HOLD[role]}
        s.loads[rid] = s.loads.get(rid, {}) | dict(role=role, rho=rho, one=one, N=N, names=[j for j, _ in req["S"]], turn=s.turn if s.net.keeps("echoes name the order") else 0)
        r = mod_q((256, 11), "r", rid, shaped(d, (5, 256)))
        return {J: (inner(r, slotwise(s.lock[N[J]][:256], sum(lift(s.rho, rho[i]) for i in COVER[J][role]) % Q)) - mask(rid, "ta", J, named(s.net, d))) % Q for J in HOLD[role]}

    @step("rid", "d", "opened")
    def compare(s, rid, d, opened):
        w = held(s.loads, rid)
        s.need(lock_on_d=all(same(opened.get(J), w["one"](J, rid, "R", named(s.net, shaped(d, (5, 256)))) % Q) for J in HOLD[w["role"]]))
        w["d"] = d
        return {J: s.echo(J, s.num, "load", rid, w["turn"], H(d)) for J in s.pair}

    @step("rid", "echoes")
    def adopt(s, rid, echoes):
        w = held(s.loads, rid)
        s.need(echo_on_d=all(echoes.get(J) == s.echo(J, 3 - J - s.num, "load", rid, w["turn"], H(held(w, "d"))) for J in s.pair))
        if not s.net.keeps("a load keeps its seeds"):
            w["rho"] = {i: sum(F(held(s.list, j)[w["N"][i]], rid, "rho") for j in w["names"]) % Q for i in w["rho"]}
        s.s1, s.source = {w["N"][i]: (v + (i == 2) * w["d"]) % Q for i, v in w["rho"].items()}, rid
        if s.keeps("new pieces end the dealing"):
            s.desc = None
        s.loads, s.ordered = {}, None
        return True


def numbers(s, req, kind):
    """The first test on a plan, which signers make too."""
    if kind:
        if req["form"] != kind or "plan" in req:
            raise Refused("plan")
        return
    new = {i for old, i in req["plan"] if old is None}
    if req["form"] not in FORMS or not new <= set(range(req["new"])):
        raise Refused("plan")
    s.need(caps=max(len(req["plan"]), req["new"], len(set(req["plan"]) - {(None, i) for i in new})) <= 64, each_nonce_has_an_attempt=len(req["plan"]) > 0 and len(new) == req["new"])


def pad(net, ss, od, J): return flow(32, "pad", ss, od if net.keeps("pad names the offer") else 0, J)
def to(net, vk): return vk if net.keeps("reply names the helper") else 0
def dear(net, vk): return vk if net.keeps("offer names the key of the signer") else 0
def sender(J): return min({0, 1, 2} - {J})
def named(net, d): return H(d) if net.keeps("label names d") else 0
def carrier(net, seeds, P, J, did): return functools.reduce(xor, (flow(32, "carry", seeds[I], did, P, J) for I in ({0, 1, 2} - {P} if net.keeps("pads on both seeds") else {J})))


def verdict(net, kI, kC, rid, role, shown):
    key = flow(32, "mac", kC, rid, role)
    key = xor(key, flow(32, "mac", kI, rid, role)) if net.keeps("verdict on two seeds") else key
    return H("verdict", key, rid, shown if net.keeps("verdict covers the list") else 0)


class Signer(Party):
    def __init__(s, net, name, trio, corrupt=False):
        super().__init__(net, name, corrupt)
        s.sk, s.vk = net.pair("sig")
        s.trio, s.seeds, s.d, s.fixed, s.shares, s.disk, s.moving = trio, None, None, False, None, s.fresh(), None
        s.forget()

    def forget(s): s.hello, s.waiting, s.batch, s.nonce, s.appr = None, {}, {}, {}, {}

    def save(s):
        x = {k: getattr(s, k) for k in ("name", "trio", "seeds", "d", "fixed", "shares", "moving")}
        return x, H("stored", s.disk, x)

    @step("state", "tag")
    def load(s, state, tag):
        s.need(tag_on_the_store_of_a_signer=tag == H("stored", s.disk, state))
        vars(s).update(state), s.forget()
        return True

    @step("trio", "replaces")
    def greet(s, trio, replaces):
        """A word of the caller: register with these three keys. In form K it may approve them as the new trio."""
        s.forget()
        s.trio, s.moving, s.hello = trio, trio if replaces else None, s.fresh()
        if s.keeps("new seeds") or s.corrupt:
            s.seeds = None
        return s.hello

    @step("offers")
    def reply(s, offers):
        if s.hello is None or len(offers) != 3:
            raise Refused("not held")
        s.need(link_of_an_offer=all(s.net.valid(s.trio[i], sig, "offer", dear(s.net, s.vk), b) and b[1] == i for i, (b, sig) in enumerate(offers)), offer_names_the_signer=all(b[2] == s.name for b, _ in offers),
               offer_names_the_try=all(b[3] == s.hello for b, _ in offers), one_run=len({b[0] for b, _ in offers}) == 1)
        s.seeds, s.hello, out = s.seeds or {J: s.fresh() for J in range(3)}, None, []
        for i, (b, _) in enumerate(offers):
            boxes = tuple((ct, xor(s.seeds[J], pad(s.net, ss, H(b), J))) for J, ek in zip(sorted({0, 1, 2} - {i}), b[4]) for ct, ss in [s.net.encaps(ek, s.fresh())])
            out.append(dict(od=H(b), boxes=boxes, sig=s.net.sign(s.sk, "reply", to(s.net, s.trio[i]), H(b), boxes)))
        return out, prints(s.seeds)

    @step("d")
    def part(s, d):
        s.need(d_stays=not s.fixed)
        s.d = shaped(d, (5, 256))
        return True

    def check(s, plan, kind=None):
        names = [j for j, _ in plan["S"]]
        if s.name not in names or not set(plan["roles"]) <= {0, 1, 2}:
            raise Refused("plan")
        shaped(plan["t"], (6, 256)), numbers(s, plan, kind)
        s.need(stage_at_a_signer=plan["stage"] == (s.shares or dict(did=None))["did"], own_prints=(s.name, prints(s.seeds)) in plan["S"], rising_at_a_signer=rising(names), roles_at_a_signer=sorted(plan["roles"]) == [0, 1, 2],
               hash_of_d_at_a_signer=plan["hd"] == (None if s.d is None else H("d", s.d)))
        if s.shares:
            [held(s.shares["at"], j) for j in names]
            s.need(T_names_at_a_signer=len(names) >= s.shares["T"])
            if kind:
                s.approved()
            else:
                s.need(registration_of_the_shares=s.shares["prints"] == prints(s.seeds))

    def approved(s): s.need(approved_trio=s.moving == s.trio or s.shares["prints"] == prints(s.seeds))
    def mark(s, n): return n if s.keeps("marks name the batch") else n[1]

    @step("plan")
    def open(s, plan):
        s.check(plan)
        for n in {n for n in plan["plan"] if n[0]}:
            s.need(held_as_free=s.nonce.get(s.mark(n), (0,))[0] == "free", same_pool_at_a_signer=same(s.nonce.get(s.mark(n), (0, pool_of(plan)))[1], pool_of(plan)))
        f = s.fresh()
        s.waiting[f] = plan, s.d
        return f

    @step("req", "verdicts", "shown", "points?")
    def accept(s, req, verdicts, shown, points=None):
        place = [j for j, _ in req["S"]].index(s.name)
        mine, rid, N, n = req["fresh"][place], s.net.name(req), abc(req["roles"]), len(req["plan"])
        s.need(own_fresh_value=mine in s.waiting)
        plan, d = s.waiting.pop(mine, (None, s.d)) if s.keeps("a signer spends it") else s.waiting.get(mine, (None, s.d))
        s.need(same_plan=plan is None or same(plan, plan_of(req)))
        if len(shown) != (0 if req["form"] == "plain" else n):
            raise Refused("shape")
        cut = lambda role: [{i: x[i] for i in HOLD[role]} for x in shown] if req["form"] == "bare" else shown
        true = lambda role: verdicts[role - 1] == verdict(s.net, s.seeds[N[role - 1]], s.seeds[N[2]], rid, role, cut(role))
        s.need(first_verdict=true(1), second_verdict=true(2))
        if d is not None:
            s.d, s.fixed = d if s.keeps("d is kept") else s.d, True
        s.batch[rid] = dict(req=req, place=place, d=d, pk=public(req["rho"], req["t"]), shown=shown, lam=s.weight(req, points), rec=[dict(n=(old or rid, k), step=0) for old, k in req["plan"]])
        for k in range(req["new"]):
            s.nonce[s.mark((rid, k))] = ("free", pool_of(req))
        return True

    def weight(s, req, points):
        if s.shares:
            at = s.shares["at"] if s.keeps("points from the dealing") or points is None else points
            return weight(at[s.name], [at[j] for j, _ in req["S"]])

    @step("ctx", "msg", "pk", "prints")
    def approve(s, ctx, msg, pk, prints):
        s.net.approved.add((pk, prints, formatted(ctx, msg)))
        s.appr[len(s.appr)] = dict(M=formatted(ctx, msg), pk=pk, prints=prints, ended=False)
        return len(s.appr) - 1

    def sum(s, b, rid, use, *n): return sum(F(s.seeds[J], rid, use, *n) for J in abc(b["req"]["roles"]))
    def four(s, b, rid, use, J, *n): return sum(F(s.seeds[abc(b["req"]["roles"])[i]], rid, use, J, P, *n) for P in COVER[J] for i in (HOLD[P] if s.net.keeps("masks on both pieces") else (J,))) % Q
    def mine(s, b): return b["d"] if s.keeps("d is kept") else s.d
    def key(s, b, rid): return b["lam"] * s.shares["s"] % Q if b["lam"] else (s.sum(b, rid, "s") + (s.mine(b) if s.mine(b) is not None and b["place"] == 0 else 0)) % Q

    def at(s, rid, a):
        b = held(s.batch, rid)
        return b, held(dict(enumerate(b["rec"])), a)

    @step("rid", "a", "appr")
    def first(s, rid, a, appr):
        (b, r), ap = s.at(rid, a), held(s.appr, appr)
        s.need(approval_names_the_key=ap["pk"] == b["pk"], approval_names_the_registration=ap["prints"] == prints(s.seeds), approval_ends=not ap["ended"], unused_attempt=r["step"] == 0,
               free_nonce=s.nonce.get(s.mark(r["n"]), (0,))[0] == "free")
        if s.keeps("step 1 closes the others"):
            for o in (o for c in s.batch.values() for o in c["rec"] if o["n"] == r["n"] and o["step"]):
                o["step"] = 9
        r.update(step=1, ap=appr)
        return np.array([F(s.seeds[J], rid, "Re", a) for J in abc(b["req"]["roles"])]) if b["req"]["form"] == "seeds" else s.sum(b, rid, "e", a) % 64

    @step("rid", "a", "e", "mu?")
    def second(s, rid, a, e, mu=None):
        b, r = s.at(rid, a)
        seeds = b["req"]["form"] == "seeds"
        shaped(e, (3, 11) if seeds else (6, 256))
        s.need(step_2_once=r["step"] == 1, range_of_e=seeds or e.min() >= 0 and e.max() < 64, range_of_the_seeds=not seeds or e.min() >= 0 and e.max() < Q)
        M = s.appr[held(r, "ap")]["M"]
        w1 = (b["shown"][a] - sum(Ge(rid, a, J, e[J]) for J in range(3)) if seeds else e) % 16
        c = sample_in_ball(challenge(rep(b["pk"], M) if s.keeps("mu is formed") or mu is None else mu, w1))
        r.update(step=2, e=e, w1=w1, c=c, M=M)
        return (s.sum(b, rid, "low", s.net.att(a)) + 16 * mul(c, times(b["req"]["rho"], s.key(b, rid)))) % Q

    @step("rid", "a", "low")
    def third(s, rid, a, low):
        b, r = s.at(rid, a)
        s.need(step_3_once=r["step"] == 2)
        c, r["step"] = held(r, "c"), 9
        s.need(T1_and_T2=low_test(r["w1"], c, shaped(low, (6, 256)), power2round(b["req"]["t"])[1]))
        if s.keeps("step 3 marks the nonce"):
            s.nonce[s.mark(r["n"])] = ("spent", None)
        r.update(step=3, low=low)
        return (s.sum(b, r["n"][0], "xi", r["n"][1]) + 8 * mul(c, s.key(b, rid))) % Q

    @step("rid", "a", "psi", "low?")
    def fourth(s, rid, a, psi, low=None):
        b, r = s.at(rid, a)
        s.need(step_4_once=r["step"] == 3)
        req, ap, low = b["req"], s.appr[r["ap"]], held(r, "low") if s.keeps("low part from the record") or low is None else low
        r["step"] = 9
        s.need(approval_ends=not ap["ended"], T3=top_test(shaped(psi, (5, 256))))
        ap["ended"], ch, N, out = True, ntt(r["c"]), abc(req["roles"]), []
        x = np.concatenate([packed(psi, low), (seeded(r["e"]) if req["form"] == "seeds" else spread(r["e"])) * s.net.keeps("high bits under the lock")])
        if s.mine(b) is not None:
            x[:256] = (x[:256] - ch[:, None] * lift(req["rho"], s.mine(b))) % Q
        view = digest(rid, a, r["M"], r["e"], low, psi) * s.net.keeps("hash of the view")
        for J in range(3):
            sg, K = ((b["lam"] * s.shares[k][N[J]] % Q for k in ("sg", "K")) if b["lam"] else (s.four(b, rid, "sg", J), F(s.seeds[N[J]], rid, "K")))
            t = (s.four(b, rid, "ta", J, a) + ch @ sg - inner(K, x) - inner(F(s.seeds[N[J]], rid, "M"), view)) % Q
            k = s.seeds[N[J]]
            out.append([(F(k, rid, "R", a) + t) % Q] if req["form"] == "bare" else [(F(k, rid, "Rm", a) + t) % Q, (F(k, r["n"][0], "Ru", r["n"][1]) + 2 * t) % Q])
        r["step"] = 4 if req["form"] == "bare" else 9
        return np.array(out)

    @step("rid", "a", "R")
    def fifth(s, rid, a, R):
        b, r = s.at(rid, a)
        if b["req"]["form"] != "bare":
            raise Refused("plan")
        s.need(step_5_follows_step_4=r["step"] == 4, preimages=all(H("R", rid, a, J, shaped(R, (3, 11))[J]) == b["shown"][a][J] for J in range(3)))
        r["step"] = 9
        return s.sum(b, rid, "o", a) % 2 ** 14

    @step("rid", "a", "timeout")
    def close(s, rid, a, timeout):
        b, r = s.at(rid, a)
        r["step"] = 9
        if timeout and s.keeps("a timeout spends the nonce"):
            s.nonce[s.mark(r["n"])] = ("spent", None)
        return True

    @step("desc", "sent")
    def store(s, desc, sent):
        """Form K: shares from the three helpers, by helper and piece."""
        did, names, got = s.net.dealing(desc), [j for j, _ in desc["S"]], dict(s=0, K={}, sg={})
        s.need(own_prints=(s.name, prints(s.seeds)) in desc["S"], newer_dealing=desc["n"] > (s.shares or dict(n=0))["n"])
        if s.shares:
            s.approved()
        for J in range(3):
            P, O = sender(J), 3 - J - sender(J)
            key = {h: carrier(s.net, s.seeds, h, J, did) for h in (P, O)}
            val, mac = sent[P][J]["share"]
            s.need(MAC_on_a_share=mac == H("mac", key[P], val))
            val = tuple((y - F(key[P], did, use, "pad")) % Q for y, use in zip(val, ("s", "K")))
            s.need(hash_of_a_share=sent[O][J]["share"] == H("hash", key[O], val))
            got["s"], got["K"][J], got["sg"][J] = (got["s"] + val[0]) % Q, val[1], sum(sent[h][J]["part"] - F(key[h], did, "sg", "pad") for h in key) % Q
        s.shares, s.moving = got | dict(at={j: x for x, j in enumerate(names, 1)}, T=desc["T"], n=desc["n"], did=did, prints=prints(s.seeds)), None
        if s.keeps("storing ends all batches"):
            s.forget()
        return s.net.sign(s.sk, "stored", did)

    @step()
    def again(s): return s.net.sign(s.sk, "stored", s.shares["did"]) if s.shares and s.keeps("receipts are given again") else None

    @step("req", "d?")
    def unload(s, req, d=None):
        """Form K, a new trio: the share under a mask, or the three locks on d."""
        if not s.shares:
            raise Refused("not held")
        s.check(req, "load")
        rid, b, N = H("load", req), dict(req=req), abc(req["roles"])
        lam = s.weight(req, None)
        if d is None:
            return (lam * s.shares["s"] - s.sum(b, rid, "rho")) % Q
        r, v = mod_q((256, 11), "r", rid, shaped(d, (5, 256))), (lift(req["rho"], d) - packed(0 * d, 16 * req["t"])) % Q
        return {J: (F(s.seeds[N[J]], rid, "R", named(s.net, d)) - s.four(b, rid, "ta", J, named(s.net, d)) + inner(r, (lam * s.shares["sg"][N[J]] - slotwise(lam * s.shares["K"][N[J]][:256] % Q, v)) % Q)) % Q
                for J in range(3)}


def digest(rid, a, M, e, low, psi): return mod_q((2, 11), "view", rid, a, M, e, low, psi)


class Reader(Party):
    """An outsider, or a caller, that relies on the key. Its record holds the keys of the helpers, the job, T and the names with their keys. It takes the key from the reports."""

    def __init__(s, net, trio, job, T, names):
        super().__init__(net, "reader")
        s.trio, s.job, s.T, s.names, s.asked = trio, job, T, set(names), None

    def ask(s):
        s.asked = s.fresh()
        return s.asked

    @step("reports")
    def take(s, reports):
        s.need(link_of_a_report=len(reports) == 3 and all(s.net.valid(s.trio[i], sig, "report", b) and b[0] == i for i, (b, sig) in enumerate(reports)), fresh_string=all(b[5] == s.asked for b, _ in reports),
               trio_in_a_report=all(b[6] == s.trio for b, _ in reports), job_in_a_report=all(b[7] == s.job for b, _ in reports),
               key_and_run=all(b[1:3] == reports[0][0][1:3] for b, _ in reports), least_T=min(b[3] for b, _ in reports) >= s.T,
               all_names=all({j for j, _ in b[4]} <= {j for j, _ in s.names} for b, _ in reports), keys_of_the_names=all(x in s.names or x[0] not in dict(s.names) for b, _ in reports for x in b[4]))
        return reports[0][0][1]
