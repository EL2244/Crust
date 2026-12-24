"""The key test and the six steps on a message, for the signer of silent_norms_inputs.py."""
from _silent_norms_signer import *

weights = lambda coin, j, n: stream(coin, j).integers(0, Q, n)
pair = lambda *a: stream(H(*a)).integers(1, Q, 2)


class Full(Signer):
    def waits(s, c, use):
        s.need(**{"bound_before_coins": "binds" in c})
        if use == "chi":
            s.need(nu_before_chi="E" in c)

    @step("ses", "batch", "number?")
    def run_join(s, ses, batch, number=0):
        ses, b, rng = s.live(ses), s.held(s.ctxs, batch), s.net.rng
        s.need(run_batch=b["ses"] is ses and b["stage"] == 5, one_run="run" not in b)
        name = b["run"] = H("run", batch, 0 if s.form("one run") else number)
        keep = lambda rule, key, new: new if s.keeps(rule) or s.corrupt else s.nus.setdefault((ses["name"], key), new)
        nu, one = keep("fresh nu", "nu", int(rng.integers(Q))), int(rng.integers(Q))
        share, spare = (ses["rec"]["share"].ravel() + s.lie.get("share", 0)) % Q, b["v"]["spare"]
        c = s.ctxs[name] = dict(name=name, ses=ses, me=ses["me"], rest=ses["rest"], coins={}, batch=b, nu=nu, share=share, done=set(),
                                pads={j: int(rng.integers(Q)) if s.keeps("pad for each partner") else one for j in ses["rest"]}, bits={j: keep("fresh bits", j, rng.integers(0, 2, BITS)) for j in ses["rest"]})
        c["root"] = s.net.commit((name, ses["me"]), dict(share=(share - s.lie.get("matrix", 0)) % Q, y=(ses["rec"]["pad"] + nu) % Q, masks=spare[2816:]))
        return (share - spare[:2816]) % Q, c["root"]

    def once(s, c, what, *after):
        if what in c["done"] or not c["done"] >= set(after):
            raise Refused("order")
        c["done"].add(what)

    @whole("name", "binds")
    def run_bind(s, name, binds):
        c = s.ctx(name)
        if set(binds) != set(c["rest"]):
            raise Refused("fields")
        s.once(c, "bind")
        s.fits((2816,), *(x[0] for x in binds.values()))
        ses, b = c["ses"], c["batch"]
        c["binds"] = binds
        ses["runs"][name] = dict(passed=False, M={j: b["M"]["spare"][j][:2816].reshape(-1, 256) for j in binds}, K={j: (b["K"]["spare"][j][:2816] - ses["d"] * binds[j][0]).reshape(-1, 256) % Q for j in binds})
        return True

    def pads(s, c, prover, verifier): return stream(H("ot", c["name"], c["ses"]["lk"][prover], c["ses"]["lk"][verifier])).integers(0, Q, (2, BITS, 2))      # ideal random transfers

    @whole("name", "named?")
    def run_send(s, name, named=None):
        c = s.ctx(name)
        s.once(c, "send")
        for j in c["rest"]:
            m, x = s.pads(c, c["me"], j), np.array([(c["nu"] + s.lie.get("nu", 0)) % Q, c["pads"][j]])
            corr = (m[0] - m[1] + x + s.lie.get("corr", 0)) % Q
            w = named if named is not None and not s.keeps("weights hashed") else pair(name, c["me"], j, corr)
            s.send(c["ses"], j, ("corr", name), (corr, dot(w, x), (m[0] * w % Q).sum(1) % Q))
        return True

    def lasting(s, ses): return ses["rec"] if s.keeps("pinned") else [r for r in s.store if r["pk"] == ses["rec"]["pk"]][-1]

    @whole("name")
    def run_product(s, name):
        c = s.ctx(name)
        got = {j: s.heard(c["ses"], j, ("corr", name)) for j in c["rest"]}
        s.once(c, "product")
        if any(len(x) != 3 for x in got.values()):
            raise Refused("form")
        [s.fits(n, y) for x in got.values() for n, y in zip(((BITS, 2), (), (BITS,)), x)]
        E = {}
        for j, (corr, comb, sums) in got.items():
            b, w = c["bits"][j], pair(name, j, c["me"], corr)
            t = (s.pads(c, j, c["me"])[b, np.arange(BITS)] + b[:, None] * corr) % Q
            s.check(c["ses"], transfer_check=(((t * w % Q).sum(1) - sums - b * comb) % Q == 0).all())
            seed = s.fresh()
            g = weights(seed, 0, BITS)
            E[j] = dot(g, t[:, 0])
            s.send(c["ses"], j, ("seed", name), (seed, (s.lasting(c["ses"])["delta"] - dot(g, b) + s.lie.get("diff", 0)) % Q))
        c["E"] = E
        return True

    @whole("name")
    def run_open(s, name):
        c = s.ctx(name)
        ses, me, b = c["ses"], c["me"], c["batch"]
        chi, w = weights(s.coin(c, "chi"), me, 2816), weights(s.coin(c, "combos"), me, (COMBOS, 2816))
        seeds = {j: s.heard(ses, j, ("seed", name)) for j in c["rest"]}
        s.once(c, "open", "send")
        rec, nu = s.lasting(ses), (c["nu"] + s.lie.get("nu", 0)) % Q
        c["T"] = {j: (dot(np.append(chi, 1), rec["macs"][j]) - dot(weights(seed, 0, BITS), s.pads(c, me, j)[0, :, 0]) + diff * nu) % Q for j, (seed, diff) in seeds.items()}
        for j in c["rest"]:
            M = b["M"]["spare"][j]
            s.send(ses, j, ("combos", name), [(dot(x, M[:2816]) + M[2816 + i]) % Q for i, x in enumerate(w)])
        vec = s.net.roots[c["root"]][1]
        return dict(y=(dot(chi, vec["share"] - s.lie.get("y", 0)) + vec["y"]) % Q, combos=[(dot(x, s.lie.get("combos", c)["share"]) + b["v"]["spare"][2816 + i]) % Q for i, x in enumerate(w)])

    def label(s, c, i, verifier, prover, tag): return H("key tag", i if s.form("two labels") else 0, c["name"], verifier, prover, int(tag))

    @whole("name", "opens")
    def run_test(s, name, opens):
        c = s.ctx(name)
        ses, b = c["ses"], c["batch"]
        tags = {j: s.heard(ses, j, ("combos", name)) for j in c["rest"]}
        s.once(c, "test", "bind", "product")
        rec, read = s.lasting(ses), {j: (weights(s.coin(c, "chi"), j, 2816), weights(s.coin(c, "combos"), j, (COMBOS, 2816)), s.held(opens, j)) for j in c["rest"]}
        [(s.fits((), o.get("y")), s.fits((COMBOS,), o.get("combos"), tags[j])) for j, (_, _, o) in read.items()]
        for j, (chi, w, o) in read.items():
            keys, root = ses["runs"][name]["K"][j].ravel(), c["binds"][j][1]
            s.check(ses, matrix_combos=lambda: s.net.proves(root, (name, j), lambda v: all((dot(x, v["share"]) + v["masks"][i] - o["combos"][i]) % Q == 0 for i, x in enumerate(w))),
                    combo_tags=lambda: all((dot(x, keys) + b["K"]["spare"][j][2816 + i] + ses["d"] * o["combos"][i] - tags[j][i]) % Q == 0 for i, x in enumerate(w)),
                    matrix_chi=lambda: s.net.proves(root, (name, j), lambda v: (dot(chi, v["share"]) + v["y"] - o["y"]) % Q == 0))
        for j, (chi, w, o) in read.items():
            c["E"][j] = (dot(np.append(chi, 1), rec["keys"][j]) + rec["delta"] * o["y"] - c["E"][j]) % Q
            s.send(ses, j, ("first", name), s.label(c, 1, c["me"], j, c["E"][j]))
        return True

    @whole("name")
    def run_answer(s, name):
        c = s.ctx(name)
        got = {j: s.heard(c["ses"], j, ("first", name)) for j in c["rest"]}
        s.once(c, "answer", "open")
        for j in c["rest"]:
            s.check(c["ses"], first_hash=got[j] == s.label(c, 1, j, c["me"], c["T"][j]))
            s.send(c["ses"], j, ("second", name), got[j] if "echo" in s.lie else s.label(c, 2, j, c["me"], c["T"][j]))
        return True

    @whole("name")
    def run_pass(s, name):
        c = s.ctx(name)
        got = {j: s.heard(c["ses"], j, ("second", name)) for j in c["rest"]}
        s.once(c, "pass", "test", "answer")
        s.check(c["ses"], second_hash=all(got[j] == s.label(c, 2, c["me"], j, c["E"][j]) for j in c["rest"]))
        c["ses"]["runs"][name]["passed"] = True
        return True

    # On a message
    def stamp(s, ses, a, rnd, frm, to, tags):
        return H("round", tags, ses["kid"], ses["name"], a["name"], rnd, a["mu"] if s.form("hash mu") else 0, frm, to, H(a["request"], {r: x for r, x in a["seen"].items() if r < rnd}) if s.form("hash digest") else 0)

    def emit(s, ses, a, rnd, share, tags):
        share = s.lie["move"](rnd, share, tags, a) if "move" in s.lie else share
        for j in ses["rest"]:
            s.send(ses, j, (a["name"], rnd), s.stamp(ses, a, rnd, ses["me"], j, tags[j]))
        a["stage"], a["own"][rnd] = rnd, share
        return share

    @step("ses", "ctx", "msg", "att", "mask", "run", "mu?")
    def sign(s, ses, ctx, msg, att, mask, run, mu=None):
        ses = s.live(ses)
        fits = [x for x in s.approved if x[3] == msg and (x[0] == ses["kid"] or not s.keeps("approval kid")) and (x[1] == ses["S"] or not s.keeps("approval set")) and (x[2] == ctx or not s.keeps("approval context"))]
        masks = ses["mask"] if s.keeps("own session") else {k: m for x in s.ses.values() for k, m in x["mask"].items()}
        a, m, r = s.held(ses["att"], att), s.held(masks, mask), s.held(ses["runs"], run)
        s.need(approved=fits, batch_passed=a["batch"]["stage"] == m["batch"]["stage"] == 5, run_passed=r["passed"], taken_once=a["stage"] == 0, mask_free=mask not in ses["marks"])
        ses["marks"][mask] = att
        a.update(name=att, mask=mask, m=m, run=r, request=(att, mask, run), seen={}, own={}, late=[], closed=False, mu=mu if mu and not s.form("mu formed") else mu_of(ses["rec"]["pk"], ctx, msg))
        return s.emit(ses, a, 1, a["zeta"][0], dict(a["zeta"][1]))

    def shut(s, ses, a, mask=None):
        a["closed"], mask = True, mask if mask and not s.keeps("close frees its own") else a["mask"]
        mark = ses["marks"].get(mask)
        if mark == "spent" and not s.keeps("spent is final") or mark != "spent" and (mark == a["name"] or mask != a["mask"]):
            ses["marks"].pop(mask, None)
        return "closed"

    @step("ses", "att", "mask?")
    def close(s, ses, att, mask=None):
        ses = s.live(ses)
        a = s.held(ses["att"], att)
        if a["stage"] == 0:
            raise Refused("order")
        return s.shut(ses, a, mask)

    @step("ses", "att", "rnd", "shares", "sum?", "own?", "c?")
    def go(s, ses, att, rnd, shares, sum=None, own=None, c=None):
        """Step rnd reads the shares of step rnd - 1."""
        ses = s.live(ses)
        a, P, me, last = s.held(ses["att"], att), ses["P"], ses["me"], rnd - 1
        if a["stage"] == 0 or rnd not in range(2, 7):
            raise Refused("order")
        s.need(order=a["stage"] == last, closed=not a["closed"], all_partners=set(shares) == set(ses["rest"]))
        term = lambda t, j, low: (-16 if low else 8) * ses["lam"][j] % Q * times(a["chat"], t[L:] if low else t[:L]) % Q
        sent = s.held(a["own"], last)      # a step reads the share that the signer sent in the round before
        if any(x.shape != sent.shape or x.min(initial=0) < 0 or x.max(initial=0) >= (Q if last > 1 else 65536) for x in shares.values()):
            raise Refused("form")
        key = lambda j: {1: lambda: a["zeta"][2][j], 2: lambda: a["xi2"][2][j] + a["eta2"][2][j] + term(a["run"]["K"][j], j, 1), 3: lambda: a["eta2"][2][j][a["J"]],
                         4: lambda: a["xi"][2][j] + a["m"]["eta"][2][j] + term(a["run"]["K"][j], j, 0), 5: lambda: a["m"]["eta"][2][j][a["I"]]}[last]()
        want = {j: s.stamp(ses, a, last, j, me, key(j) ^ gf(x, ses["d2"]) if last == 1 else (key(j) + ses["d"] * x) % Q) for j, x in shares.items()}
        late = a["late"] + [(last, want)]
        if s.keeps("wait for hashes") or rnd == 6:
            got = [(s.heard(ses, j, (att, r)), h) for r, w in late for j, h in w.items()] if s.keeps("tags") else []
            s.check(ses, tags=all(x == y for x, y in got))
            late = []
        a["late"] = late
        mine = own if own is not None and not s.form("own share") else sent
        a["seen"][last] = {**shares, me: mine}
        total = reduce(np.bitwise_xor if last == 1 else np.add, shares.values(), mine) % Q if sum is None or s.form("adds shares") else sum
        share, mix = ses["rec"]["share"], lambda x, y, low: {j: (x[1][j] + y[1][j] + term(a["run"]["M"][j], me, low)) % Q for j in ses["rest"]}
        share = (share + s.lie.get("share", np.zeros(2816, np.int64)).reshape(-1, 256)) % Q
        if rnd == 2:
            a["w1"] = a["hat"] ^ nibbles(total)
            a["ct"] = c if c and not s.form("c formed") else challenge(a["mu"], a["w1"])
            a["chat"] = ntt(sample_in_ball(a["ct"]))
            a["e"] = centre(times(a["chat"], ses["t0"]))
            return s.emit(ses, a, 2, (a["xi2"][0] + a["eta2"][0] + term(share, me, 1)) % Q, mix(a["xi2"], a["eta2"], 1))
        if rnd == 3:
            a["d2"], top = total, (total - a["start2"]) % Q
            a["ends"] = may(P, top, a["w1"], a["e"]), may(P, top - P.w2 + 1, a["w1"], a["e"])
            J = a["J"] = (top - P.w2 + 1 < P.lo2) | (top >= P.hi2) | (a["ends"][0] != a["ends"][1])
            if s.keeps("caps") and J.sum() > P.cap1:
                return s.shut(ses, a)
            return s.emit(ses, a, 3, a["eta2"][0][J], {j: x[J] for j, x in a["eta2"][1].items()})
        if rnd == 4:
            J = a["J"]
            psi = (a["d2"][J] - total) % Q
            hints = may(P, psi, a["w1"][J], a["e"][J]).sum() + (a["ends"][0] & a["ends"][1])[~J].sum()
            if ((psi < P.lo2) | (psi >= P.hi2)).any() and s.keeps("low range") or hints > OMEGA and s.keeps("hints"):
                return s.shut(ses, a)
            s.need(lock=ses["marks"].get(a["mask"]) == att)
            ses["marks"][a["mask"]] = "spent"
            return s.emit(ses, a, 4, (a["xi"][0] + a["m"]["eta"][0] + term(share, me, 0)) % Q, mix(a["xi"], a["m"]["eta"], 0))
        if rnd == 5:
            a["d"], top = total, (total - a["m"]["start"]) % Q
            I = a["I"] = (top - P.w + 1 < P.lo) | (top >= P.hi)
            if s.form("caps") and I.sum() + a["J"].sum() > P.cap and not s.corrupt:
                return s.shut(ses, a)
            return s.emit(ses, a, 5, a["m"]["eta"][0][I], {j: x[I] for j, x in a["m"]["eta"][1].items()})
        if (((psi := (a["d"][a["I"]] - total) % Q) < P.lo) | (psi >= P.hi)).any() and s.keeps("range"):
            return s.shut(ses, a)
        a["stage"] = 6
        s.shut(ses, a)
        return (a["m"]["eta"][0] + a["u"]) % Q


class Coordinator(Party):
    @step("pk", "A", "t1", "ctx", "msg", "w1", "d", "g", "c0", "last")
    def output(s, pk, A, t1, ctx, msg, w1, d, g, c0, last):
        ct = challenge(mu_of(pk, ctx, msg), w1)
        sig = assemble(A, t1, ct, w1, d, g, c0, last)
        s.need(verify=lambda: verifies(pk, sig, ctx, msg))
        if sig is None:
            raise Refused("encoding")
        return sig


def assemble(A, t1, ct, w1, d, g, c0, last):
    z = centre(((d - last) % Q + g) * inv(8) - c0)
    h = (high_bits(apply(A, z) - times(ntt(sample_in_ball(ct)), t1 << D)) != w1).astype(int)
    return sig_encode(ct, z, h) if np.abs(z).max() < G1 and h.sum() <= OMEGA else None


def verifies(pk, sig, ctx, msg):
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
    try:
        return sig is not None and MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None) is None
    except InvalidSignature:
        return False


def stock(key, mu, y):
    """FIPS 204's loop on the nonce y: the signature, or None."""
    w = apply(key.A, y)
    ct = challenge(mu, high_bits(w))
    m = centre(times(ntt(sample_in_ball(ct)), np.concatenate([key.s, power2round(key.t)[1]])))
    z, v = y + m[:L], (w - m[L:L + K]) % Q
    h = (high_bits(v + m[L + K:]) != high_bits(v)).astype(int)
    fine = y.min() > -G1 and y.max() <= G1 and np.abs(z).max() < G1 - BETA and np.abs(centre(v - G * high_bits(v))).max() < G2 - BETA and h.sum() <= OMEGA
    return sig_encode(ct, z, h) if fine else None
