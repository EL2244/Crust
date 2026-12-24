"""Key generation under Table B of proofs/resets-lift-ramp.md: runs whose steps take messages, and a relying party."""
from _inputs_kit import flow, plain
from _ramp_gates_plays import *


def keys(net, kind, sk):
    net.sks[flow(32, kind, sk)] = sk
    return sk, flow(32, kind, sk)


def D(label, *parts): return flow(64, label, parts)
def identity(net, seed): return keys(net, "sig", H("sub-seed", [seed, "identity"], 32))
def kem(net, seed): return keys(net, "kem", H("sub-seed", [seed, "kem"], 32))
def run_string(seed, did, b): return H("run", [seed, did, b])
def run_key(net, run): return keys(net, "sig", H("draw", [run, "run-key", 0], 32))
def pads(did, view, j, sd): return (k := H("contribution-pad", [did, view, j, sd])) and (uniform(k[:32], (11, 256), 1024), uniform(k[32:], (6, 256), Q))
def padded(did, view, j, frac, img, sd): return (p := pads(did, view, j, sd)) and dict(dig=H("contribution", [did, view, j, sd]), frac=(frac + p[0]) % 1024, img=(img + p[1]) % Q)
def opened(did, view, j, body, sd): return (p := pads(did, view, j, sd)) and ((body["frac"] - p[0]) % 1024, (body["img"] - p[1]) % Q, sd)
def kid_of(did, view1, rec): return H("key-identifier", [did, view1, rec["rho"], rec["gid"]])
def places(j): return [m for m, U in enumerate(HOLD) if j in U]
def sealed(j): return [(l, m) for l in range(N) if l != j for m, U in enumerate(HOLD) if U[0] == j and l in U]


def certified(desc, rho, salt, ops):
    phi = sum(o[0] for o in ops) % 1024
    t = (sum(o[1] for o in ops) - image(ml.expand_a(rho), phi * GRID % Q)) % Q
    return record(rho, t, phi, salt, desc["did"], [H("opening", list(o)) for o in ops], desc["form"])


def shaped(r, j, b, form):
    if r == 1:
        return isinstance(b, dict) and set(b) == {"com", "cts"} | ({"vk"} if form != "bound" else set()) and sized(b["com"], 64) and listed(b["cts"], N - 1, 32)
    if r == 5:
        return isinstance(b, dict) and set(b) == {"dig", "frac", "img"} and sized(b["dig"], 64) and b["frac"].shape == (11, 256) and b["img"].shape == (6, 256)
    return {2: listed(b, len(sealed(j)), 32), 3: listed(b, len(places(j)), 64), 4: sized(b, 32), 7: sized(b, 32)}.get(r, b == b"")


class Run(Host):
    def __init__(s, net, desc, i, seed):
        super().__init__(net, i, "source of a run")
        s.desc, s.seed, s.r, s.views = desc, seed, 0, [desc["did"]]

    def at(s, name, x, size=32): return H("draw", [s.run, name, x], size)
    def signed(s, r, j, body, view): return s.desc["did"], view, r, j, {k: v for k, v in body.items() if k != "vk"} if r == 1 and not s.keeps("signed run key") else body

    def wipe(s, act):
        if s.keeps(act):
            for rule, field in (("wipe run string", "run"), ("wipe run key", "rk")):
                if s.keeps(rule):
                    s.__dict__.pop(field, None)

    def tick(s):
        s.r = -9
        s.wipe("wipe at the timer of a run")

    def send(s, r, body, view):
        by_run = s.form != "bound" and (2 <= r <= 7 or r == 8 and not s.keeps("identity at step 8"))
        s.r, s.body = r, body
        return dict(body=body, sig=s.net.sign(s.rk if by_run else identity(s.net, s.seed)[0], *s.signed(r, s.i, body, view)))

    @step("form?", "fresh?")
    def start(s, form=None, fresh=None):
        base(s.r == 0)
        s.form = s.desc["form"] if s.keeps("form of the run") or form is None else form
        b = s.draw(32) if s.keeps("own bytes of a run") or fresh is None else fresh
        s.run = run_string(s.seed, s.desc["did"], b)
        s.coin, s.dealt = s.at("coin", 0), {m: s.at("seed", m) for m, U in enumerate(HOLD) if U[0] == s.i}
        enc = {j: s.net.encaps(s.desc["eks"][j], s.at("kem-coins", j)) for j in range(N) if j != s.i}
        s.ss, cts = {j: e[1] for j, e in enc.items()}, [e[0] for e in enc.values()]
        body = dict(com=H("coin-commitment", [s.desc["did"], s.i, cts, s.coin]), cts=cts)
        if s.form != "bound":
            s.rk, body["vk"] = run_key(s.net, s.run) if s.keeps("one draw") else keys(s.net, "sig", s.net.rng.bytes(32))
            if not s.keeps("erase bytes of a run"):
                s.left.append(b)
            if not s.keeps("run in memory only"):
                s.disk.append(s.run)
        return s.send(1, body, s.views[0])

    @step("entries", "vks?")
    def take(s, entries, vks=None):
        """Takes the entries of the step before. (V2) leaves the run as it was, and any other refusal ends it."""
        p, net, did, i = s.r, s.net, s.desc["did"], s.i
        base(1 <= p <= 8 and len(entries) == N and all(set(e) == {"body", "sig"} and shaped(p, j, e["body"], s.form) for j, e in enumerate(entries)))
        body, view, ids = [e["body"] for e in entries], s.kid if p == 8 else s.views[-1], s.desc["ids"]
        if p == 1 and s.form != "bound":
            s.need(length_of_a_run_key=lambda: all(sized(b["vk"], 32) for b in body))
        if s.form == "bound" or p == 1 or p == 8 and s.keeps("identity at step 8"):
            may = [[k] for k in ids]
        else:
            mine = s.vks if s.keeps("kept run keys") or vks is None else vks
            may = [[k] + ([] if p == 8 or s.keeps("run keys on step %d" % p) else [ids[j]]) for j, k in enumerate(mine)]
        base(all(any(net.valid(k, e["sig"], *s.signed(p, j, e["body"], view)) for k in may[j]) for j, e in enumerate(entries)) and plain(body[i]) == plain(s.body))
        if p == 8:
            s.r, s.cert = 9, dict(rec=s.rec, view1=s.views[1], sigs=[e["sig"] for e in entries])
            return s.cert
        s.views = s.views + [D("view", view, p, entries)]
        try:
            return s.next(p + 1, body, s.views[-1])
        except Refused:
            s.r = -9
            s.wipe("wipe at an abort")
            raise

    def next(s, r, body, view):
        did, i, out = s.desc["did"], s.i, b""
        if r == 2:
            s.first, s.vks = body, [b.get("vk") for b in body]
            got = {j: s.net.decaps(kem(s.net, s.seed)[0], body[j]["cts"][i - (i > j)]) for j in s.ss}
            s.k = {j: H("pair", [did, view, sorted((i, j)), s.ss[j] if i < j else got[j], got[j] if i < j else s.ss[j]], 32) for j in s.ss}
            out = [xor(s.dealt[m], H("seal", [s.k[l], m], 32)) for l, m in sealed(i)]
        if r == 3:
            s.seeds = {m: s.dealt[m] if HOLD[m][0] == i else xor(body[HOLD[m][0]][sealed(HOLD[m][0]).index((i, m))], H("seal", [s.k[HOLD[m][0]], m], 32)) for m in places(i)}
            out = [H("seed-digest", [did, s.views[1], m, x]) for m, x in s.seeds.items()]
        if r == 4:
            base(all(body[j][places(j).index(m)] == body[i][places(i).index(m)] for m in s.seeds for j in HOLD[m]))
            out = s.coin
        if r == 5:
            base(all(H("coin-commitment", [did, j, s.first[j]["cts"], c]) == s.first[j]["com"] for j, c in enumerate(body)))
            x = H("salt", [did, s.views[1], body], 96)
            s.salt, s.rho = x[:64], x[64:]
            sigma = sum((piece(x, s.salt, m) for m, x in s.dealt.items()), np.zeros((11, 256), np.int64))
            frac, img = sigma % 1024, image(ml.expand_a(s.rho), sigma % Q * GRID % Q)
            for j, k in s.k.items():
                mk, sign_ = H("keygen-mask", [k, s.salt]), 1 if i < j else -1
                frac, img = (frac + sign_ * uniform(mk[:32], (11, 256), 1024)) % 1024, (img + sign_ * uniform(mk[32:], (6, 256), Q)) % Q
            s.sd = s.at("commit-fresh", view)
            out = padded(did, view, i, frac, img, s.sd)
        if r == 6:
            s.fifth = body
        if r == 7:
            out = s.sd
        if r == 8:
            base(all(H("contribution", [did, s.views[4], j, sd]) == s.fifth[j]["dig"] for j, sd in enumerate(body)))
            s.rec = certified(s.desc, s.rho, s.salt, [opened(did, s.views[4], j, s.fifth[j], sd) for j, sd in enumerate(body)])
            view = s.kid = kid_of(did, s.views[1], s.rec)
        entry = s.send(r, out, view)
        if r == 8 and s.form != "bound":
            s.wipe("wipe at step 8")
        return entry


class Relying(Party):
    def __init__(s, net, desc):
        super().__init__(net, "relying")
        s.desc = desc

    @step("rec", "view1", "sigs", "ids?")
    def check(s, rec, view1, sigs, ids=None):
        ids, did = s.desc["ids"] if s.keeps("keys of the description") or ids is None else ids, s.desc["did"]
        own = record(rec["rho"], rec["t"], rec["phi"], rec["salt"], rec["origin"], rec["digests"], rec["form"])
        base(own["origin"] == did and own["form"] == s.desc["form"] and len(sigs) == len(ids) == N and all(s.net.valid(ids[j], x, did, kid_of(did, view1, own), 8, j, b"") for j, x in enumerate(sigs)))
        return own["pk"]
