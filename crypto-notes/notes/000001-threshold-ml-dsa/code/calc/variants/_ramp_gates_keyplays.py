"""Plays against Table B. One party is corrupt, five are copied, and the good one, which deals no piece, falls later."""
from _ramp_gates_keys import *

REST = range(N - 1)  # the corrupt party, whose honest code the adversary runs and reads, and the five that are copied


class Group:
    def __init__(w, net):
        w.net, w.seed = net, [net.rng.bytes(64) for _ in range(N)]
        ids, eks = [identity(net, x)[1] for x in w.seed], [kem(net, x)[1] for x in w.seed]
        w.desc = dict(ids=ids, eks=eks, form="variant", did=H("description", ["variant", ids, eks]))
        w.did, w.log, w.snap, w.vks = w.desc["did"], {}, {}, None
        w.runs = [Run(net, w.desc, i, x) for i, x in enumerate(w.seed)]

    def go(w, last, **more):
        """All run steps 1 to last. The others are copied after each step."""
        for r in range(1, last + 1):
            w.log[r] = [x.start(**more) if r == 1 else x.take(entries=w.log[r - 1]) for x in w.runs]
            w.snap[r] = [w.runs[j].clone() for j in REST]
        return w

    def fall(w, known=()):
        """The fall of the good party gives its identity key. The adversary looks for its run key in all that shows."""
        strings = w.runs[GOOD].fall()[0] | set(known)
        w.id = w.key = identity(w.net, w.seed[GOOD])[0]
        runs = [x for x in strings if len(x) == 64] + [run_string(w.seed[GOOD], w.did, x) for x in strings if len(x) == 32]
        for sk in [x for x in strings if len(x) == 32] + [H("draw", [x, "run-key", 0], 32) for x in runs]:
            if flow(32, "sig", sk) == w.log[1][GOOD]["body"].get("vk"):
                w.key = sk
        return w

    def false_key(w):
        w.key, vk = keys(w.net, "sig", w.net.rng.bytes(32))
        return vk

    def for_good(w, r, body, view): return dict(body=body, sig=w.net.sign(w.id if r in (1, 8) else w.key, w.did, view, r, GOOD, body))

    def steps(w, procs, entries, first, last, body):
        """Runs procs from step first to last, with the adversary at the place of the good party. None at a refusal."""
        log = {}
        for r in range(first, last + 1):
            out = [x.take(entries=entries, **(dict(vks=w.vks) if w.vks else {})) for x in procs]
            if not all(out):
                return None
            log[r] = entries = out + [w.for_good(r, body(r, out), procs[0].kid if r == 8 else procs[0].views[-1])]
        return log

    def plant(w, snap, fifth, sds):
        """snap has sent the entries fifth, whose seeds sds have shown. The corrupt party commits anew, to what cancels all other openings."""
        c, own = snap[0], ml.Key(w.net.rng)
        own.rho, own.A = c.rho, ml.expand_a(c.rho)
        own.t = (ml.apply(own.A, own.s1) + own.s2) % Q
        own.t1 = ml.power2round(own.t)[0]
        ops = [opened(w.did, c.views[4], j, fifth[j]["body"], sds[j]) for j in range(1, N)]
        procs = [x.clone() for x in snap]
        c = procs[0]
        c.sd = w.net.rng.bytes(32)
        new = c.send(5, padded(w.did, c.views[4], 0, -sum(o[0] for o in ops) % 1024, (own.t - sum(o[1] for o in ops)) % Q, c.sd), c.views[4])
        log = w.steps(procs, [new] + fifth[1:], 6, 8, lambda r, out: sds[GOOD] if r == 7 else b"")
        pk = log and Relying(w.net, w.desc).check(rec=c.rec, view1=c.views[1], sigs=[e["sig"] for e in log[8]])
        return bool(pk) and signs_alone(own, pk, w.net)

    def replant(w): return w.plant(w.snap[5], w.log[5], [e["body"] for e in w.log[7]])

    def made_up(w, coin):
        """Bodies for the good party with none of its values but the coin."""
        w.sd = w.net.rng.bytes(32)
        digests = lambda out: [next(out[j]["body"][places(j).index(m)] for j in HOLD[m] if j != GOOD) for m in places(GOOD)]
        return lambda view4: lambda r, out: {2: [], 4: coin, 7: w.sd}.get(r, digests(out) if r == 3 else padded(w.did, view4(), GOOD, 0, 0, w.sd) if r == 5 else b"")

    def other_view(w, first, coin, then=lambda: None):
        """Copies from before step 2 take other entries of step 1, show their openings, and run again from step 6."""
        procs = [x.clone() for x in w.snap[1]]
        body = w.made_up(coin)(lambda: procs[0].views[4])
        log = w.steps(procs, first, 2, 5, body)
        if not log:
            return False
        then()
        snap = [x.clone() for x in procs]
        more = w.steps(procs, log[5], 6, 7, body)
        return bool(more) and w.plant(snap, log[5], [e["body"] for e in more[7]])


def signs_alone(own, pk, net):
    mu = ml.message_hash(pk, b"never approved")
    for _ in range(200):
        sig = ml.stock_attempt(own, mu, net.rng.integers(-(1 << 19) + 1, (1 << 19) + 1, (5, 256)))
        if sig:
            return ml.verify(pk, b"never approved", sig)
    return False


def after_step_8(net): return Group(net).go(8).fall().replant()
def run_bytes_in_request(net): return (b := net.rng.bytes(32)) and Group(net).go(8, fresh=b).fall([b]).replant()
def run_form_in_request(net): return Group(net).go(8, form="bound").fall().replant()


def known_run_bytes(net):
    w, b = Group(net), net.rng.bytes(32)
    w.runs[GOOD].supply.append(b)
    return w.go(8).fall([b]).replant()


def older_run_image(net):
    w = Group(net)
    old = w.runs[GOOD].clone()
    return w.go(8).fall(ahead({x for x in (old.source, w.runs[GOOD].source) if x}, 32)).replant()


def run_again(net, how):
    """The bytes of the run repeat unseen, at an older image while the party stands or at the party after its fall."""
    w, b = Group(net), net.rng.bytes(32)
    g, old = w.runs[GOOD], w.runs[GOOD].clone()
    g.supply.append(b)
    w.go(8)
    if how == "after":
        g.supply.append(b)
        return w.fall([g.draw(32)]).replant()
    old.supply += [b] if how == "repeat" else []
    old.start()
    return w.fall(old.fall()[0]).replant()


def after_step_7(net, how):
    w = Group(net).go(7)
    g, c = w.runs[GOOD], w.runs[0].clone()
    if how == "timer":
        g.tick()
    if how == "abort":
        g.take(entries=[c.send(7, net.rng.bytes(32), c.views[-1])] + w.log[7][1:])
    return w.fall().replant()


def keys_in_request(net):
    w = Group(net).go(8).fall()
    w.vks = w.snap[5][0].vks[:GOOD] + [w.false_key()]
    fifth = w.log[5][:GOOD] + [w.for_good(5, w.log[5][GOOD]["body"], w.snap[5][0].views[4])]
    return w.plant(w.snap[5], fifth, [e["body"] for e in w.log[7]])


def swapped_key(net):
    """While the good party stands, copies take its entry of step 1 with another run key."""
    w = Group(net).go(8)
    e, vk = w.log[1][GOOD], w.false_key()
    key = w.key

    def then():
        w.fall()
        w.key = key
    return w.other_view(w.log[1][:GOOD] + [dict(body={**e["body"], "vk": vk}, sig=e["sig"])], w.log[4][GOOD]["body"], then)


def new_entry(net):
    """After the fall, copies from before step 2 take a new entry of step 1 at the place of the good party."""
    w = Group(net).go(8).fall()
    coin, cts = net.rng.bytes(32), [net.rng.bytes(32) for _ in REST]
    body = dict(com=H("coin-commitment", [w.did, GOOD, cts, coin]), cts=cts, vk=w.false_key())
    return w.other_view(w.log[1][:GOOD] + [w.for_good(1, body, w.did)], coin)


def new_seeds(net):
    """After the fall the corrupt party deals other seeds under the known salt. True if a copy loads a record on them."""
    w = Group(net).go(8).fall()
    c = w.snap[1][0].clone()
    c.dealt = {m: net.rng.bytes(32) for m in c.dealt}
    second = [c.take(entries=w.log[1])] + w.log[2][1:]
    procs = [c] + [x.clone() for x in w.snap[2][1:]]
    log = w.steps(procs, second, 3, 8, w.made_up(w.log[4][GOOD]["body"])(lambda: c.views[4]))
    return bool(log) and procs[1].salt == w.runs[1].salt and procs[1].seeds != w.runs[1].seeds


def repeated_run(net):
    """All sources repeat the 32 bytes of a run, that of the good party unseen. True if its two bodies differ and the salt of the second run is known before step 2.
    Under the rule the salt is known too, but the two bodies are equal, so the party counts as hit."""
    w, b = Group(net), [net.rng.bytes(32) for _ in range(N)]
    for x in w.runs:
        x.supply.append(b[x.i])
    old = w.go(4).log
    w.log, w.runs = {}, [Run(net, w.desc, i, x) for i, x in enumerate(w.seed)]
    for x in w.runs:
        x.supply.append(b[x.i])
    w.go(1)
    guess = H("salt", [w.did, D("view", w.did, 1, w.log[1]), [e["body"] for e in old[4]]], 96)[:64]
    for r in range(2, 6):
        w.log[r] = [x.take(entries=w.log[r - 1]) for x in w.runs]
    return old[1][GOOD]["body"] != w.log[1][GOOD]["body"] and guess == w.runs[GOOD].salt


def short_key(net):
    """The corrupt party lists a run key of another length, under which it can sign."""
    w = Group(net).go(1)
    c = w.runs[0]
    net.sks[b"short"] = c.rk
    w.log[1][0] = c.send(1, {**c.body, "vk": b"short"}, w.did)
    for r in range(2, 9):
        w.log[r] = [x.take(entries=w.log[r - 1]) for x in w.runs]
        w.snap[r] = [w.runs[j].clone() for j in REST]
        if not all(w.log[r]):
            return False
    return w.fall().replant()


def own_certificate(net):
    w, own = Group(net), ml.Key(net.rng)
    rec, view1, ks = record(own.rho, own.t, np.zeros((11, 256), np.int64), bytes(64), w.did, [bytes(64)] * N, "variant"), net.rng.bytes(64), [net.pair("sig") for _ in range(N)]
    pk = Relying(net, w.desc).check(rec=rec, view1=view1, sigs=[net.sign(k[0], w.did, kid_of(w.did, view1, rec), 8, j, b"") for j, k in enumerate(ks)], ids=[k[1] for k in ks])
    return bool(pk) and signs_alone(own, pk, net)


def certificate(net):
    w = Group(net).go(9)
    return w, all(w.log[9]) and Relying(net, w.desc).check(**w.log[9][0])


def refused_certificate(net): return (x := certificate(net)) and all(x[0].log[9]) and not x[1]


def honest_key(net):
    w, pk = certificate(net)
    return bool(pk) and signs(net, w.runs[0].rec, {x.i: Signer(net, x.rec, x.i, x.seeds) for x in w.runs})
