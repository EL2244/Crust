"""Masks in the place of seals: what section 1 of proofs/resets-general.md says beside its table of traps.

Run: python3 randomness-masks-limits.py
Models: the masked form of the compiler of _compiler.py, whose head says what is real, over a toy signer on sums. The key is
shared at degree h - 1. Round 1 sends w = A y + e and round 2 sends y + c times the weighted share, both under masks. Unless a
play says otherwise there are three signers: party 0 is corrupt, party 1 is copied and party 2 is good. A share counts if it
equals the true one, and a forgery if the stock verifier takes it. Each line holds on five seeds.
The lines on blame show one test that names a liar on clear messages and names nobody under masks. They do not show that no test can.
"""
from _compiler import *

M = b"approved"


class Sums(Signer):
    """plan names the kind of each round. A round of kind z takes a sum w and its senders. sigma is the deviation of one more field."""

    def __init__(self, plan="wz", sigma=0):
        super().__init__()
        self.plan, self.rounds, self.sigma = plan, len(plan), sigma

    def deal(self, rng, n, form):
        key = Key(rng)
        poly = [key.s1] + [rng.integers(0, Q, (L, N)) for _ in range(form.h - 1)]
        self.width = 1.2e5 / n**0.5
        return key, [sum(a * pow(j + 1, k, Q) % Q for k, a in enumerate(poly)) % Q for j in range(n)]

    def taggers(self, r, S, common):
        return common["senders"] if common else S

    def size(self, p, r, common):
        return 4 * N * (K if self.plan[r - 1] == "w" else L)

    def fits(self, p, r, common, private):
        """h or more senders of the list, each once. Only senders are asked, so a later try has fewer senders."""
        if r == 1 or not isinstance(common, dict) or set(common) != ({"senders", "w"} if self.plan[r - 1] == "z" else {"senders"}):
            return r == 1 and common is None
        senders = list(common["senders"])
        return senders == sorted(set(senders) & set(p.mem["session"]["S"])) and len(senders) >= p.form.h and p.i in senders

    def public(self, p, r, common, private):
        if r == 1:
            return super().public(p, r, common, private)
        return dict(challenge=challenge(self.mu(p, p.mem["session"]["state"]["message"]), high(common["w"]))[0]) if self.plan[r - 1] == "z" else {}

    def run(self, p, r, common, private, public, coins):
        state = p.mem["session"]["state"]
        if self.plan[r - 1] == "w":
            self.nonce(p, coins)
            return state["w"]
        state["z"] = (state["y"] + mul(sample_in_ball(public["challenge"]), p.store["piece"]) * weight(common["senders"], p.i)) % Q
        return state["z"]


weight = lambda senders, i: lagrange([j + 1 for j in senders], 0)[list(senders).index(i)]
mask = lambda key, i, j, node, rows, label="": (1 if i < j else -1) * uniform(*([label] if label else []), key, min(i, j), max(i, j), node, rows=rows)


class More(Process):
    """Round 2 with one more field, or with the response as a private message to party 0, and a step for disputes."""

    CALLS = Process.CALLS + ("after_echo", "dispute", "show_field")

    def enter(self, common=None):
        out, f, z = super().enter(common), self.form, self.mem["session"]
        if not out or z["round"] != 2:
            return out
        pairs = {j: k["out"] for j, k in z["keys"].items()}
        if f.base.sigma:  # a s + e for a public a that the first node fixes, with e from the coins of this node
            field = mul(uniform("a", z["name"], rows=1), self.store["piece"][:1]) + gauss(generator(self.coins(), "noise"), f.base.sigma, 1)
            if f.field == "dispute":
                z["held"] = field % Q
            elif f.field == "echo":
                z["held"], out["tags"] = field % Q, {j: f.tag(k, self.i, j, z["node"]) for j, k in pairs.items()}
            else:
                out["field"] = (field + sum(mask(k, self.i, j, z["node"], 1, "field") for j, k in pairs.items() if f.field == "mask")) % Q
        if f.field == "private":
            entry = z["state"]["z"] + (uniform("to party 0", self.store["inner"][0], self.i, z["node"], rows=L) if self.i else 0)
            gate = lambda o, j: mask(pairs[j], self.i, j, z["node"], L, f"gate {o}") * f.keeps("gates")
            out["masked"] = {o: (entry + sum(gate(o, j) for j in pairs) if o == self.i else gate(o, o)) % Q for o in z["S"]}
        return out

    def after_echo(self, tags):
        z = self.mem["session"]
        return z["held"] if all((j, self.form.tag(k["inn"], j, self.i, z["node"])) in tags for j, k in z["keys"].items()) else None

    def show_field(self):
        """A dispute that needs no echo."""
        return self.mem["session"]["held"] if self.form.field == "dispute" else None

    def dispute(self, j):
        z, shows = self.mem["session"], self.form.shows
        return {"key": z["keys"][j]["out"], "mask": mask(z["keys"][j]["out"], self.i, j, z["node"], L)}.get(shows)


def world(seed, base, echo="mask", m=3, h=None, corrupt=(0,), field=None, shows=None, drop=()):
    form = Form(base, echo, m, h, drop=drop, process=More)
    form.field, form.shows = field, shows
    g = Game(seed, form)
    net = Net(g)
    P = {i: net.corrupt(i) if i in corrupt else g.start(i) for i in range(m)}
    g.approve(M, *P)
    net.begin(P, M, tuple(P))
    first = net.round(P, 1)
    return g, net, P, first if echo == "mask" else {i: rows(x) for i, x in first.items()}


ask = lambda w, senders=(0, 1, 2): dict(w=w % Q, senders=senders)
ball = lambda g, w: challenge(message_hash(g.pk, M), high(w % Q))


def signed(g, w, z):
    return g.yes(M, finish(g.A, g.t1, high(w % Q), *ball(g, w), centre(z))) is not None


def averaged(seed, sigma, field, count):
    """Copies meet false sums and the true one. It gives the least number of copies, in steps of 64, whose mean shows one polynomial
    of the share. The judge tells when this count is reached."""
    g, net, P, first = world(seed, Sums(sigma=sigma), field=field)
    w, a, got = sum(first.values()), uniform("a", H("open", g.pk, net.S, M, net.list), rows=1), []
    good = P[2].enter(ask(w))
    for n in range(count):
        twin = g.copy(P[1])
        out = twin.enter(ask(w + (n % 2) * g.adversary.integers(0, Q, (K, N)) if field == "echo" else g.adversary.integers(0, Q, (K, N))))
        if field == "echo":
            out["field"] = twin.after_echo([(2, good["tags"][1]), (0, g.form.tag(P[0].store["pair"][1], 0, 1, out["node"]))])
        elif field == "dispute":
            out["field"] = twin.show_field()
        elif field == "mask":
            out["field"] = out["field"] - mask(P[0].store["pair"][1], 1, 0, out["node"], 1, "field")
        got += [] if out["field"] is None else [out["field"]]
        if n % 64 == 63 and g.is_piece(1, divide(got[0] + np.rint(centre(np.array(got) - got[0]).mean(0)).astype(np.int64), a), row=slice(1)):
            return n + 1
    return None


def blame(seed, echo, how):
    """Nobody is copied, and the coordinator is honest. It holds an image A s + e of each share, and tests each message against it.
    It gives whether a signature came out, and the senders whose messages pass."""
    g, net, P, first = world(seed, Sums(), echo)
    w = sum(first.values())
    z = {i: x if echo == "mask" else rows(x) for i, x in net.round(P, 2, ask(w)).items()}
    if how == "false":
        z[0] = z[0] + g.adversary.integers(-99, 99, (L, N))
    if how == "silent":
        del z[0]
    image = lambda i: apply(g.A, g.stores[i]["piece"] * weight(net.S, i) % Q) + g.rng.integers(-ETA, ETA + 1, (K, N))  # from the dealer, for the weighted share
    fits = lambda i: np.abs(centre(first[i] - apply(g.A, z[i]) + mul(ball(g, w)[1], image(i)))).max() < 1 << 15
    return signed(g, w, sum(z.values())), tuple(i for i in z if fits(i))


def second_try(seed, plan):
    """No copy. Four signers, any three sign. Party 0 stays silent in round 2, and the other three try again."""
    g, net, P, first = world(seed, Sums(plan), m=4, h=3)
    w, rest = sum(first.values()), (1, 2, 3)
    z, own = sum(net.round(P, 2, ask(w, (0, 1, 2, 3))).values()), P[0].mem["session"]["state"]  # the play alone holds the term of party 0
    others = {i: P[i] for i in rest}
    w2 = w - own["w"] if plan == "wzz" else sum(net.round(others, 3, dict(senders=rest)).values())
    z2 = sum(net.round(others, len(plan), ask(w2, rest)).values())
    return signed(g, w2, z2), g.forges(quotient(z - own["y"], ball(g, w)[1], z2, ball(g, w2)[1]))


def shown(seed, shows):
    """A copy has answered a false sum. After round 2 the coordinator opens a dispute, and party 2 shows what it holds toward party 1."""
    g, net, P, first = world(seed, Sums(), shows=shows)
    w, got = sum(first.values()), []
    false, true = g.copy(P[1]).enter(ask(w + (1 << 20))), {i: p.enter(ask(w)) for i, p in P.items()}[1]
    opened = P[2].dispute(1)
    for out, x in ((true, w), (false, w + (1 << 20))):
        other = mask(opened, 1, 2, out["node"], L) if shows == "key" else -opened if shows else 0
        got += [out["masked"] - mask(P[0].store["pair"][1], 1, 0, out["node"], L) - other, ball(g, x)[1] * weight(net.S, 1) % Q]
    return g.is_piece(1, quotient(*got))


def private(seed, drop, honest=False):
    """Responses go to party 0 as private messages. A copy answers a false sum."""
    g, net, P, first = world(seed, Sums(), field="private", drop=drop)
    w, keys = sum(first.values()), P[0].store
    false, true = g.copy(P[1]).enter(ask(w + (1 << 20))), {i: p.enter(ask(w)) for i, p in P.items()}
    read = lambda o, slot, node: slot - (uniform("to party 0", keys["inner"][o], o, node, rows=L) if o else 0)
    z = {o: read(o, sum(x["masked"][o] for x in true.values()), true[o]["node"]) for o in P}
    if honest:
        return signed(g, w, sum(z.values()))
    other = read(1, false["masked"][1] - mask(keys["pair"][1], 1, 0, false["node"], L, "gate 1") * g.form.keeps("gates"), false["node"])
    return g.is_piece(1, quotient(z[1], ball(g, w)[1] * weight(net.S, 1) % Q, other, ball(g, w + (1 << 20))[1] * weight(net.S, 1) % Q))


for sigma in (4, 8):
    counts = [averaged(seed, sigma, "clear", 100 * sigma**2) for seed in range(5)]
    print(f"noise of deviation {sigma} on the node, the field in the clear: copies until a polynomial of the share shows: {counts}, which is {np.mean(counts) / sigma**2:.0f} times the square of the deviation", flush=True)
show("event", "deviation 4, the field shown in a dispute with no echo, 1,600 copies: a polynomial of the share", lambda s: averaged(s, 4, "dispute", 1600))
show("control", "deviation 4, the field under the mask, 1,600 copies", lambda s: averaged(s, 4, "mask", 1600))
show("control", "deviation 4, the field after the echo, 1,600 copies", lambda s: averaged(s, 4, "echo", 1600))
for echo, text in (("none", "messages in the clear"), ("mask", "masks")):
    for how in ("nobody lies", "false", "silent"):
        runs = [blame(seed, echo, how) for seed in range(5)]
        print(f"{text}, {dict(false='a false term of party 0', silent='party 0 silent').get(how, how)}: {sum(x[0] for x in runs)} of 5 runs sign; messages that pass the test: {sorted({x[1] for x in runs})}")
        assert any(x[0] for x in runs) == (how == "nobody lies") and {x[1] for x in runs} == {() if echo == "mask" else (0, 1, 2) if how == "nobody lies" else (1, 2)}
show("event", "a second try with fewer senders on the same nonces: forgery", lambda s: second_try(s, "wzz")[1])
show("control", "the second try draws new nonces", lambda s: second_try(s, "wzwz")[1])
print(f"the second try signs in {sum(second_try(s, 'wzz')[0] for s in range(5))} and in {sum(second_try(s, 'wzwz')[0] for s in range(5))} of 5 runs")
show("event", "a dispute shows a pair key: share", lambda s: shown(s, "key"))
show("control", "it shows the mask of the pair at the true node alone", lambda s: shown(s, "mask"))
show("control", "it shows nothing", lambda s: shown(s, None))
show("event", "a private message under a pad of the pair alone, to a corrupt receiver: share", lambda s: private(s, "gates"))
show("control", "the same ciphertext under gates", lambda s: private(s, ()))
print(f"under gates an honest run signs in {sum(private(s, (), True) for s in range(5))} of 5 runs")
