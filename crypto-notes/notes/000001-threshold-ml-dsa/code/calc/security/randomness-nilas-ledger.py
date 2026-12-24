"""What a ledger of Nilas that is spent more than once costs: copies and returns that hold no open nonce, with fresh sources, and steps that are not atomic, against the parties of _nilas_rules.py.

Run: python3 randomness-nilas-ledger.py   (about two minutes)

The leak is the sum of |c|^2 over the answered challenges at the fullest root, in budgets B. A process answers until its first refusal.
Part 1 runs at the row for 17 signers, with 16 of them corrupt, and estimates the share from the responses. Part 2 has three signers on the budget and cap of the last row.
"""
import math

from _nilas_fast import *

sys.path.insert(0, str(NOTE / "code" / "calc" / "short-keys"))
rule = importlib.import_module("_rows")


def together(h, run, calls):
    """Requests that reach one run at the same time. Atomic steps serve them in turn. Else each reads counters and ledger as they stood before, and the last write stays."""
    r, out = h.mem.runs.get(run), []
    state = lambda: {f: getattr(r, f) for f in ("made", "revealed", "answered", "ledger")}
    if not r or h.net.keeps("atomic steps"): return [call() for call in calls]
    before = last = state()
    for call in calls:
        vars(r).update(before)
        out.append(call())
        last = state() if out[-1] else last
    vars(r).update(last)
    return out


def drain(g, k, who, old=None, width=1):
    """Sessions at the processes in who, width at a time, until one refuses. At all other places the request lists old commitments, whose openings are known. It gives the sums for each process."""
    row, A, sums, mu = g.row, A_of(DOMAIN), {i: Sums() for i in who}, R.mu_of(H(k.pk, 64), b"", b"m")
    old = old or {i: own_nonce(g.net, row, k.kid, i) for i in k.S if i not in who}
    def ask(xs, field, call):
        for i in who:
            for x, out in zip(xs, together(who[i], k.run, [lambda x=x: call(who[i], x) for x in xs])): getattr(x, field)[i] = out
        return all(None not in getattr(x, field).values() for x in xs)
    while True:
        xs = [Obj(name=g.name(), salt=g.net.fresh(32), made={i: old[i].made if i in old else None for i in k.S}, ops={i: old[i].op if i in old else None for i in k.S}, z={}) for _ in range(width)]
        if not ask(xs, "made", lambda h, x: h.commit(k.by, k.run, x.name)): return sums
        for x in xs:
            x.F, (x.g, x.total) = [m[:64] for m in x.made.values()], nonce_sum(row, k.kid, mu, x.made.values(), x.salt)
            for h in who.values(): h.approve(k.run, b"", b"m")
        if not ask(xs, "ops", lambda h, x: h.reveal(k.by, k.run, x.name, reveal_request(row, x.salt, x.F, x.total, b"", b"m"))): return sums
        whole = ask(xs, "z", lambda h, x: h.answer(k.by, k.run, x.name, b"".join(x.ops.values())))
        for x in xs:
            c = challenge(DOMAIN, row, k.kid, k.S, mu, x.salt, x.F, x.total, x.ops.values())[1][3]
            for i in (i for i in who if x.z[i]):
                w = Dec((unpack(x.made[i][64:], row.bw) - unpads(k.kid, i, x.ops[i], row)[1]) % (1 << row.bw), row.bw)
                sums[i].add(A, k.t[i], c, response(x.z[i], row), X(x.g[k.S.index(i)], w))
        if not whole: return sums
def leak(g, *sums): return sum(s.weight() for s in sums).max() / g.row.B


check("the compiled loops agree with the reference, and the hosts with the vector file", agrees())

# ---- part 1 ----
g = Group(Net(0), 17, bad=range(2, 18))
k, row = g.key(), g.row
def branch(n): g.net.rng.seed("branch %d" % n); g.net.names = n + 1 << 32; return drain(g, k, {1: g.host[1].twin()})[1]
with multiprocessing.get_context("fork").Pool(4) as pool: branches = pool.map(branch, range(16), 1)
s1 = g.host[1].secret(k.run).s1
s2, prior, y2 = centre(k.t[1] - matvec(A_of(DOMAIN), s1), Q), rule.width(row.us2), rule.width(row.uy2)
rms = lambda v: float(np.sqrt((v ** 2).mean()))
print("17 signers, copies of one after Finish. Branches: sessions, leak; error on s2 of the estimate that weighs in the width of a share, by the rule with rounding, the width in the proof; error of least squares, by the rule")
near = []
for E in (1, 2, 3, 4, 8, 16):
    total = sum(branches[1:E], branches[0])
    best, plain = rms(total.estimate(row.v0 / prior ** 2)[L:] - s2), rms(total.estimate()[L:] - s2)
    want, law, proof = (1 / prior ** 2 + 49 * total.n / row.v0) ** -0.5, math.sqrt(row.v0 / (49 * total.n)), rule.posterior(prior, y2, E * row.B)
    near.append(abs(best / want - 1) < 0.05 and abs(plain / law - 1) < 0.05 and best > proof and E * 0.95 < leak(g, total) <= E)
    print("%2d: %5d, %5.2f; %.2f, %.2f, %.2f; %.2f, %.2f" % (E, total.n, leak(g, total), best, want, proof, plain, law))
check("each branch spends a whole budget, and both errors follow their rules within 5% and lie above the width in the proof", all(near))
more = drain(g, k, g.host)[1].n, drain(g, k, g.host)[1].n
check("control, no copy: one process answers %d sessions and then %d" % more, more[0] > 2000 and more[1] == 0)
for text, error in (("five fixed polynomials of s2", 0.1445), ("the 1,280 surest coefficients of s2", enough())):
    need = row.v0 / (49 * error ** 2)
    print("scaled: rounding %s passes with chance 1/2 at the error %.4g, after 2^%.1f sessions, or %d ledgers" % (text, error, math.log2(need), round(need * 16 / total.n, -2)))

print("the width in the proof is %s at 2, 4 and 8 budgets, and under a stock key's 2.58 from %d on"
      % (", ".join("%.1f" % rule.posterior(prior, y2, E * row.B) for E in (2, 4, 8)), next(E for E in range(1, 99) if rule.posterior(prior, y2, E * row.B) < (20 / 3) ** 0.5)))


# ---- part 2 ----
def small(net, bad=(), counts=False): g = Group(net, 3, bad=bad, counts=counts, B=13600, L=277); return g, g.key()
def branches_of(g, places, event): return [{i: h.twin() if event and i in places else h for i, h in g.host.items()} for _ in range(3)]
def beside_two(net, event):
    g, k = small(net, (2, 3))
    return leak(g, *[drain(g, k, who)[1] for who in branches_of(g, [1], event)[:2]]) > 1.7
def all_three(net, event):
    g, k = small(net)
    runs = [drain(g, k, who) for who in branches_of(g, [1, 2, 3], event)]
    return min(leak(g, *[r[i] for r in runs]) for i in k.S) > 2.5
def beside_good(net, event):
    """Three branches of signers 1 and 2 sign with the one process of signer 3, and go on beside an old commitment of signer 3 once it refuses."""
    g, k = small(net)
    s = g.session(k, b"m")
    old, runs = {3: Obj(made=s.b.made[2], op=s.ops[3])}, []
    for who in branches_of(g, [1, 2], event): runs += [drain(g, k, who), drain(g, k, {i: who[i] for i in (1, 2)}, old)]
    return leak(g, *[r[1] for r in runs]) > 2.5 and 0.9 < leak(g, *[r[3] for r in runs[::2]]) <= 1
def raced(net):
    g, k = small(net, (2, 3))
    return leak(g, drain(g, k, g.host, width=2)[1]) > 1.5
def returns(net):
    g, k = small(net, (2, 3), True)
    image, runs = g.host[1].snapshot(), []
    for _ in range(3): runs.append(drain(g, k, g.host)[1]); g.host[1].restore(image)
    return leak(g, *runs) > 2.5
table([
    ("beside two corrupt signers the ledger counts twice: a leak above 1.7", ("one copy", "no copy"), beside_two),
    ("nobody corrupt, three branches: a leak above 2.5 on each share", ("all are copied", "no copy"), all_three),
    ("three branches beside a good signer: a leak above 2.5 on share 1, and within 1 on the good share", ("signers 1 and 2 are copied", "no copy"), beside_good),
    ("Commit, Reveal and Answer each run two at a time and lose every second count and charge: a leak above 1.5", "atomic steps", raced),
    ("two returns at a host with a store of counts: a leak above 2.5", "count at reveal", returns),
])

end()
