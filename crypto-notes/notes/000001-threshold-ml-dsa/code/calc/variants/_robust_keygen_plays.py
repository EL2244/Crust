"""Plays on rules for robust_keygen_inputs.py. Unless a play says otherwise, T = 3 of N = 4, f = 1, party 4 is corrupt, and parties 1 and 4 upload."""
from _robust_keygen_lead import *
from _smooth_keygen_plays import lll

TWO, THREE = dict(T=5, f=2, N=7, bad=(6, 7)), dict(T=7, f=3, N=10, bad=(8, 9, 10))
P0, P1 = PR


def play(move, /, *a, **k):
    def run(net):
        try: return move(net, *a, **k)
        except Stop: return False
    return run


def shift(x, F, part, by):
    x = {k: v.copy() for k, v in x.items()}
    x[F][part] = (x[F][part] + by) % MOD[F]
    return x


def whole(x, part, by):
    """Other integers, in all fields alike."""
    y = small(centred(x["m"], PM))
    y[part] += by
    return fields(y)


def at_row(row, delta, primes=(0, 1)):
    out = np.zeros((3, 2, 64), np.int64)
    out[row, list(primes)] = delta
    return out


def from_errors(r, j, e, row=1):
    """The key of a row, from the message of the one honest uploader j and its error."""
    M, part = halves(H("seed", r.kept["masked"]["m"][-3:]))[row, P1], AT[ROWS[row][0]]
    return centred(solve(M, M @ (r.key(r.own())[part] % P1) - r.kept["rows"][j][row, 1] + e, P1)[0], P1)


def killed(c):
    """A run in which all sign dead after the upload. Gives the run and the inputs that open."""
    r = Run(c).upload()
    sigs = r.deads(r.D)
    return r, r.masks(r.opens([i for i in r.D if i not in c.bad], sigs))


# plays on approvals, lists, votes and coins
def unasked(net): return Run(Committee(net, approve=False)).tests().finish()
def for_a_move(net): return Run(Committee(net, old=b"a sharing")).tests().finish()
def known_masks(net, shape={}, D=None, **k):
    r = Run(Committee(net, **shape, **k), D=D).tests()
    return r.finish(D) and r.shows(r.key(r.own())[AT["ok"]])


def both(c, r, accept, sigs_a, sigs_d, opener, **m):
    """A user trusts the key, and one member opens the inputs."""
    trusted = c.trusted(r.lie(r.reports(sigs_a, accept, **m.get("a", {}))))
    return trusted and r.shows(r.key(r.masks(r.opens([opener], sigs_d, **m.get("d", {}))))[AT["ok"]])


def long_list(net):
    c = Committee(net, N=5, bad=(5,))
    r = Run(c, M=[1, 2, 3, 4, 5]).tests().settle(passing=[1, 2, 5])
    return both(c, r, [1, 2], r.accepts(), r.deads([3, 4]) + r.forge("dead", [5]), 3)


def short_list(net): return Run(Committee(net, N=5, bad=(5,)), M=[1, 5]).tests().finish()


def twice(net, what):
    c = Committee(net)
    old, inputs = killed(c)
    r = Run(c).tests()
    if what == "inputs": x = r.key({**r.own(), 1: inputs[1]})[AT["ok"]]
    else: x = from_errors(r, 1, errors(H("seed", old.kept["masked"]["m"][-3:]), old.kept["rows"][1], small(centred(inputs[1]["m"], PM)))[1, 1])
    return r.finish() and r.shows(x)


def across(r):
    """Digits and digit sums of the claims across fields, less the masks of cheaters."""
    coin, lo = H(r.kept["coin 3"]["m"][KR:]), CUT[4]
    V = weights(r.net, r.sid, coin, halves(H("seed", r.kept["masked"]["m"][-3:])), r.p[4].tab, r.pr, projection(r.sid, H(r.kept["coin 2"]["m"])))
    return V[0][lo:, 128:208], centred(r.kept["sums"]["m"][lo:] - r.own()[4]["m"][N_][lo:], PM), V[1][4:]


def one_stream(net):
    r = Run(Committee(net)).tests()
    V, J, _ = across(r)
    E = np.concatenate([np.eye(28, dtype=np.int64)[:width(p)] for _, p in CLAIMS[4:]])
    return r.finish() and r.shows(centred(solve(np.c_[V, E], small(J % P0), P0)[0], P0)[:64])


def lowered(net):
    r = Run(Committee(net)).tests()
    _, J, w = across(r)
    return r.finish() and all((join(J[CUT[c] - CUT[4]:CUT[c + 1] - CUT[4]]) - w[c - 4] @ big(r.truth[128:128 + len(w[c - 4])])) % CLAIMS[c][1] == 0 for c in range(4, 10))


def kernel(r, coin): return solve(projection(r.sid, H(coin))[:, :64], np.zeros(KR, np.int64), P0)[1][0]
def one_coin(net):
    r = Run(Committee(net)).run()
    return r.upload(add=at_row(1, kernel(r, r.kept["masked"]["m"][-3:]), (0,))).project().finish() and r.false()


# plays on the tests of keys and inputs
def bad_bit(net, bits):
    net.bits = bits
    r = Run(Committee(net)).tests()
    s, sq = r.truth[AT["s"]], r.truth[AT["sk2"]]
    return r.finish() and (s @ s > KEYCAP or sq @ sq > NORMCAP)


def averaged(net):
    r = Run(Committee(net)).run()
    more = np.array([must(r.p[1].upload(via="coordinator"))["rows"][1, 1] for _ in range(2500)])
    r.upload()
    x = from_errors(r, 1, -np.rint(centred(more - r.kept["rows"][1][1, 1], P1).mean(0)).astype(np.int64))
    return r.project().finish() and r.shows(x)


def one_error(net):
    r = Run(Committee(net)).tests()
    M, rows, known = halves(H("seed", r.kept["masked"]["m"][-3:])), r.kept["rows"][1], r.key(r.own())
    C = (M[0, P1] - M[2, P1]) % P1
    sk = centred(solve(C, C @ (known[AT["sk"]] % P1) - rows[0, 1] + rows[2, 1], P1)[0], P1)
    return r.finish() and r.shows(from_errors(r, 1, rows[0, 1] + M[0, P1] @ ((sk - known[AT["sk"]]) % P1)))


def early_table(net):
    """Member 1 takes the true table and sends its share of the second coin. The others get a table with a false row that this coin does not see."""
    r = Run(Committee(net)).upload(to=[1, 4], until="coin 2")
    coin = r.peek("coin 2", 1)["m"]
    shift = at_row(1, kernel(r, coin), (0,))
    r.rows = (r.rows + shift) % np.array(PR)[:, None]
    for l in (2, 3): r.ask(l, "rows", rows=r.rows)
    r.p[4].tab[:], r.p[4].agreed = (r.p[4].tab + shift) % np.array(PR)[:, None], r.fields()["table"]
    return r.run().project().finish([2, 3, 4]) and r.false()


def other_matrix(net):
    """Member 3 runs a build that expands another matrix."""
    c = Committee(net)
    c.hosts[3].build = 1
    r = Run(c)
    name = "coin 2" if net.uses("t after the agreement") else "t"
    r.upload(until=name)
    if r.last[3].get("name") != name: raise Stop
    true, rho = at([1, 4], [dict(q=r.last[i]["body"]["q"]) for i in (1, 4)], 3)["q"], r.p[4].rho
    mine = solve((matrix(rho, 1) - matrix(rho))[:, :8], small((r.last[3]["body"]["q"] - true) % q), q)[0]
    s1 = at([3, 4], [dict(q=big(mine)), dict(q=r.p[4].pts["q"][64:72])], 0)["q"]
    return r.run([1, 2, 4]).project(to=[1, 2, 4]).finish([1, 2, 4]) and r.shows(centred(s1, q), "s")


def many_coins(net):
    r = Run(Committee(net)).upload()
    A, b = [], []
    for k in range(4):
        coin = H("picked", k)
        at_, sign = shuffle(net, r.sid, coin, 1)
        S = np.zeros((KR, KR), np.int64)
        S[np.arange(KR), at_[KR:2 * KR] - KR] = sign[KR:2 * KR]
        A.append(np.c_[projection(r.sid, coin)[:, :64], S])
        b.append(must(r.p[1].project(via="coordinator", coin=coin))["pr"][1])
    x = from_errors(r, 1, solve(np.concatenate(A), np.concatenate(b), P1)[0][:64])
    return r.project().finish() and r.shows(x)


def long_error(net, again=False):
    r = Run(Committee(net))
    far = 150 * (2 * net.rng.integers(0, 2, 64) - 1)
    r.upload(add=at_row(1, far))
    true = np.zeros((3, KR), np.int64)
    true[1] = projection(r.sid, H(r.kept["coin 2"]["m"]))[:, :64] @ far
    r.project(add=true)
    return (r.project() if again else r).finish() and r.false()


def false_row(net, row, primes, **pr):
    r = Run(Committee(net))
    return r.upload(add=at_row(row, net.rng.integers(1, P1, 64), primes)).project(**pr).finish() and r.false()


def early_sums(net, n=22, weight=2**20, K=40):
    """Member 1 takes the plain projections of a false row and sends its share of the third coin. The others get projections that meet the claims."""
    far = net.rng.integers(1, P0, 64)
    r = Run(Committee(net)).upload(add=at_row(1, far, (0,))).project(to=[1, 4], until="coin 3")
    coin, Pi = H(r.peek("coin 3", 1)["m"][KR:]), projection(r.sid, H(r.kept["coin 2"]["m"]))[:, :64]
    eq = [(p, b, int(b @ (Pi @ far % p) % p) * (p == P0)) for c, (_, p) in enumerate(CLAIMS[:4]) for b in [beta(r.sid, coin, c)[3:3 + KR]]]
    B = [[int(i == j) for j in range(n)] + [0] + [weight * int(b[i]) for _, b, _ in eq] for i in range(n)] + [[0] * n + [K] + [-weight * t for _, _, t in eq]]
    B += [[0] * (n + 1) + [weight * p * (j == i) for j in range(4)] for i, (p, _, _) in enumerate(eq)]
    v = must(next((v for v in lll(B) if abs(v[n]) == K and not any(v[n + 1:])), None))
    r.pr[1, :n] += np.array(v[:n]) * (v[n] // K)
    for l in (2, 3): r.ask(l, "sums", pr=r.pr)
    return r.run().finish([2, 3, 4]) and r.false()


def false_input(net, F, part, shape={}):
    r = Run(Committee(net, **shape), inputs=lambda r, j, x: shift(x, F, part, 1)).tests()
    return r.finish() and r.false()


def long_mask(net, part, size):
    """A long mask beside a false row. The cheater takes a long projection mask out of what it sends."""
    r = Run(Committee(net), inputs=lambda r, j, x: whole(x, part, size))
    return r.upload(add=at_row(1, net.rng.integers(1, P1, 64), (0,))).project(change=lambda j, pr: centred(pr, size)).finish() and r.false()


def long_alone(net, part, by, cut=None):
    """A long mask with no false row. It gives the test that refuses first, or none if the user trusts a key with a true table and true points."""
    r = Run(Committee(net), inputs=lambda r, j, x: whole(x, part, by)).upload().project(change=cut and (lambda j, pr: centred(pr, cut)))
    return "none" if r.finish() and not r.false() else next(rule for i, _, rule in net.refused if i == 1)
