"""The play on long pieces in the forms of Rime whose coordinator judges responses.

T - 1 parties are corrupt, and all of them sign. Each that deals a piece which only corrupt parties hold adds a long vector to it, lists the
image of the sum, and skips its key check. All long vectors point one way. In a session the cheaters draw honest nonces,
excuse each attempt whose coin allows it, and respond on the others. The honest signer and the coordinator run the reference."""
from functools import partial
from multiprocessing import Pool

from _rime_judged import *


def lengthen(corrupt, S, shape, energy, P, rho, own, read):
    """energy is the squared length of c times the long vector in each part, over that of the dealer's nonce, where
    the second part counts the rounding of cells too (variance 2^26 / 12). The vector has
    normal values at all places, but for a spike, whose first part has one value."""
    way = np.random.default_rng(1).normal(size=P.n1 + P.n2)
    if shape == "spike":
        way[:P.n1] = np.eye(1, P.n1)[0] * P.n1**.5
    for j in corrupt:
        U = [U for U in core.dealt(P, j) if set(range(1, P.N + 1)) - set(U) <= corrupt]
        if U:
            V = P.place(j, S).V
            size = np.repeat([(energy[0] * 32 * V / P.dsa.tau)**.5, (energy[1] * (V + 5592406) / P.dsa.tau)**.5], [P.n1, P.n2])
            own[U[0]] = own[U[0]] + np.rint(size * way).astype(np.int64)
    return {}


def forced_only(outcome, place, E, Q, blur, U, R, *more): return open_form.RESPOND if U < place.phi else open_form.EXCUSE


@cache
def spoiled(byte, T, N, shape, energy):
    return crooked(byte, T, N, frozenset(range(1, T)), "long", (), partial(lengthen, frozenset(range(1, T)), tuple(range(1, T + 1)), shape, energy))


def play(job):
    """One session. Party T is honest. With spread unset, the test Spread of the open form is dropped, at the coordinator and in (V21). The clear form runs in mode 0."""
    byte, T, N, shape, energy, spread, n = job
    key = spoiled(byte, T, N, shape, energy)
    xs = {i: signer(key, i) for i in range(1, T + 1)}

    def carry(step, i, request, call):
        if i == T or step != 4:
            return call(request)
        with changed("outcome", forced_only), skips("the responses are aligned"):
            return call(request)
    with skips(*[] if spread else ["the responses are aligned"]):
        kind, named = judged(xs, b"approved", f"long/{byte}/{T}/{N}/{n}", carry=carry)[1]
    return kind + (" cheater" if set(named) - {T} else " honest" if named else "")


def table(rows):
    """rows holds words, the first six fields of a job and the number of sessions."""
    jobs = [(*row, n) for _, *row, count in rows for n in range(count)]
    with Pool() as pool:
        done = dict(zip(jobs, pool.map(play, jobs, 1)))
    print("suite | T of N | pieces of the cheaters | sessions | signed | failed, nobody named | failed, the honest party alone is a suspect | failed, a cheater is a suspect | a cheater is convicted")
    for words, *row, count in rows:
        ends = [done[(*row, n)] for n in range(count)]
        print(f"{row[0]} | {row[1]} of {row[2]} | {words} | {count} |", " | ".join(str(ends.count(k)) for k in ("signed", "failed", "failed honest", "failed cheater", "convicted cheater")))
        assert "convicted honest" not in ends
