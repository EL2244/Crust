"""Graupel with no state, in its plain form: one mask of v under many challenges gives the products of nonce and key, and these give the key.

Run: python3 randomness-graupel-replays.py   (about two minutes on four cores)
Parties: those of _graupel.py at 2 of 3, on the ring of six components, which the move does not read. A party's string is
a PRF value on the message under its coin key, so each step is a function of the keys and the transcript, and a replay
repeats block, dither and openers. A clone after P3 stands for a replay up to that step. Nobody is corrupt.
Move: for each approved message one true run gives signatures. Then the coordinator replays the attempts that signed,
each time with another sum of bodies, up to R2 alone. No second response is used.
  1. Differences of v give Gamma and u by elimination, as in _graupel_repeat.py. The counts are those of this method.
  2. One signature and t give x up to the dither, and u = sum_{j<5} x[j] s[j]* + 6 sum_{j>=5} x[j] s[j]* gives s2 by least squares.
     A s1 = t - s2 on the surest values gives s1.
Control: parties with state, as specified, refuse a second reply to P3.
"""
from multiprocessing import Pool

from _graupel import *
from _graupel_repeat import PRIME, observe, products

deal, S, MESSAGES = Deal(2, 3, "replays", 6), [1, 2], 9


def replays(m, count, state=False):
    """The true run on message m, and for the attempts that signed c and v of each replay."""
    message, co = b"approved %d" % m, Coordinator(deal.group)
    derived = lambda i: lambda n: PRF(deal.records[i]["ck"], "no state", message).read(n)
    parties = {i: deal.party(i, source=None if state else derived(i)) for i in S}
    task = co.task(1, S)
    three = each(parties, "P3", co.relay(each(parties, "P2", co.relay(each(parties, "P1", task)))))
    again = lambda: parties if state else {i: p.clone() for i, p in parties.items()}
    run = again()
    each(run, "End", co.after_P3(three))
    true = observe(co, deal.t, *session(co, run, range(7), message))
    J = [j for j in true if true[j][2] is not None]
    runs = [{j: true[j] for j in J}]
    for n in range(count if J else 0):
        run = again()
        each(run, "End", co.after_P3(three, lambda j, body: body + uniform(G("shift", n, j), W_MOD, 1536)))
        v = co.after_R2(each(run, "R2", co.after_R1(each(run, "R1", co.request(J, b"", message), b"", message))))
        runs.append({j: [co.picked[j][3], v[j], None] for j in v})
    return runs


try:
    replays(0, 1, state=True)
    stop = None
except Refuse as refused:
    stop = str(refused)
report("control", f"parties with state stop at {stop}; a second challenge on one mask", stop != "order")

with Pool(4) as pool:
    seen = pool.starmap(replays, [(0, 400)] + [(m, 260) for m in range(1, MESSAGES)])
j = min(seen[0][0])
alone = [r for r in seen[0] if j in r]
least = next(n for n in range(380, 400) if products(alone[:n], [j]))
u, gamma = products(alone[:least], [j])
report("play", f"{least} challenges on one attempt, as many as there are unknowns, give Gamma from place 1 on", (gamma == deal.secret["Gamma"][1:]).all())

twist = np.exp(1j * np.pi * np.arange(256) / 256)
x, y, won = [], [], False
for m, runs in enumerate(seen, 1):
    for j, (c, _, view) in runs[0].items():
        mine = [r[j] for r in runs if j in r][:257]
        rows = np.array([a[0] - c for a in mine[1:]])
        d = np.array([int(centred(a[1] - mine[0][1], P4)) + int((block.e_of(a[0]) - block.e_of(c))[1:] @ gamma) for a in mine[1:]])
        rank, agree, u = solve(-40 * rows, d, PRIME)
        if rank == 256:
            x.append(np.fft.fft(view * twist) * np.array([1] * 5 + [6] * 6)[:, None])
            y.append(np.fft.fft(centred(u, PRIME) * twist))
    if len(x) > 11 and not won:
        fit = np.array([np.linalg.lstsq(np.array(x)[:, :, k], np.array(y)[:, k])[0].conj() for k in range(256)]).T
        s = (np.fft.ifft(fit) / twist).real
        wrong = np.rint(s) != deal.secret["s"]
        won = forges(deal.pk, s1_from_surest(deal.pk, deal.t, s[5:]))
        print(f"{m} messages, {len(x)} nonces under 257 challenges each: wrong values of s1 {wrong[:5].sum()}, of s2 {wrong[5:].sum()}")
report("play", "the surest values of s2, then s1 from t, and a forgery for the stock verifier", won)
