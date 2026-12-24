"""A run of Nilas that answers on a nonce which another run has bound (specs/nilas.md, Answer, line 1), against the parties of _nilas_rules.py.

Run: python3 attacks-nilas-foreign-nonce.py   (about six minutes on four cores)

Party P is honest. The target key has three signers, and the other two and the coordinator are corrupt. P also stands at the last place of a second list with threshold 128, whose other keys are strings of the adversary, and the adversary makes helper keys there.
At a Reveal in a helper run, which P's application approves for the helper key, the first three digests are commitments of the adversary under the name of the target key. The adversary then names the target run and this bound nonce in Answer.
The target run reads three openings, none of them P's, and answers with its share on the narrowest nonce of Table 1. It has made no Reveal, so the count of open sessions falls below zero and line 5 passes each time.
Two rules of the specification bar the move, each alone: the test in line 1, and the duty of the host to look a nonce up only among those of the named run. The crate also refuses once its run has answered as often as it has revealed. The move needs a second list with a larger threshold, a place in its signer set past the threshold of the target, and a target that reads the longer request line by line: it hashes all 128 digests, opens the first three and reduces the sum to its own width. All sizes are those of the specification.
The coordinator knows the public share t and each rounded image w, so a response gives a noisy c s2. Least squares estimates s2, and its 1,280 surest coefficients give s1 by linear algebra.
The long play runs in jobs of 45 helper keys on four workers, and each job starts from the target run as Finish left it. This changes no reply: a response does not read the ledger, and line 5 passes at any count, since no charge exceeds what a closed session gives back. Its control is the short play under all rules.
"""
import math

from _nilas_fast import *

BOTH = "run bound the nonce, nonces stay with their run"


class Play:
    def __init__(p, net):
        p.net, p.g = net, Group(net, 3, bad=(2, 3))
        p.k, p.P, p.A = p.g.key(), p.g.host[1], A_of(DOMAIN)
        p.lst = read_list(net, write_list(128, [net.fresh(1952) for _ in range(127)] + [p.P.pk]))
        p.P.supply(p.lst, 128)
        p.S, p.ops = bytes(range(1, 129)), [net.fresh(48) for _ in range(127)]
        p.F = [opens(p.lst, i + 1, op)[0] for i, op in enumerate(p.ops)]
        p.open = [net.fresh(48) for _ in p.k.S]  # three openings under the name of the target key, for all sessions
        p.head = [unpads(p.k.kid, i, op, p.g.row)[0] for i, op in zip(p.k.S, p.open)] + [bytes(64)] * 124

    def helper(p, sums):
        """One helper key, and all the Reveals that it allows."""
        P, row, run, salt = p.P, p.lst.row, p.g.name(), bytes(32)
        offer = P.offer("lead", run, p.lst.lid, rho_of(DOMAIN))
        F, zero = p.F + [offer[:64]], np.zeros((K, 256), np.int64)
        ops = p.ops + [P.open("lead", run, open_request(p.lst, p.S, F, salt, zero))]
        P.finish("lead", run, b"".join(ops))
        kid = R.key_id(p.lst, p.S, F, salt, TERMS)
        mu = R.mu_of(H(key_of(DOMAIN, R.OpenSum("share", p.lst.lid, p.S, F, ops, turn(kid, 128), zero, 0)), 64), b"", b"for the helper key")
        for _ in range(row.L):
            made = P.commit("lead", run, name := p.g.name())
            F = p.head + [made[:64]]
            g, (_, _, _, c) = challenge(DOMAIN, p.g.row, p.k.kid, p.k.S, mu, salt, F, zero, p.open)  # known before the Reveal
            P.approve(run, b"", b"for the helper key")
            op = P.reveal("lead", run, name, reveal_request(row, salt, F, zero, b"", b"for the helper key"))
            if z := P.answer("lead", p.k.run, name, b"".join(p.open)):
                w = Dec((unpack(made[64:], row.bw) - unpads(kid, 128, op, row)[1]) % (1 << row.bw), row.bw)
                sums.add(p.A, p.k.t[1], c, response(z, p.g.row), X(g[0], w))
        return sums


def past_the_budget(net):
    """The answered challenges pass the budget of the target key at each root, with no Reveal in its run."""
    p, sums = Play(net), Sums()
    for _ in range(20): p.helper(sums)
    return sums.n == 20 * p.lst.row.L and sums.weight().min() > p.g.row.B and p.P.secret(p.k.run).revealed == 0


def work(job):
    LONG.net.rng.seed("worker %d" % job)
    LONG.net.names, sums = job + 1 << 32, Sums()
    LONG.P.restore(FINISHED)
    for _ in range(KEYS): LONG.helper(sums)
    return sums


check("the compiled loops agree with the reference, and the hosts with the vector file", agrees())
table([("5,540 answers pass the budget at each root, with no Reveal in the target run", BOTH, past_the_budget)], 2)

LONG, KEYS = Play(Net(0, BOTH.split(", "))), 45
FINISHED, k, row, v0 = LONG.P.snapshot(), LONG.k, LONG.g.row, LONG.lst.row.v0
true1 = LONG.P.secret(k.run).s1
true2 = centre(k.t[1] - matvec(LONG.A, true1), Q)
print("rule: after m responses least squares on s2 has the error sqrt(%d / (49 m))" % v0)
total, law, found = Sums(), [], None
with multiprocessing.get_context("fork").Pool(4) as pool:
    for job, sums in enumerate(pool.imap(work, range(100)), 1):
        total = total + sums
        if job & job - 1 and job % 4: continue
        s2, rule = total.estimate()[L:], math.sqrt(v0 / (49 * total.n))
        error = float(np.sqrt(((s2 - true2) ** 2).mean()))
        law.append(abs(error / rule - 1) < 0.08)
        s1 = first_part(LONG.A, k.t[1], s2) if rule < 0.26 else None
        short = s1 is not None and 0 < R.size(s1) < 1000  # the adversary sees its success
        print("%7d responses from %4d helper keys: leak %5.1f budgets, error %.3f, by the rule %.3f, rounded right %4d of 1536, share %s"
              % (total.n, job * KEYS, total.weight().min() / row.B, error, rule, (np.rint(s2) == true2).sum(), "found" if short else "not found" if s1 is not None else "not tried"), flush=True)
        if short: found = s1; pool.terminate(); break
check("the error follows the rule within 8%% at all %d sizes" % len(law), all(law))
check("the share equals the true one after %d responses" % total.n, same(found, true1))
check("with the two corrupt shares it signs a message that nobody approved", found is not None and forged(LONG.g, k.cert, found + k.own[2] + k.own[3]))
print("by the rule, the chance 1/2 takes %d responses for the surest coefficients (error %.3f) and %d for five fixed polynomials (error 0.1445)"
      % (round(v0 / (49 * enough() ** 2), -4), enough(), round(v0 / (49 * 0.1445 ** 2), -4)))
end()
