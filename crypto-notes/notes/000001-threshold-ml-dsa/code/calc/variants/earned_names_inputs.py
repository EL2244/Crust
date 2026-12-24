"""Names for cheaters in Rime with earned responses, as messages between parties, for stock verifiers of ML-DSA-65 and ML-DSA-87.

Run: python3 earned_names_inputs.py   (about four minutes)

The processes are those of rime_earned_inputs.py with seats, fractions and a longer field for responses. The coordinator is honest, and its judge reads messages only.
It follows the chance that a session signs and charges each change to one party. Further lists follow the number of requests for responses. It names a party at 20 bits.
Each play frames an honest party, spoils sessions with nobody named, or shows a part of the key. It must fail under all rules and work with the rule of its row dropped.
Long plays draw attempts from a store of full sessions and draw the coins to keep and to flag again. The longer gap of the grids is ignored, and no admission runs.
Real: rings, grids, nonces, picks, Combine and the stock verifier, on rows of this toy. Ideal: dealt keys, links, the names of accounts and a clock of ticks.
In long plays no message travels, and a dropped rule on links, lengths or acts of the coordinator hands the move the value that would show.
"""
import sys

import numpy as np

import _earned_names_plays as plays
from _earned_names_parties import Scene, store
from _inputs_kit import controls

if __name__ == "__main__":
    ok, got, log = [], [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = plays.rows()
    controls(check, table, idle, plays.runs(got, [(41, 12), (43, 10), (3, 10), (2, 10), (42, 8)]), Scene)
    check("under all rules, false masked responses at 3 of 5 point at nobody", plays.masked(Scene(3)))
    print("sessions until the honest party is named, with the rule dropped (medians of three runs), and the most cheaters named by then:")
    for rule, _, ps in table[:9]:
        for p in ps:
            out = [p.run(Scene(30 + i, rule.split(", "))) for i in range(3)]
            print("   %-26s %d sessions; %d" % (rule.split(", ")[0][2:], np.median([x[1] for x in out]), max(len(x[2].named - {p.honest}) for x in out)))
    print("honest runs, with two processes for each party and restarts; mean value at the start with no drop, after keep bits, digits, challenges and flags, then the share that signs, and the largest W in bits:")
    for x in got:
        print("   ML-DSA-%d, %d of %d, M %g, K %d, D %d: %d of %d pass the stock verifier, %d sessions opened for credit, %d revealed, %d raises of an epoch; %.2f %.2f %.2f %.2f %.2f; %.2f; %.1f" % x)
    check("the replay held requests back, on a fixed set and under masks", got[1][8] > 0 and got[3][8] > 0)
    k, recs = plays.A()
    _, count, J = plays.light(Scene(5), (k, recs), 3000, None, log=log)
    check("3,000 honest sessions on %d stored attempts name nobody" % len(recs), count == 3000)
    m = np.mean(log, 0)
    print("   value at the start with no drop %.3f, after keep bits %.3f, digits %.3f, challenges %.3f, flags %.3f; share that signs %.3f" % (*m[:5], m[6]))
    e = [x for x in recs if x["alpha"][0] > 0]
    to = np.array([x["g"][-1] - x["pi"][0] for x in e])
    print("   loss at the step to challenges %+.3f (error %.3f from the store), at the last step %+.3f for a session" % (m[2] - m[3], (m[2] - m[3]) / to.mean() * to.std() / len(e) ** .5, -m[5]))
    gap, loss, share = np.array([x["own"][0] - x["own"][1] for x in e]), np.array([x["pi"][-1] - x["ok"] for x in e]), k.row.M ** -(k.row.T - 1)
    worst = np.argsort([x["own"][1] for x in e])[:round(share * len(e))]
    print("   last step for an attempt: loss %+.3f on all %d (error %.3f), %+.3f on the share %.2f of least value given the noise of four parties (error %.3f); on real normals %+.3f and %+.3f, and %+.3f at most"
          % (loss.mean(), len(e), loss.std() / len(e) ** .5, loss[worst].mean(), share, loss[worst].std() / len(worst) ** .5, gap.mean(), gap[worst].mean(), gap.max()))
    low = []
    for kind in ("keep", "digits", "flags", "responses"):
        x = [np.array([y[2:] for y in J.notes if y[:2] == (kind, a)]) for a in range(k.row.T)]
        for name, b in (("U", 0), ("-R/4", 1))[:1 + (kind in ("flags", "responses"))]:
            print("   %-9s on %-4s by place: mean change %s; its variance %s; mean v %s"
                  % (kind, name, *(" ".join(f % g(y) for y in x) for f, g in (("%+.4f", lambda y: y[:, b].mean()), ("%.4f", lambda y: y[:, b].var()), ("%.4f", lambda y: y[:, 2 + b].mean())))))
            low += [y[:, b].var() <= 1.08 * y[:, 2 + b].mean() for y in x]
    check("each variance lies under its v, within 8%", all(low))
    wide = lambda **how: plays.A(**how)
    print("sessions until a cheater is named, under all rules (medians of three runs):")
    for name, base, how in (("refusals on arcs", plays.A(), dict(flag=plays.arcs(4, 1.52))), ("flags by own noise", plays.A(), dict(flag=plays.choosy)), ("wide noise", wide(wide=1.6), {}),
                            ("digits that wrap", wide(push=5), {}), ("drops in turns", plays.A(), dict(keep=plays.turns)), ("a long key part", wide(long=3), {}),
                            ("spoiled responses", wide(wide=1.6), dict(flag=plays.few(8))), ("blocks in turns", plays.A(), dict(flag=plays.blocks(1.52)))):
        out = [plays.light(Scene(20 + i), base, 4000, **how) for i in range(3)]
        print("   %-20s %d sessions, of which %.2f sign; an honest party among the names in %d" % (name, np.median([x[1] for x in out]), sum(x[0] for x in out) / sum(x[1] for x in out), sum(2 in x[2].named for x in out)))
    print("cheaters keep all attempts and block in turns, under all rules, beside the term T K p_d / M^T of the bound on what unnamed cheaters take:")
    for number, base, K, M in ((41, plays.A(), 8, 1.52), (43, store(43, 40), 3, 1.28)):
        out = [plays.light(Scene(20 + i), base, 4000, K=K, M=M, keep=plays.keep_all, flag=plays.blocks(M)) for i in range(3)]
        print("   row %d, term %.3f: %d signed, and a cheater is named in %d of 3 runs, which last %s sessions"
              % (number, 5 * K * (1 - out[0][2].keep) / M ** 5, sum(x[0] for x in out), sum(bool(x[2].named - {2}) for x in out), ", ".join(str(x[1]) for x in out)))
    print("%d rows with %d plays, and %d idle rows" % (len(table), sum(len(x[2]) for x in table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(not all(ok))
