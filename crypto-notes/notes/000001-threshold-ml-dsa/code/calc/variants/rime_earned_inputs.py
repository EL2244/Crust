"""Rime with earned responses as messages between parties, for stock verifiers of ML-DSA-65 and ML-DSA-87. It plays Table 9 of proofs/rime-earned.md.

Run: python3 rime_earned_inputs.py   (about three minutes)

Processes take messages only and make the tests of Table 1 there. A session has two stages, closed top bits, a centred row, candidates, a fixed coefficient and a pick.
A play is a move of a lying coordinator beside cheaters. On the rules for progress it is a move of cheaters or of a faulty host beside a coordinator that keeps to its steps, or a plain second request. It must show nothing under all rules, and its event with the rules of its row dropped. An idle row shows nothing in both cases, and a limit works under all rules.
The game counts the attempts that an honest party truly opened and the responses that left it. It finds the choice of the proof from the log of commitments.

Real: the formats, hashes of messages and challenges, Combine and the verifiers, at full size. A forgery passes the stock verifier, and a key part equals the first part of the true one.
Ideal: keys are dealt, with no key check and no admission, so a listed set stands for a checked one. Certifications are ideal signatures on gid, the mac is a hash of the own key and gid, and the transport names accounts.
Draws are in floating point, on seeds of 32 bits. A token holds no name of the process, and replies are stored at Respond alone. The coordinator reads views, which are public, from the states. The rows of parameters are not priced.
"""
import sys

import _rime_earned_counts as counts
import _rime_earned_steps as steps
from _inputs_kit import H, controls, step
from _rime_earned_lead import runs
from _rime_earned_parties import Process, World


class Hosted(Process):
    def admit(s, account):
        """Each account of a play stands on the list of the host, which forgets no credit. With the rule dropped it keeps a bounded number, and forgets the first."""
        s.accounts += [account] * (account not in s.accounts)
        if s.lax("accounts in use") and len(s.accounts) > (s.net.room or len(s.accounts)):
            first = s.accounts.pop(0)
            s.credit = {a: x for a, x in s.credit.items() if a[1] != first}

    @step("desc", "pk", "certs", "mac", "gid?")
    def recover(s, desc, pk, certs, mac, gid=None):
        """Two more tests of the base: the data hold the description that the host has stored, and the mac of the own box names gid."""
        s.taken = None
        s.base(pk in s.disk["stores"])
        s.need(stored_description=desc == s.disk["desc"][pk], mac=mac == H("mac", s.disk["stores"][pk]["own"], s.own("form gid", H("gid", desc, pk), gid), s.i))
        return Process.recover.__wrapped__(s, desc, pk, certs, gid)


class Full(World):
    full = True

    def data(n, i, k):
        """The recovery data of a key for party i, which are public."""
        return dict(desc=k.desc, pk=k.pk, certs=[n.sign(sk, k.gid) for sk, _ in n.ids[:k.row.N]], mac=H("mac", k.store[i]["own"], k.gid, i))

    def start(n, i, keys, corrupt=False, change=(), **how):
        """A new process of party i, which recovers these dealt keys, on data with these fields changed."""
        p = Hosted(n, i, n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={})), corrupt, **how)
        for k in keys:
            n.true[k.pk], p.disk["stores"][k.pk], p.disk.setdefault("desc", {})[k.pk] = k, k.store[i], k.desc
            p.recover(**{**n.data(i, k), **dict(change)})
        return p


def rows(): return [x + y for x, y in zip(counts.rows(), steps.rows())]


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = rows()
    controls(check, table, idle, runs(got, [(1, 30), (2, 30), (3, 30), (4, 30), (7, 12), (6, 9), (5, 4), (18, 15), (19, 15)]), Full)
    for text, play in counts.limits() + steps.limits():
        check("limit, under all rules: " + text, play(Full()))
    print("honest runs, with two processes for each party and restarts; the last two on the filter (4.5, 1.0) and a list of 1,024 subsets:")
    for x in got:
        print("   ML-DSA-%d, %d of %d, widths %g and %g, M %g, K %d, D %d, C %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f responses, %.2f waits, %.1f kB" % x)
    check("honest runs met waits", sum(x[-2] for x in got) > 0)
    print("%d rows on the credit and %d on the steps of the base, and %d idle rows" % (len(counts.rows()[0]), len(steps.rows()[0]), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
