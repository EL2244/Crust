#!/usr/bin/env python3
"""The step Respond of Rime with accept bits first (suite 2, specs/rime.md, section 8): its rules dropped one at a time, and spoilers.
Run: python3 attacks-rime-accept-bits.py      (about five minutes on four cores; it needs a C compiler)

Parts 1 to 4 run the reference on bytes at ML-DSA-65's sizes, over ideal links. Signatures count if the verifier of the
package cryptography accepts them. In parts 1, 2 and 4 the coordinator lies and reads messages and the shares of corrupt
signers, and in part 3 it is the honest one of the reference. A judge alone reads nonces and true verdicts. Part 5 runs
the model of _rime_model.py on keys of the reference, on printed rows. Its attempts are independent, so any four refused
attempts of a session serve alike. Part 6 counts sessions by the rule that part 5 checks."""
import importlib.util
from contextlib import nullcontext
from math import comb, exp, log2, sqrt

import _rime_model as model
from _rime_hosts import *

spec = importlib.util.spec_from_file_location("fault_test", Path(__file__).with_name("attacks-rime-fault-test.py"))
fault_test = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fault_test)


def rate(P): return exp(-P.places[0].lnMZ / P.places[0].Z)
def want(P, ks): return core.pack(np.isin(np.arange(P.K), list(ks)), 1)
def bits(P, value): return core.unpack(value, 1)[:P.K]
def capped(K, p): return sum(comb(K, n) * p**n * (1 - p)**(K - n) * min(n, sign.MOST) for n in range(K + 1))


# 1. A response needs the own flag.

class NoFlag(Keeps):
    """Respond answers each wanted attempt that has a pick."""

    def respond(self, request):
        s = self.states[request[:64]]
        s.flags = np.array([bool(pick) for pick in s.picks], np.int64)
        return super().respond(request)


def refused_attempts(rule, T, N, n):
    """Beside T - 1 corrupt signers, the coordinator wants four attempts on which party 1 has not set its bit."""
    key, S = born(2, T, N), tuple(range(1, T + 1))
    p, P = processes(key, S, n, kind=Keeps if rule else NoFlag), key.P
    co = revealed(p, committed(p), b"one")
    flags, state = bits(P, p[1].sign(co.asks[1])), p[1].x.states[co.m[1].hd]
    ks = [k for k in range(P.K) if co.picks[k] and not flags[k]][:sign.MOST]
    reply = p[1].respond(co.m[1].hd + want(P, ks))
    if not reply:
        return len(ks), 0, 0
    seen = model.view_of_one(co, {1: want(P, ks) + reply}, 1, {l: key.shares[l] for l in S[1:]})
    truth = {k: P.L * state.nonces[k][1280:] + core.times(co.picks[k].c, model.integer_share(key, 1, S)[1280:] // 4) for k in ks}
    return len(ks), len(seen), max(np.abs(seen[k] - truth[k]).max() / P.L for k in ks)


# 2. Four responses at most, in one request.

class Stays(Keeps):
    """Respond leaves the state in the table."""

    def take(self, r, step):
        s = super().take(r, step)
        if step == sign.RESPOND:
            self.states[s.hd] = s
        return s


class Eager(Keeps):
    """A corrupt signer. It sets all bits and answers all that is wanted."""

    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        s.flags[list(nonces)] = 1
        return core.pack(s.flags, 1)

    def respond(self, request):
        s, wanted = self.states[request[:64]], bits(self.P, request[64:])
        return self.responses(s, s.nonces, wanted)


def signatures(T, N, f, how, n):
    """One approved session. The coordinator asks for all attempts at which all bits are set: in one request if the cap is
    dropped, and else in parts of four. Gives these attempts, those that all answered, the signatures, and the refusals."""
    key, S = born(2, T, N), tuple(range(1, T + 1))
    p, P = {i: Process(key.shares[i], Source(f"{n}/{i}"), kind=Eager if i > T - f else Stays if how == "stays" else Keeps) for i in S}, key.P
    co = revealed(p, committed(p), b"one")
    ks = list(map(int, np.flatnonzero(np.prod([bits(P, p[i].sign(b)) for i, b in co.asks.items()], 0))))
    kept, z, refusals = {i: x.snapshot() for i, x in p.items()}, {}, set()
    skip = changed("require", lambda old, holds, why, party=0: old(holds or why == "too many responses wanted", why, party))
    with skip if how == "no cap" else nullcontext():
        for part in [ks] if how in ("no cap", "all at once") else split(ks, sign.MOST):
            try:
                for i in S if how == "copies" else ():
                    p[i].restore(kept[i])
                values = [split(p[i].respond(co.m[i].hd + want(P, part)), 3680) for i in S]
                z |= {k: sum(core.unpack(v[at], 23) for v in values) for at, k in enumerate(part)}
            except Abort as e:
                refusals.add(str(e))
    sigs = {core.combine(key.g, co.picks[k], (co.picks[k].offset + x) % q) for k, x in z.items()}
    return len(ks), len(z), sum(bool(s) and verifies(key.g, b"one", s) for s in sigs), refusals


# 3. Spoilers.

def error(k): return core.unpack(fresh(f"error/{k}", 3680), 23) % q


class Spoiler(Keeps):
    plan = ""

    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        p = rate(self.P)
        for k in nonces:
            u = core.num(core.HK(b"shared by the cheaters", [s.ssid, le(k, 2)], 8)) / 2**64
            if self.plan == "sees":      # no bit where both others set one, and such rates elsewhere that all pairs look alike
                s.flags[k] = u < [p * (1 - 2 * p) / (1 - p)**2, p / (1 - p), 0][sum(x[k] for x in self.others)]
            else:
                s.flags[k] = {"low": u < p, "high": u >= 1 - p, "none": 0, "all": 1}.get(self.plan, s.flags[k])
        return core.pack(s.flags, 1)

    def responses(self, s, nonces, wanted):
        true = split(super().responses(s, nonces, wanted), 3680)
        return b"".join(core.pack_mod_q((core.unpack(z, 23) + (self.plan == "adds") * error(k)) % q) for k, z in zip(map(int, np.flatnonzero(wanted)), true))


def run(key, plans, n, stranger=False):
    """One session under the coordinator of the reference, whose tests raise Abort with the party that fails them."""
    S = tuple(range(1, key.P.T + 1))
    p = {i: Process(key.shares[i], Source(f"{n}/{i}"), kind=Spoiler if i in plans else Keeps) for i in S}
    co, values = revealed(p, committed(p, salt=fresh(n)), b"one"), {}
    for i in S:
        p[i].x.plan, p[i].x.others = plans.get(i), [bits(key.P, v) for v in values.values()]      # read under the plan "sees" alone
        values[i] = p[i].sign(co.asks[i])
    asks, answers = co.respond_requests(values), {}
    flags = [m.flags for m in co.m.values()]
    if stranger:
        p[1].respond(co.m[1].hd + want(key.P, []))
    for i, b in (asks or {}).items():
        answers[i] = outcome(p[i].respond, b)
    silent = any(isinstance(v, str) for v in answers.values())
    sig = co.finish(answers) if answers and not silent else None
    return Record(co=co, flags=flags, sent=(values, answers), silent=silent, signs=bool(sig) and verifies(key.g, b"one", sig))


def spoiled(plans, stranger, n):
    r = run(born(2, 3, 5), dict(plans), n, stranger)
    a, b, c = r.flags
    return [r.signs, r.silent, sum(map(bool, r.co.picks)), *(int(x.sum()) for x in (a, b, c, a & b, a & c, b & c, a & b & c))]


def worlds(masks, n):
    """2 of 3. Signer 1 or signer 2 adds an error to each response. Where 2 cheats, the mask of attempt k is moved by the
    error, which keeps it uniform, as in the proof of Proposition V5 in proofs/rime-variants.md."""
    out = []
    for cheater in (1, 2):
        moved = {}

        def labels(H, P, tag, parts, *size):
            x = H(P, tag, parts, *size)
            if tag == b"mask":
                moved[x] = core.num(parts[1])
            return x

        def mask(old, P, pair, i, j, name): return (old(P, pair, i, j, name) + (cheater == 2) * error(moved[name])) % q * masks
        Source.served = itertools.count()
        with changed("H", labels), changed("mask", mask):
            out.append(run(born(2, 2, 3), {cheater: "adds"}, n))
    return bool(out[0].sent[1]), out[0].sent == out[1].sent, out[0].signs or out[1].signs


# 4. One fault between Sign and Respond, under the test of Table D in proofs/rime.md.

def struck(fault, n):
    key = born(2, 2, 3)
    x = fault_test.Tested(key.shares[1], (fault, 0))
    with changed("_best_offset", fault_test.few):
        co, ask = fault_test.up_to_sign(key, x, n)
        flags = bits(key.P, x.sign(ask))
        ks = [k for k in range(key.P.K) if co.picks[k] and flags[k] == (fault == "skipped nonce")][:1]
        if fault == "flag" and ks:
            x.states[co.m[1].hd].flags[ks[0]] ^= 1
        left = len(x.respond(co.m[1].hd + want(key.P, ks))) // 3680
    return f"{left} response, on an attempt that Accept {'passes' if ks and x.due[ks[0]] else 'refuses'}" if left else "no response"


if __name__ == "__main__":
    for T, N in ((2, 2), (2, 3), (3, 5), (5, 5)):
        born(2, T, N)
    print("1. A response needs the own flag. The coordinator wants attempts that party 1 refused, beside T - 1 corrupt signers.")
    print("T of N | rule | wanted | responses | largest gap between what the adversary forms and the second part of the response (bound 4100)")
    for T, N, count in ((2, 3, 12), (3, 5, 8)):
        for rule in (False, True):
            wanted, left, gap = zip(*each([(refused_attempts, rule, T, N, n) for n in range(count)]))
            print(f"{T} of {N} |", "control, kept" if rule else "dropped", f"| {sum(wanted)} | {sum(left)} |", "" if rule else f"{max(gap):.0f}", flush=True)
            assert sum(left) == (0 if rule else sum(wanted)) and max(gap) <= 4100

    print("\n2. Responses and signatures on the approved message from one session")
    print("T of N | corrupt | change | sessions | all bits set, mean | K / M^(T - f) | answered, mean and most | distinct signatures, mean and most | refusals")
    for T, N, f, how, words, count in ((2, 3, 0, "", "none", 24), (3, 5, 0, "", "none", 16), (2, 3, 1, "", "none", 24), (3, 5, 2, "", "none", 8), (5, 5, 4, "", "none", 4),
                                       (3, 5, 2, "all at once", "none, and one request wants all", 8), (3, 5, 2, "no cap", "(V17) dropped", 8), (5, 5, 4, "no cap", "(V17) dropped", 4),
                                       (3, 5, 2, "stays", "Respond does not use up the state", 8), (3, 5, 2, "copies", "copies from after Sign", 8)):
        common, answered_, sigs, refusals = zip(*each([(signatures, T, N, f, how, n) for n in range(count)]))
        P = born(2, T, N).P
        print(f"{T} of {N} | {f} | {words} | {count} | {np.mean(common):.1f} | {P.K * rate(P)**(T - f):.1f} | {np.mean(answered_):.1f}, {max(answered_)} |",
              f"{np.mean(sigs):.1f}, {max(sigs)} |", *sorted(set().union(*refusals)), flush=True)
        assert max(answered_) <= sign.MOST if how in ("", "all at once") else answered_ == common and max(sigs) > sign.MOST
    rows = sorted((P for N in range(2, 9) for T in range(2, N + 1) if (P := suites.params(suites.suite_of(2), T, N))), key=lambda P: (P.N > 5, P.T, P.N))
    print("bits that one signer sets, K / M, and the chance that it sets more than four, if each attempt has a pick:")
    print("; ".join(f"{P.T} of {P.N} {P.K * rate(P):.1f}, {sum(comb(P.K, n) * rate(P)**n * (1 - rate(P))**(P.K - n) for n in range(5, P.K + 1)):.2f}" for P in rows))

    p = rate(born(2, 3, 5).P)
    print(f"\n3. Spoilers at 3 of 5, 24 sessions a line. No test of the coordinator names a party. Honest rates: one signer {p:.2f}, two {p**2:.2f}, three {p**3:.2f}.")
    print("move | sessions that sign | with a silent honest signer | share of attempts with a bit at 1, 2, 3 | at 12, 13, 23 | at all three")
    for words, plans, stranger in (("none (control)", (), False), ("2 and 3 divide the attempts, and see no reply", ((2, "low"), (3, "high")), False),
                                   ("3 alone, after it has seen the bits of 1 and 2", ((3, "sees"),), False), ("3 alone sets no bit", ((3, "none"),), False),
                                   ("3 sets true bits and adds an error to each response", ((3, "adds"),), False),
                                   ("3 sets all bits and answers truly", ((3, "all"),), False), ("a stranger sends Respond under the handle of 1", (), True)):
        t = np.sum(each([(spoiled, plans, stranger, n) for n in range(24)]), 0)
        shares = [f"{x / t[2]:.2f}" for x in t[3:]]
        print(words, f"| {t[0]} | {t[1]} |", " ".join(shares[:3]), "|", " ".join(shares[3:6]), "|", shares[6], flush=True)
        assert t[0] >= 18 if "control" in words or "truly" in words else t[0] == 0
    print("a false response at 2 of 3, by signer 1 or by signer 2: masks | sessions with responses | the two worlds send equal bytes | sign")
    for masks in (1, 0):
        r = [x for x in each([(worlds, masks, n) for n in range(8)]) if x[0]]
        print("yes" if masks else "no (control)", "|", len(r), "|", sum(x[1] for x in r), "|", sum(x[2] for x in r))
        assert sum(x[1] for x in r) == masks * len(r) and not any(x[2] for x in r)

    print("\n4. One fault after the bits have left, at 2 of 3 under the whole test against passing faults, 12 sessions a line")
    for fault, words in (("flag", "a kept flag turns to 1, and this attempt is wanted"), ("", "control, no fault, the same request"), ("skipped nonce", "control, the sum skips the nonce")):
        print(f"{words}:", tally(each([(struck, fault, n) for n in range(12)])), flush=True)

    print("\n5. Responses on refused attempts have the mean M / (M - 1) times c s. A win is the hidden s1 itself and a forgery.")
    print("row | responses, as a share of the rule | mean, and M / (M - 1) | error, and by the rule | win at the surest 1,280 places | control, the accepted attempts of the run: mean, win")
    for T, N, parts in ((2, 3, (0.01,)), (3, 5, (0.02,)), (5, 5, (0.3, 0.3))):
        key, S = born(2, T, N), tuple(range(1, T + 1))
        w, x = model.printed(key.P), model.integer_share(key, 1, S)
        assert model.same_exponent(key.P, x, w)
        bias, truth, total, count = w.M / (w.M - 1), x[1280:] // 4, 0, 0
        rule = model.need(w.V + w.R, 1, bias)
        for step, part in enumerate(parts):
            more = model.lone(700 + 10 * T + step, int(rule * part * bias), x, w, [model.NO_TEST, model.TRUE_TEST])
            total, count = total + more[0], count + more[1]
            sums, counts = (total[0] - total[1], total[1]), (count[0] - count[1], count[1])
            means = [f"{s[1280:] @ truth / (49 * m * (truth @ truth)):.2f} +- {w.L * sqrt((w.V + w.R) / (49 * m * (truth @ truth))):.2f}" for s, m in zip(sums, counts)]
            (gap, wins), (_, other) = (model.recover(key, S[1:], 1, S, s[1280:] / (49 * m * bias)) for s, m in zip(sums, counts))
            print(f"{T} of {N} | {counts[0]}, {counts[0] / rule:.2f} | {means[0]}, {bias:.2f} |", f"{gap:.3f}, {sqrt((w.V + w.R) / 49 / counts[0]) / bias:.3f}" if T == 5 else "",
                  "|", "yes" if wins[0] else "no", f"| {means[1]},", "win" if any(other) else f"no win after {counts[1]}", flush=True)
    assert wins[0] and not any(other)

    print("\n6. Sessions of suite 2 beside T - 1 corrupt signers, as powers of 2, by the rule m = (V + 2^26 / 12) / (49 bias^2 (0.5 / %.2f)^2) responses" % model.RIGHT)
    print("T of N | no own flag | the test always passes | variance 1% low | factor 4 for 8 in Accept")
    for P in rows[:10]:
        V, p = P.places[0].V + model.CELL, rate(P)
        print(f"{P.T} of {P.N} |", " | ".join(f"{log2(model.need(V, 1, bias) / capped(P.K, chance)):.1f}" for bias, chance in ((1 / (1 - p), 1 - p), (1, 1), (0.01, p), (0.5, p))))
