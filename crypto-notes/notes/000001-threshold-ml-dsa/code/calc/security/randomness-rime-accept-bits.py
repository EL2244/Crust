#!/usr/bin/env python3
"""Repeated bytes, snapshots and copies in sessions of Rime with accept bits first (suite 2 of specs/rime.md).
Run: python3 randomness-rime-accept-bits.py      (it imports code/rime/reference; about two minutes on four cores)

Parties run the reference at ML-DSA-65's sizes under all its rules, with the cap of four responses. Links are ideal. The
coordinator lies and reads messages and the shares of corrupt parties. In case A party 1 is hit and the other T - 1
signers are corrupt, and in case B all signers are hit and nobody is corrupt. Two sessions on two messages meet the same
nonces. If two copies live side by side, the coordinator reads the accept bits of both sessions before it asks for a
response. If the first session must end before the second starts, as after a restore, it holds four responses at most
and needs a set bit at one of them. "Key" means a signature on a message that nobody approved, for the verifier of the
package cryptography."""
from math import comb, exp

from _rime_hosts import *


def flagged(p, co, who):
    """Sign at the parties in who. Gives the attempts at which all of them set the bit."""
    return sorted(set.intersection(*[set(map(int, np.flatnonzero(core.unpack(p[i].sign(co.asks[i]), 1)))) for i in who]))


def asked(p, co, who, ks):
    """Respond at the parties in who, for the first four of these attempts. Gives challenge and summed response of each."""
    ks = ks[:sign.MOST]
    z = [split(p[i].respond(co.m[i].hd + core.pack(np.isin(np.arange(co.P.K), ks), 1)), 3680) for i in who]
    return {k: (co.picks[k].c, sum(core.unpack(x[n], 23) for x in z) % q) for n, k in enumerate(ks)}


def twin(x):
    y = Process(x.x.a, x.source, x.words, x.hedge, seed=x.seed)
    y.restore(x.snapshot())
    return y


def two_uses(byte, T, N, case, event, trial, options=()):
    key, S, options = born(byte, T, N, "a"), tuple(range(1, T + 1)), dict(options)
    p = processes(key, S, trial, source=Source(trial, options.pop("generator", False)), **options)
    who, C = (S[:1], S[1:]) if case == "A" else (S, ())
    handles = {i: x.offer() for i, x in p.items()}
    early = {i: x.snapshot() for i, x in p.items()}
    co = committed(p, handles)
    late = {i: x.snapshot() for i, x in p.items()}
    if event == "live copies":
        other = {i: twin(x) for i, x in p.items()}
        one, two = revealed(p, co, b"one"), revealed(other, co, b"two")
        both = sorted(set(flagged(p, one, who)) & set(flagged(other, two, who)))
        a, b = asked(p, one, who, both), asked(other, two, who, both)
    else:
        one = revealed(p, co, b"one")
        a = asked(p, one, who, flagged(p, one, who))
        if event == "snapshot after Commit":
            for i in S:
                p[i].restore(late[i])
        elif event == "snapshot of an offer":
            for i in S:
                p[i].restore(early[i])
            co = committed(p, handles)
        elif event.startswith("restart"):
            p[1].restart()
            for i in C:
                p[i].restore(early[i])
            co = committed(p, handles | {1: p[1].offer()}, bytes([event != "restart"]) * 32)
        else:
            co = committed(p, co.after)
        two = revealed(p, co, b"two")
        b = asked(p, two, who, [k for k in flagged(p, two, who) if k in a])
    if case == "A":
        a, b = bare(key, C, one, 1, a), bare(key, C, two, 1, b)
    return forges(key, rest(key, C, S), a, b)


def chance(T, N, case, live):
    """The chance that one attempt is answered in both sessions, if each attempt has a pick."""
    P = suites.params(suites.suite_of(2), T, N)
    p = exp(-P.places[0].lnMZ / P.places[0].Z * (1 if case == "A" else T))
    return 1 - (1 - p * p)**P.K if live else 1 - sum(comb(P.K, n) * p**n * (1 - p)**(P.K - n + min(n, sign.MOST)) for n in range(P.K + 1))


def beside_good(byte, trial):
    """2 of 3, nobody corrupt. A copy of signer 1 from after Commit joins four sessions of signer 2, which makes a new offer
    and a new Commit for each. Gives the nonces of signer 1 that stand in two opened sums, and whether division signs."""
    key, S = born(byte, 2, 3, "a"), (1, 2)
    p, seen = processes(key, S, trial), []
    for x in p.values():
        x.words = [b"0", b"1", b"2", b"3"]
    co = committed(p)
    kept = p[1].snapshot()
    for message in p[1].words:
        now = copy.deepcopy(co)
        got = {i: p[i].reveal(b) for i, b in now.reveal_requests(b"", message).items()}
        if sign.commitment(key.g, 2, xor(got[2][:48], *[got[1][80:]] * key.P.bound))[0] != co.m[2].cm:
            return f"the seed of signer 2 stays shut in session {len(seen) + 1}"
        now.asks = now.sign_requests(got)
        again = sorted(flagged(p, now, S), key=lambda k: not any(k in x for x in seen))
        seen.append(asked(p, now, S, sorted(again[:sign.MOST])))
        co.m[2].hd = p[2].offer()
        p[1].restore(kept)
        co.take_commitments({1: co.m[1].cm + core.pack(co.m[1].sw, 10) + co.m[1].next, 2: p[2].commit(co.commit_requests(dict.fromkeys(S, bytes(32)))[2])})
    twice = sum(sum(k in x for x in seen) > 1 for k in range(key.P.K))
    return f"nonces in two sums {twice}, " + ("key" if any(forges(key, 0, a, b) for a, b in itertools.combinations(seen, 2)) else "no key")


def falls_later(falls, trial):
    """2 of 3 in bound sessions. Both give their accept bits on one message. A copy of signer 1 from after Commit is then
    shown a second message on the same list, and signer 2 binds once. If it falls later, its pair key gives tag, gate and masks."""
    key, S = born(130, 2, 3, "a"), (1, 2)
    p = processes(key, S, trial)
    co = committed(p)
    other = {1: twin(p[1])}
    one, two = revealed(p, co, b"one"), copy.deepcopy(co)
    first = flagged(p, one, [1])
    shut = other[1].reveal(two.reveal_requests(b"", b"two")[1])[:48]
    two.picks = [core.steer(key.g, two.mu, w) for w in core.opened(key.P, two.total, [m.pad for m in one.m.values()])]
    tag, sd = one.m[2].to[1][:32], one.m[1].sd
    if falls:
        ssid = sign.session_id(key.g, two.mu, S, [m.cm for m in two.m.values()], core.pack(two.total, 10), hds=[two.m[1].hd + two.m[2].hd])
        formed = core.F(key.shares[2].pair[1], core.TAG, 2, ssid)[:80]
        tag, sd = formed[:32], xor(shut, formed[32:])
    two.asks = {1: two.m[1].hd + sd + one.m[2].sd + tag}
    both = sorted(set(first) & set(flagged(other, two, [1])))
    return forges(key, rest(key, (2,), S), bare(key, (2,), one, 1, asked(p, one, [1], both)), bare(key, (2,), two, 1, asked(other, two, [1], both)))


def disk(byte, hedge, trial):
    """2 of 3. The seed of party 1 is read after a session. With the recovery data and the messages it gives nonces in two ways:
    from the token, and from the responses that left. Gives the nonces that are right by each way, and these responses."""
    key, S = born(byte, 2, 3, "a"), (1, 2)
    p, P = processes(key, S, trial, hedge=hedge), key.P
    co = revealed(p, committed(p), b"one")
    ks = flagged(p, co, S)[:1]
    true = p[1].x.states[co.m[1].hd].nonces  # the judge's
    sent, a = asked(p, co, [1], ks), keygen.recover(key.seeds[1], key.description, key.data)
    tk = core.H(P, b"token", [key.g.gid, le(1, 2), co.m[1].hd, co.m[1].salt] + [core.set_code(S), co.m[1].hd + co.m[2].hd, bytes(48)] * P.bound)
    by_token = sum((sign.Signer(a).nonce(Record(tk=tk), k) == y).all() for k, y in true.items())
    first = {k: z - core.mask(P, a.pair[2], 1, 2, core.H(P, b"mask", [label(co), le(k, 2)])) - core.times(c, rest(Record(P=P, shares={1: a}), (1,), S)) for k, (c, z) in sent.items()}
    return np.array([len(true), by_token, len(sent), sum((core.centred(y % q) == true[k][:1280]).all() for k, y in first.items())])


def restored(trial, new_salts):
    """2 of 3 with an honest coordinator. All machines return to a snapshot from before a session and get another message.
    A reader sees the two published signatures and the public key alone."""
    key, S = born(2, 2, 3, "a"), (1, 2)
    p = {i: Process(key.shares[i], Source(f"{trial}/{i}", generator=True)) for i in S}
    handles, published = {i: x.offer() for i, x in p.items()}, []
    saved = {i: x.snapshot() for i, x in p.items()}
    for message in (b"one", b"two"):
        for i in S:
            p[i].restore(saved[i])
        now, sig = handles, None
        for s in itertools.count():
            co = sign.Session(key.g, now)
            now = co.take_commitments({i: p[i].commit(b) for i, b in co.commit_requests({i: fresh(f"salt/{trial}/{i}/{s}/{message * new_salts}") for i in S}).items()})
            asks = co.sign_requests({i: p[i].reveal(b) for i, b in co.reveal_requests(b"", message).items()})
            wants = co.respond_requests({i: p[i].sign(b) for i, b in asks.items()})
            if wants and (sig := co.finish({i: p[i].respond(b) for i, b in wants.items()})):
                break
        assert verifies(key.g, message, sig)
        published.append({0: (fips.sample_in_ball(65, sig[:48]), (2**19 - core.unpack(sig[48:3248], 20)) % q)})
    return forges(key, 0, *published)


if __name__ == "__main__":
    for byte, T, N in ((2, 2, 3), (2, 3, 5), (130, 2, 3)):
        born(byte, T, N, "a")
    print("Two sessions on the same nonces. case | T of N | event | keys | chance by formula")
    rows = [("A", 2, 2, 3, "live copies", 40, ()), ("A", 2, 3, 5, "live copies", 16, ()),
            ("A", 2, 2, 3, "snapshot after Commit", 40, ()), ("A", 2, 3, 5, "snapshot after Commit", 24, ()),
            ("A", 2, 2, 3, "snapshot after Commit", 12, (("hedge", True),)),
            ("A", 2, 2, 3, "snapshot of an offer", 12, ()), ("A", 2, 2, 3, "restart", 12, (("generator", True),)),
            ("A", 130, 2, 3, "live copies", 12, ()), ("A", 130, 2, 3, "restart", 12, (("generator", True),)),
            ("B", 2, 2, 3, "live copies", 80, ()), ("B", 2, 3, 5, "live copies", 40, ()),
            ("B", 2, 2, 3, "snapshot after Commit", 40, ()), ("B", 130, 2, 3, "live copies", 24, ()),
            ("A", 2, 2, 3, "snapshot of an offer", 12, (("hedge", True),)), ("A", 2, 2, 3, "restart, another salt", 12, (("generator", True),)),
            ("A", 2, 2, 3, "restart", 12, ()), ("A", 2, 2, 3, "no event", 12, ()), ("B", 2, 2, 3, "no event", 24, ())]
    results = iter(each([(two_uses, byte, T, N, case, event, n, options) for case, byte, T, N, event, count, options in rows for n in range(count)]))
    for at, (case, byte, T, N, event, count, options) in enumerate(rows):
        wins, control = [next(results) for _ in range(count)], at >= 13
        words = event + {"hedge": ", with the hedge", "generator": ", same bytes"}.get(options and options[0][0], ", sound source" * (event == "restart")) + ", bound sessions" * (byte == 130)
        expected = 0 if control else chance(T, N, case, event == "live copies")
        print(f"{case} | {T} of {N} |", "control: " * control + words, f"| {sum(wins)} of {count} | {expected:.3f}", flush=True)
        assert set(wins) <= {True, False} and abs(sum(wins) - count * expected) <= 3.5 * (count * expected * (1 - expected))**0.5 + (not control)
    print("the same chances on all rows, live copies and one session after the other: T of N | case A | case B")
    for T, N in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)):
        print(f"{T} of {N} |", " | ".join(f"{chance(T, N, case, True):.3f}, {chance(T, N, case, False):.3f}" for case in "AB"))

    print("\nA copy of signer 1 joins four sessions of a good signer 2, at 2 of 3")
    for byte, words in ((2, "plain sessions"), (130, "bound sessions")):
        print(f"{words}:", "; ".join(each([(beside_good, byte, n) for n in range(4)])))
    print("\nBound sessions, a copy of signer 1 on a second message of the list, and signer 2 binds once")
    for falls, words in ((False, "signer 2 stays honest"), (True, "signer 2 falls later")):
        print(f"{words}:", tally(each([(falls_later, falls, n) for n in range(8)])))

    print("\nThe seed of party 1 is read after a session, eight sessions at 2 of 3: nonces | right from the token | responses that left | first parts right from these")
    for byte, hedge, words in ((2, False, "plain sessions"), (130, False, "bound sessions"), (2, True, "plain sessions with the hedge")):
        print(words, "|", " | ".join(map(str, sum(each([(disk, byte, hedge, n) for n in range(8)])))))

    print("\nAll machines restored, with an honest coordinator, at 2 of 3. A reader of the two published signatures.")
    results = each([(restored, n, False) for n in range(80)])
    print("salts return with the snapshot:", tally(sorted(results, reverse=True)))
    print("control, the trials that gave the key, with new salts:", tally(each([(restored, n, True) for n, won in enumerate(results) if won])))
