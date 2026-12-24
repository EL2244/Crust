#!/usr/bin/env python3
"""The three parts of Rime's bound sessions, each dropped in turn: handles, tags and gates (specs/rime.md, section 8).
Run: python3 randomness-rime-bound.py      (it imports code/rime/reference; about three minutes on four cores)

Parties run the reference at ML-DSA-65's sizes, at 2 of 3 in suite 1 with bound sessions, and in the last play with the
option of fewer attempts. Signers 1 and 2 are honest. Links are ideal. The coordinator lies, and it may resume copies of
states from after Commit or restart a signer on the same bytes. It reads messages alone, apart from the play in which
signer 2 falls. A judge reads the nonces of honest states."""
from contextlib import ExitStack
from math import sqrt

from _rime_hosts import *

S = (1, 2)


class Logged(Keeps):
    """Tells the judge which nonce gave an accept bit on which challenge."""
    tested = None

    def set_flags(self, s, nonces):
        out = super().set_flags(s, nonces)
        self.tested += [(k, y.tobytes(), s.picks[k].ctilde, int(s.flags[k])) for k, y in nonces.items()]
        return out


def parties(key, seed, words):
    p = {i: Process(key.shares[i], Source(f"{seed}/{i}"), words, kind=Logged) for i in S}
    for x in p.values():
        x.x.tested = []
    return p


def dropped(part):
    block = ExitStack()
    if part in ("handles", "token"):  # The token does not hash the list of handles.
        block.enter_context(without(b"token", 5))
    if part in ("handles", "ssid"):  # Nor does ssid.
        block.enter_context(without(b"session", 5))
    if part == "tags":  # Sign does not test (V18).
        block.enter_context(changed("require", lambda old, holds, why, party=0: old(holds or why == "tag", why, party)))
    if part == "gates":  # The seed of a pad leaves under gates of zeros.
        old = sign.Signer.tag_gate
        sign.Signer.tag_gate = lambda *a: old(*a)[:32] + bytes(48)
        block.callback(setattr, sign.Signer, "tag_gate", old)
    return block


def twice(log): return len({y for _, y, c, _ in log for _, z, d, _ in log if y == z and c != d})


def new_sessions(event, part, seed):
    """Four sessions. Signer 1 is hit after each. A copy from after its first Commit is resumed, or it restarts on the
    same bytes and gets the new list of handles or its first request again. Signer 2 is good. It makes a new offer and a
    new Commit for each session and is never copied. Gives the number of nonces of signer 1 that stand in opened sums on
    two challenges or more."""
    key = born(129, 2, 3, seed)
    p, released, salts = parties(key, seed, [b"0", b"1", b"2", b"3"]), [], dict.fromkeys(S, bytes(32))
    p[1].source.generator = event != "copy"
    with dropped(part):
        co = committed(p)
        kept, old = p[1].snapshot(), co.commit_requests(salts)[1]
        for message in p[1].words:
            now = copy.deepcopy(co)
            got = {i: p[i].reveal(b) for i, b in now.reveal_requests(b"", message).items()}
            if sign.commitment(key.g, 2, xor(got[2][:48], got[1][80:]))[0] != co.m[2].cm:
                return "the seed of signer 2 stays shut"
            now.asks = now.sign_requests(got)
            released += [(now.picks[k].ctilde, k) for k in answered(p, now, S)]
            co.m[2].hd = p[2].offer()
            asks = co.commit_requests(salts)
            if event == "copy":
                p[1].restore(kept)
                value = co.m[1].cm + core.pack(co.m[1].sw, 10) + co.m[1].next
            else:
                p[1].restart()
                assert p[1].offer() == co.m[1].hd
                value = p[1].commit(old if event == "old list" else asks[1])
            co.take_commitments({1: value, 2: p[2].commit(asks[2])})
    return str(twice([x for x in p[1].x.tested if (x[2], x[0]) in released]))


def second_message(part, falls, seed):
    """Both sign one message. Then a copy of signer 1 from after Commit is shown a second message on the same list.
    Signer 2 binds one session alone. If it falls later, its pair key gives the tag, the gate and the masks, and its
    pieces give the rest of the key."""
    key = born(129, 2, 3, seed)
    p = parties(key, seed, [b"one", b"two"])
    with dropped(part):
        co = committed(p)
        kept = p[1].snapshot()
        one = revealed(p, co, b"one")
        a = answered(p, one, [1])
        p[2].sign(one.asks[2])
        p[1].restore(kept)
        two = copy.deepcopy(co)
        shut = p[1].reveal(two.reveal_requests(b"", b"two")[1])[:48]
        two.picks = [core.steer(key.g, two.mu, w) for w in core.opened(key.P, two.total, [m.pad for m in one.m.values()])]
        tag, sd = one.m[2].to[1][:32], one.m[1].sd  # from the first session
        if falls:
            ssid = sign.session_id(key.g, two.mu, S, [m.cm for m in two.m.values()], core.pack(two.total, 10), hds=[two.m[1].hd + two.m[2].hd])
            formed = core.F(key.shares[2].pair[1], core.TAG, 2, ssid)[:80]
            tag, sd = formed[:32], xor(shut, formed[32:])
        two.asks = {1: two.m[1].hd + sd + one.m[2].sd + tag}
        b = answered(p, two, [1])
    C = (2,) if falls else ()
    won = forges(key, rest(key, C, S), bare(key, C, one, 1, a), bare(key, C, two, 1, b))
    return f"accept bits on a second challenge for {twice(p[1].x.tested)} nonces, " + ("key" if won else "no key")


def all_copied(seed):
    """Both signers are copied after Commit, under all rules. The coordinator sums the responses."""
    key = born(129, 2, 3, seed)
    p, seen = parties(key, seed, [b"0", b"1", b"2", b"3"]), []
    co = committed(p)
    kept = {i: x.snapshot() for i, x in p.items()}
    for message in p[1].words:
        for i in S:
            p[i].restore(kept[i])
        seen.append(answered(p, revealed(p, co, message), S))
        if any(forges(key, 0, a, seen[-1]) for a in seen[:-1]):
            return True
    return False


def choice(part, trial):
    """The coordinator shows the signers different messages on one list. If both seeds open, it reads both challenges
    and takes the smaller one. A copy of the other signer completes this session, so one signer has bound one session
    alone. Gives the first challenge on which both signers ran their tests, as a number in [0, 1)."""
    key = born(129 + 32, 2, 3, "choice", fewer=3)
    words = [b"%d/1" % trial, b"%d/2" % trial]
    p = parties(key, trial, words)
    with dropped(part):
        co = committed(p, salt=fresh(trial))
        kept, side = {i: x.snapshot() for i, x in p.items()}, {i: copy.deepcopy(co) for i in S}
        asks = {i: side[i].reveal_requests(b"", words[i - 1]) for i in S}
        got = {i: p[i].reveal(asks[i][i]) for i in S}
        opened = [sign.commitment(key.g, i, xor(got[i][:48], got[3 - i][80:128])) for i in S]
        liked = 1
        if [digest for digest, _ in opened] == [m.cm for m in co.m.values()]:
            w = core.opened(key.P, side[1].total, [pad for _, pad in opened])
            liked = min(S, key=lambda i: next(x.ctilde for x in (core.steer(key.g, side[i].mu, v) for v in w) if x)[:8])
        other = 3 - liked
        p[other].restore(kept[other])
        got[other] = p[other].reveal(asks[liked][other])
        for i, request in side[liked].sign_requests(dict(sorted(got.items()))).items():
            p[i].sign(request)
    assert p[1].x.tested[0][2] == p[2].x.tested[0][2]
    return int.from_bytes(p[1].x.tested[0][2][:8], "big") / 2**64


if __name__ == "__main__":
    print("Signer 1 is hit and joins new sessions of the good signer 2. Nonces of signer 1 in sums on two challenges or more, three keys a line.")
    for event, name in (("copy", "a copy"), ("new list", "a restart, then the new list"), ("old list", "a restart, then the first request again")):
        for part, words in (("handles", "tags and gates alone"), ("token", "no handles in the token"), ("ssid", "no handles in ssid"), ("", "control, all parts")):
            print(f"{name}, {words}:", "; ".join(each([(new_sessions, event, part, seed) for seed in "abc"])))
    print("\nA copy of signer 1 is shown a second message on the list, and signer 2 binds once.")
    for part, falls, words in (("tags", False, "no test of tags"), ("", False, "control, all parts"), ("", True, "all parts, and signer 2 falls later")):
        print(f"{words}:", "; ".join(each([(second_message, part, falls, seed) for seed in "abc"])))
    print("\nBoth signers are copied, all parts:", tally(each([(all_copied, seed) for seed in "abcd"])))
    print("\nThe coordinator's choice between two challenges, 400 sessions of three attempts. The least of two uniform values has mean 1/3.")
    for part, words in (("gates", "no gates"), ("", "control, all parts")):
        x = np.array(each([(choice, part, trial) for trial in range(400)]))
        print(f"{words}: the first challenge has mean {x.mean():.2f} +- {x.std() / sqrt(len(x)):.2f}")
