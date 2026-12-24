#!/usr/bin/env python3
"""Repeats and copies in the forms of Rime whose coordinator audits nonces, on the Python reference at full size.
Run: python3 randomness-rime-audits.py      (it imports code/rime/reference)

Part 1. A first session runs under the honest coordinator. In a second one the coordinator asks a hit party alone for
Commit and Reveal, and picks the audits so that one meets an attempt that this party answered in the first. The
application approves both Reveals, on one message. The adversary reads messages and the states of corrupt parties.
A share counts as read if both of its parts equal the true ones, and the key if it signs a message that nobody
approved for the verifier of the package cryptography.
Part 2. The advice on salts and on stuck sources in these forms.
Part 3. A copied run of key generation in the suites that have no locks.
Links are ideal, and a copy is a copy of the objects of the reference."""
from multiprocessing import Pool

from _rime_judged import *

MESSAGE = b"approved"


def committed(x, co, hd, name, modes):
    """Commit on a new salt. In the clear form the handles of the others are those of the first session."""
    place, hds = co.S.index(x.i), split(getattr(co, "hds", b""), 64)
    more = b"".join(hds[:place] + [hd] + hds[place + 1:]) + le(modes, 1) if hds else b""
    return x.commit(hd + fresh(f"{name}/salt") + core.set_code(co.S) + more, fresh(f"{name}/next", 48))


def opened_seeds(x, co, i, hd, name, wanted, commit=True):
    """The second session, at party i alone. Gives the seeds that its Reveal opens, by attempt."""
    P, cm = co.P, committed(x, co, hd, name, 1)[:64] if commit else co.m[i].cm
    aud, cms = aud_for(P, wanted, name), [cm if l == i else fresh(f"{name}/cm/{l}", 64) for l in co.S]
    value = x.reveal(hd + aud + b"".join(cms) + bytes(sign.padded_size(P, P.K)) + b"\0" + MESSAGE, yes)
    size = 48 * (P.T if P.form == "clear" and P.L > 1 else 1)
    return dict(zip(open_form.audited(P, aud), (split(s, 48) for s in split(value[48:48 + 4 * size], size))))


def read_share(co, i, seeds):
    """Takes the nonce of the first session off a response, and divides by the challenge. The image gives the second part."""
    g, P, m = co.g, co.P, co.m[i]
    for at, z in m.z.items():
        if (k := co.live[at]) in seeds:
            if P.form == "clear":
                tk = clear_form.token(g, i, m.hd, m.salt, co.S, co.hds)
                y = clear_form.nonce_of(g, i, k, seeds[k][0], tk, co.rl, dict(zip(clear_form.others(P, i, co.S), seeds[k][1:])))[1]
            else:
                y = open_form.nonce_of(g, i, k, seeds[k][0], core.H(P, b"token", [g.gid, le(i, 2), m.hd, m.salt, core.set_code(co.S)]), P.place(i, co.S))[1]
            first = divide(z - y[:P.n1], co.picks[at].c)
            second = core.share_image(P, g.images, i, co.S) - core.image(P, g.rho, np.concatenate([first, np.zeros(P.n2, np.int64)]))
            return np.concatenate([core.centred(first), 4 * core.centred(second % q)])


def play(job):
    """Whether the coordinator read the shares of all hit parties, and whether they sign with the shares of the others, if these are corrupt."""
    byte, T, N, event, hit, n = job
    key, S, name = born(byte, T, N), tuple(range(1, T + 1)), f"{byte}/{T}/{N}/{event}/{hit}/{n}"
    xs = {i: signer(key, i) for i in S}
    handles = offers(xs, name)
    copies = {i: copy.deepcopy(xs[i]) for i in hit}

    def carry(step, i, request, call):
        value = call(request)
        if step == 2 and event == "copy after Commit" and i in hit:
            copies[i] = copy.deepcopy(xs[i])
        return value

    co, end = judged(xs, MESSAGE, name, handles, carry=carry)
    got = {}
    for i in hit:
        x, hd = copies[i], handles[i]
        if "copy" not in event:  # the party itself makes a new offer, on the same bytes or on new ones
            x = xs[i]
            hd = offers({i: x}, name if event == "repeat" else name + "/new")[i]
        answered = [co.live[at] for at in co.m[i].z]
        got[i] = read_share(co, i, opened_seeds(x, co, i, hd, f"{name}/second/{i}", answered, event != "copy after Commit"))
    true = all((got[i] == core.share(key.P, key.shares[i].pieces, i, S)).all() for i in hit)
    s1 = sum(x[:key.P.n1] for x in got.values()) * pow(key.P.L, -1, q)
    return true, signs_alone(key.g, (s1 + rest(key, set(S) - set(hit), S)) % q)


print("Part 1. Successes in two plays. The co-signers of a hit party run honestly, and their states serve only in case A, after the read.")
print("form | T of N | event | one hit, the others good: its share | A, the others corrupt: the key | B, all hit and nobody corrupt: the key")
rows = [(byte, T, N, event) for byte in (OPEN, CLEAR) for T, N in ((2, 3), (3, 5)) for event in ("repeat", "copy after Offer", "copy after Commit", "control, new bytes")]
with Pool() as pool:
    done = pool.map(play, [(*row, hit, n) for row in rows for hit in ((1,), tuple(range(1, row[1] + 1))) for n in range(2)], 1)
for at, (byte, T, N, event) in enumerate(rows):
    one, every = (list(map(sum, zip(*done[4 * at + k:4 * at + k + 2]))) for k in (0, 2))
    print({OPEN: "open", CLEAR: "clear"}[byte], f"| {T} of {N} | {event} | {one[0]} | {one[1]} | {every[1]}")


def hedged(byte, hedge):
    """Party 1 replaces the salt by a hash of seed, salt and fresh bytes, as section 10 of specs/rime.md advises for other forms."""
    key = born(byte, 2, 3)

    def carry(step, i, request, call):
        if hedge and (step, i) == (2, 1):
            request = request[:64] + core.HK(b"hedge", [key.seeds[1], request[64:96], fresh("hedge")], 32) + request[96:]
        return call(request)
    return judged({i: signer(key, i) for i in (1, 2)}, MESSAGE, "hedge", carry=carry)[1]


class Stuck(clear_form.ClearSigner):
    """A signer whose source always gives the same 48 bytes. Its host compares the state that Commit serves with the next one."""

    def offer(self, _, mode=0): return super().offer(fresh("stuck", 48), mode)

    def commit(self, request, _):
        served = self.states[request[:64]]
        value = super().commit(request, None)
        following = self.states[value[-64:]]
        if {"handles": following.hd == served.hd, "seeds": following.nonce_seeds[0] == served.nonce_seeds[0]}.get(self.test):
            self.states.clear()
            raise Abort("a stuck source")
        return value


def stuck(test):
    """The coordinator takes the two modes in turn, so no handle equals the one before it."""
    key = born(CLEAR, 2, 3)
    xs = {1: Stuck(key.shares[1], key.seeds[1]), 2: signer(key, 2)}
    xs[1].test = test
    co, end = judged(xs, MESSAGE, "stuck", next_mode=1)
    if end[0] != "signed":
        return "no session runs, suspects %s" % end[1]
    hd = committed(xs[1], co, co.next[1], "stuck/other mode", 2)[-64:]
    got = read_share(co, 1, opened_seeds(xs[1], co, 1, hd, "stuck/second", [co.live[at] for at in co.m[1].z]))
    return "share read: %s" % (got == core.share(key.P, key.shares[1].pieces, 1, co.S)).all()


print("\nPart 2. An honest signer at 2 of 3. The coordinator is honest in the plays on salts, and acts as in part 1 in those on a stuck source.")
for byte, form in ((OPEN, "open"), (CLEAR, "clear")):
    print(form, "form, party 1 hedges the salt:", *hedged(byte, True), "| control, no hedge:", *hedged(byte, False))
for test in ("nothing", "handles", "seeds"):
    print("clear form, stuck source, the host compares", test + ":", stuck(test))


def cancel(P, rho, own, read):
    """A corrupt dealer lists its image less those that it read and whose pieces the corrupt parties lack. It takes a piece
    that only corrupt parties hold."""
    mine = min(own, key=lambda U: len({*U} & CORRUPT))
    return {mine: core.image(P, rho, own[mine]) - sum(t for U, t in read.items() if U not in own)}


print("\nPart 3. 3 of 4, parties 3 and 4 corrupt. Both honest parties certify and recover. The corrupt parties sign alone:")
CORRUPT = {3, 4}
for byte in (9, 10, 13, 14, 16):
    out = []
    for hit in ((1,), (2,), ()):
        key = crooked(byte, 3, 4, CORRUPT, "plant", hit, cancel)
        out.append(signs_alone(key.g, sum(key.own.values())[:key.P.n1]))
    print("suite %d | the dealer, party 1, copied: %s | control, party 2 copied: %s | control, no copy: %s" % (byte, *out))


class NoTags(clear_form.ClearSigner):
    """Sign with no test (V18): the listed tags are taken as true."""

    def sign(self, request):
        s, head = self.states[request[:64]], 64 + 48 * self.P.T
        return super().sign(request[:head] + b"".join(self.tag_gate(s, j, j)[:32] for j in s.S if j != self.i))


def stand_in(byte, kept, n):
    """3 of 3. Party 3 has cancelled the image of party 2, and the coordinator plays place 2 with the piece zero and keys of its own."""
    key = crooked(byte, 3, 3, CORRUPT, "cut", (2,), cancel)
    other = Record(g=key.g, i=2, key=fresh("own key"), session_seed=fresh("own session key"), estimates={}, pieces={(1, 3): np.zeros(2816, np.int64)},
                   pair={1: fresh("a guess"), 3: key.shares[3].pair.get(2)})
    xs = {1: signer(key, 1), 2: signer(key, 2, other), 3: signer(key, 3)}
    if byte == CLEAR:
        xs[2] = NoTags(other, fresh("own seed"))
        xs[1] = xs[1] if kept else NoTags(key.shares[1], key.seeds[1])

    def carry(step, i, request, call):
        if i > 1:  # the adversary sends each response that its rule accepts
            with changed("short", lambda *_: True):
                return call(request)
        with changed("require", lambda _, *a: TRUE(*a)), skips(*[] if kept else ["session signature"]):
            return call(request)
    with lenient():
        try:
            return judged(xs, MESSAGE, f"stand-in/{n}", carry=carry)[1][0] == "signed"
        except (AttributeError, KeyError):  # the reply of party 1 holds no response
            return False


print("\n3 of 3, party 3 corrupt, the run of party 2 copied, party 1 sound. Sessions that sign with no step of party 2:")
CORRUPT, TRUE = {3}, core.require
for byte, form, test in ((OPEN, "open", "session signatures (V20)"), (CLEAR, "clear", "tags (V18)")):
    print(form, "form |", " | ".join("%s %s: %d of 3" % (word, test, sum(stand_in(byte, kept, n) for n in range(3))) for word, kept in (("with", True), ("without", False))))
