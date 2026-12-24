#!/usr/bin/env python3
"""What fails in the open and the clear form of Rime when one part is left out, on the Python reference at full size.
Run: python3 attacks-rime-names.py      (it imports code/rime/reference)

Each play of the first table drops one rule of specs/rime-variants.md sections 6 and 7 or of the clear form, and runs
again with this rule. Groups are 2 of 3 unless a line says otherwise. A session ends signed (for the verifier of the package
cryptography), convicted with the named parties, or failed with the suspects. Links are authentic with no code, and some
plays let them deliver at a wrong place. In the play on blurs nonces are ideal Gaussians, of which the rule reads one
inner product, and the squared shift Q is set by hand."""
from collections import Counter
from math import comb
from multiprocessing import Pool

from _rime_judged import *

MESSAGE, TRUE = b"approved", core.require
FORM = {OPEN: "open", CLEAR: "clear"}


def told(end): return end[0] if end[0] == "signed" else f"{end[0]} {end[1]}"
def tally(ends): return ", ".join(f"{n} {x}" for x, n in sorted(Counter(map(told, ends)).items()))


# The coordinator lies.

def stands_in(kept):
    """3 of 5, set 123. Party 5 is corrupt and holds the one piece that goes to party 3. It plays place 3 with a session key of its own."""
    key = born(OPEN, 3, 5)
    known = key.shares[5].pieces
    other = Record(g=key.g, i=3, key=fresh("own key"), session_seed=fresh("own session key"), estimates={}, pair={}, pieces={U: known.get(U, 0 * known[1, 2]) for U in core.held(key.P, 3)})
    xs = {1: signer(key, 1), 2: signer(key, 2), 3: signer(key, 3, other)}

    def carry(step, i, request, call):
        if i == 3:
            return call(request)
        with changed("require", lambda _, *a: TRUE(*a)), skips(*[] if kept else ["session signature"]):
            return call(request)
    with lenient():
        try:
            return "a signature of set 123 with no step of party 3: %s" % (judged(xs, MESSAGE, "stands in", carry=carry)[1][0] == "signed")
        except AttributeError:  # the replies of 1 and 2 are empty
            return "parties 1 and 2 refuse"


def split_audits(byte, kept):
    """Nobody is corrupt. Parties 1 and 2 get one list and one sum, and two strings aud."""
    key, S = born(byte, 2, 3), (1, 2)
    xs = {i: signer(key, i) for i in S}
    handles = offers(xs, "split")
    cos = {i: coordinator(key.g, handles) for i in S}
    made = {i: xs[i].commit(b, fresh(f"split/next/{i}", 48)) for i, b in cos[1].commit_requests(salts(S, "split")).items()}
    for co in cos.values():
        co.commit_requests(salts(S, "split"))
        co.take_commitments(made)
    P, places = cos[1].P, (5, 6) if byte == CLEAR else (3,)
    asks = {i: co.reveal_requests(b"", MESSAGE, fresh(f"split/aud/{i}"))[i] for i, co in cos.items()}
    head = 96 + 64 * P.T
    asks[1] = asks[1][:head] + asks[2][head:]  # both get the sum for the audits of party 2
    drop = changed("H", lambda H, P, tag, parts, *size: H(P, tag, [b"" if tag == b"session" and k in places and not kept else x for k, x in enumerate(parts)], *size))
    with drop:
        opened = {i: xs[i].reveal(b, yes) for i, b in asks.items()}
        vouch = opened[1][-32:] if byte == CLEAR else opened[1][-keygen.SIG:]
        value = quiet(xs[2].sign, handles[2] + opened[1][:48] + opened[2][:48] + vouch)
    if value[:1] in (b"", b"\1") and (byte == CLEAR or not value):
        return "party 2 refuses"
    co = cos[2]
    pads = [sign.commitment(co.g, i, opened[i][:48], [core.set_code(S)])[1] for i in S]
    co.picks = [core.steer(co.g, co.mu, w) for w in core.opened(P, co.total, [open_form.only(P, pad, co.live) for pad in pads])]
    co.m[2].tops = split((co.m[2].sw - pads[1]) % 2**sign.pad_bits(P), P.n2)
    r = core.Reader(value)
    with lenient():
        if byte == CLEAR:
            r.number(1)
            co.m[2].codes, co.m[2].z, co.ssid = r.codes(2, P.K), {}, bytes(64)
            r.take(48 * int((co.m[2].codes == open_form.EXCUSE).sum()))
            co.read_responses(2, co.m[2], r, map(int, np.flatnonzero(co.m[2].codes == open_form.RESPOND)))
        else:
            co.take_responses(2, co.m[2], r)
    seen = open_form.audited(P, cos[1].aud)
    both = [at for at in co.m[2].z if co.live[at] in seen]
    out = "party 2 answers %d attempts that party 1 opened" % len(both)
    if byte == CLEAR:
        at = both[0]
        seed = split(opened[1][48:48 + 4 * 96], 96)[seen.index(co.live[at])][48:]
        out += ", and the first part of the piece that both halve shows modulo 2: %s" % parity(key, co.m[2].z[at], co.picks[at].c, co.live[at], co.rl, seed)
    return out


def parity(key, z, c, k, rl, seed):
    """Party 2 of set 12 answered with z = Y + c (s + 2 s'), for the piece s that it halves with party 1. The pair seed gives Y modulo 2."""
    bits = solve_mod(2, [(c, (z - clear_form.residue(key.P, 2, k, rl, {1: seed})[:1280]) % 2)])
    return bits is not None and bool((bits == pieces(key)[3,][:1280] % 2).all())


def false_dispute(kept):
    """Nobody is corrupt. After a session the coordinator calls Attest, and then Accuse on what party 2 signed for another cell."""
    key = born(CLEAR, 2, 3)
    xs = {i: signer(key, i) for i in (1, 2)}
    co, end = judged(xs, MESSAGE, "dispute")
    xs[1].attest(co.m[1].hd + le(2, 2) + le(0, 1), fresh("attest"))
    with changed("identity_verifies_afresh", lambda verifies, *a: verifies(*a) or not kept):
        pair = quiet(xs[1].accuse, co.m[1].hd + xs[2].attest(co.m[2].hd + le(1, 2) + le(1, 1), fresh("attest/2")))
    if not pair:
        return "party 1 refuses"
    at, z = next(iter(co.m[2].z.items()))
    seed = clear_form.cell_value(pair, clear_form.cell(clear_form.RESIDUE, co.live[at], co.rl))
    return "the pair key opens, and the first part of the piece that both halve shows modulo 2: %s" % parity(key, z, co.picks[at].c, co.live[at], co.rl, seed)


# The coordinator is honest, and a signer cheats.

class Excuses(open_form.OpenSigner):
    """It excuses each attempt, with a seed that it searches once it knows the session."""

    def sign(self, request):
        s = self.states[request[:64]]
        for k in range(self.P.drawn):
            s.coin_seeds[k] = next(x for n in range(999) for x in [fresh(f"coin/{k}/{n}", 48)] if open_form.coin_of(self.g, 2, k, x, s.ssid)[1] >= self.P.place(2, s.S).phi)
        with changed("outcome", lambda *_: open_form.EXCUSE):
            return super().sign(request)


def searched_coins(dropped, n):
    key = born(OPEN, 2, 3)
    xs = {1: signer(key, 1), 2: Excuses(key.shares[2])}

    def any_digest(coin_of, g, i, k, seed, ssid):
        digest, coin = coin_of(g, i, k, seed, ssid)
        return (LISTED[2 * k + 1] if dropped == "digest" and i == 2 else digest), coin

    def carry(step, i, request, call):
        value = call(request)
        if (step, i) == (2, 2):
            LISTED[:] = split(value[-64 - 128 * key.P.drawn:-64], 64)
        return value
    with changed("coin_of", any_digest), skips(*["the digests do not give the handle"] * (dropped == "handle")):
        return judged(xs, MESSAGE, f"coins/{n}", carry=carry)[1]


LISTED = []


class Searches(open_form.OpenSigner):
    """It picks the seeds of its nonces after the salt: for each attempt the one among 32 with the longest second part."""

    def commit(self, request, more):
        s, P = self.states[request[:64]], self.P
        tk = core.H(P, b"token", [self.g.gid, le(2, 2), s.hd, request[64:96], request[96:98]])
        tries = lambda k: [(int((y[1280:]**2).sum()), x) for n in range(32) for x in [fresh(f"seed/{k}/{n}", 48)] for y in [open_form.nonce_of(self.g, 2, k, x, tk, P.place(2, (1, 2)))[1]]]
        self.lengths, s.nonce_seeds = zip(*(max(tries(k)) for k in range(P.drawn)))
        s.listed = b"".join(open_form.opening(self.g, 2, b"nonce-seed", k, x, 0)[0] + s.listed[128 * k + 64:128 * k + 128] for k, x in enumerate(s.nonce_seeds))
        return super().commit(request, more)


def searched_nonces(kept):
    key = born(OPEN, 2, 3)
    xs = {1: signer(key, 1), 2: Searches(key.shares[2])}
    with skips(*[] if kept else ["the digests do not give the handle"]):
        end = judged(xs, MESSAGE, "nonces")[1]
    return told(end) + ", on nonces whose second part has %.3f times the variance of the row by the cheater's record" % (np.mean(xs[2].lengths) / 1536 / key.P.place(2, (1, 2)).V) * (end[0] == "signed")


class Wide(open_form.OpenSigner):
    """On the attempts in bad its nonce has 40 values at 5.6 deviations and the others narrow, so that it passes Short and Spread.
    It responds on these attempts whatever the rule says."""

    def draws(self, s, ks):
        nonces, blur = super().draws(s, ks)
        for k in set(ks) & self.bad:
            y = nonces[k].copy()
            y[:1280] //= 8
            y[:1280:32] = int(5.6 * (32 * self.P.place(2, s.S).V)**.5) * (1 - 2 * (y[1:1280:32] < 0))
            nonces[k] = y
        return nonces, blur

    def sign(self, request):
        with changed("outcome", lambda *_: open_form.RESPOND):
            return super().sign(request)


def wide(dropped, n):
    key, name = born(OPEN, 2, 3), f"wide/{n}"
    xs, aud = {1: signer(key, 1), 2: Wide(key.shares[2])}, fresh(name + "/aud")
    told_aud = {"aud is told": aud, "aud is guessed": fresh(name + "/guess")}.get(dropped)
    xs[2].bad = set(open_form.live(key.P, told_aud) if told_aud else range(key.P.drawn))
    with skips(*["audit"] * (dropped == "audits")):
        return judged(xs, MESSAGE, name, aud=aud)[1]


class WrongHalves(clear_form.ClearSigner):
    def pair_seeds(self, s, k): return {1: fresh(f"half/{k}", 48)}


def halves(kept, n):
    """Party 2 draws its nonces on residues of its own. The rule is that the coordinator compares the pair seeds of audited attempts."""
    key = born(CLEAR, 2, 3)
    with changed("product", lambda product, *a: product(*a) if kept else []):
        return judged({1: signer(key, 1), 2: WrongHalves(key.shares[2], key.seeds[2])}, MESSAGE, f"halves/{n}")[1]


def careful(move, n):
    """Under all rules party 2 abstains on each attempt, or is silent at Sign."""
    key = born(OPEN, 2, 3)

    def carry(step, i, request, call):
        if (step, i) != (4, 2):
            return call(request)
        with changed("outcome", lambda *_: open_form.ABSTAIN):
            return call(request) * (move == "abstains")
    return judged({i: signer(key, i) for i in (1, 2)}, MESSAGE, f"careful/{n}", carry=carry)[1]


def escapes(x, count=20000):
    P = born(OPEN, 2, 3).P
    return "%.3f against %.3f" % (sum(not set(range(x)) & set(open_form.audited(P, fresh(f"escape/{x}/{n}"))) for n in range(count)) / count, comb(P.drawn - x, 4) / comb(P.drawn, 4))


def other_value(kept):
    """Two signers in one round trip. The local party 1 cheats: its first value has a false tag, which goes to party 2, and its second the true one."""
    key = born(CLEAR, 2, 3)
    xs = {i: signer(key, i) for i in (1, 2)}
    co = coordinator(key.g, offers(xs, "local"))
    co.take_commitments({i: xs[i].commit(b, fresh(f"local/next/{i}", 48)) for i, b in co.commit_requests(salts(xs, "local")).items()})
    asks = co.reveal_requests(b"", MESSAGE, fresh("local/aud"))
    true = xs[1].reveal(asks[1], yes)
    reply = two_signers.reveal_and_sign(xs[2], 1, two_signers.remote_request(co, 1, asks, true[:-32] + bytes(32)), yes)
    revealed, signed = two_signers.split_reply(co.P, reply)
    out = []
    for second in (true, true[:-32] + bytes(32)):
        try:
            with skips(*[] if kept else ["another local value"]):
                request = co.sign_requests({1: second, 2: revealed})[1]
            co.take_outcomes({1: copy.deepcopy(xs[1]).sign(request), 2: signed})
        except clear_form.Dispute as d:
            ys = copy.deepcopy(xs)
            return "convicted %s" % clear_form.settle(co, d, lambda i, b: ys[i].attest(b, fresh(f"local/attest/{i}")), lambda i, b: quiet(ys[i].accuse, b))[0] + "".join(out)
        except Abort as e:
            out.append(", after the coordinator refused the second value")


# The transport, a second coordinator or a stranger serves the adversary.

class Host:
    """Both ends of a link, with frames or with none."""

    def __init__(self, frames): self.frames = frames
    def wrap(self, x, step, request, value): return open_form.frame(x.g, x.i, step, request, value) if self.frames else value
    def unwrap(self, g, i, step, request, b): return open_form.heard(g, i, step, request, b) if self.frames else b


def crossed(byte, move, frames):
    """The link of party 1 delivers only replies that party 1 made, but at a wrong place."""
    key, second = born(byte, 2, 3), born(byte, 2, 3, run=1)
    xs, other = {i: signer(key, i) for i in (1, 2)}, signer(second, 1)
    host, stored = Host(frames), {}
    name = lambda tag: fresh(f"crossed/{tag}") + b"\0" * (byte == CLEAR)
    handles = offers(xs, "crossed")
    if move == "handle":  # the reply to an Offer under the second key arrives in place of the one under the first
        foreign = offers({1: other}, "crossed/other")[1]
        handles[1] = host.unwrap(key.g, 1, 1, name("offer"), host.wrap(other, 1, name("other offer"), foreign))
    if move == "stored":  # an earlier session leaves its replies in the store
        judged(xs, MESSAGE, "crossed/earlier", carry=lambda step, i, request, call: stored.setdefault((step, i), host.wrap(xs[i], step, request, call(request)))[64 * frames:])

    def carry(step, i, request, call):
        if i == 1 and move == "handle":
            value = quiet(*{2: (other.commit, request, fresh("crossed/next", 48)), 3: (other.reveal, request, yes), 4: (other.sign, request)}[step])
            return host.unwrap(key.g, 1, step, request, host.wrap(other, step, request, value))
        if (step, i) == (3, 1) and move == "stored":
            return host.unwrap(key.g, 1, step, request, stored[step, i])
        return host.unwrap(key.g, i, step, request, host.wrap(xs[i], step, request, call(request)))
    return tally([judged(xs, MESSAGE, "crossed", handles, carry=carry)[1]])


def relayed(kept):
    """With frames. Party 1 passes on bytes of another party, which bear the head of the reply that is due from party 1. The play names the links."""
    key = born(OPEN, 2, 3)

    def carry(step, i, request, call):
        sent = [("replies", open_form.frame(key.g, i, step, request, call(request)))]
        if (step, i) == (3, 1):
            sent.insert(0, ("relays" if kept else "replies", open_form.frame(key.g, 1, step, request, fresh("bytes of party 3", 4867))))
        return next(x for link, b in sent if link == "replies" and (x := open_form.heard(key.g, i, step, request, b)))
    return told(judged({i: signer(key, i) for i in (1, 2)}, MESSAGE, "relayed", carry=carry)[1])


class Complains(clear_form.ClearSigner):
    def sign(self, request): return b"\1" + le(1, 2)


def other_step(frames):
    """Suite 14 at 3 of 4 in mode 1, where the requests of Attest and Respond have one length. Party 2 complains about the
    tag of party 1, and the host of party 1 takes the Attest for a Respond."""
    key, ends = born(CLEAR, 3, 4), []
    for n in range(24):
        xs = {1: signer(key, 1), 2: Complains(key.shares[2], key.seeds[2]), 3: signer(key, 3)}
        host = Host(frames)

        def carry(step, i, request, call):
            ran, value = (5, quiet(xs[1].respond, request)) if (step, i) == (7, 1) else (step, call(request))
            return host.unwrap(key.g, i, step, request, host.wrap(xs[i], ran, request, value))
        ends.append(judged(xs, MESSAGE, f"step/{n}", mode=1, carry=carry)[1])
    return tally(ends)


def used_up(bound):
    """An eavesdropper sends a Commit on the handle of party 1 over a channel of its own, ahead of the coordinator."""
    key = born(OPEN, 2, 3)
    xs = {i: signer(key, i) for i in (1, 2)}
    handles = offers(xs, "used up")
    made_on = {hd: "coordinator" for hd in handles.values()}

    def serve(channel, request, call): return call(request) if made_on[request[:64]] == channel or not bound else b""
    serve("eavesdropper", handles[1] + bytes(32) + core.set_code((1, 2)), lambda b: xs[1].commit(b, fresh("used up/next", 48)))
    return tally([judged(xs, MESSAGE, "used up", handles, carry=lambda step, i, request, call: serve("coordinator", request, call))[1]])


def filled(shared):
    """The host of party 1 keeps at most four open states, for all coordinators together or for each. A second coordinator asks for four offers."""
    key, held = born(OPEN, 2, 3), Counter()
    xs = {i: signer(key, i) for i in (1, 2)}

    def offer(asker, name):
        held[None if shared else asker] += 1
        return offers({1: xs[1]}, name)[1] if held[None if shared else asker] <= 4 else b""
    for n in range(4):
        offer("second", f"filled/{n}")
    return told(judged(xs, MESSAGE, "filled", {1: offer("honest", "filled"), **offers({2: xs[2]}, "filled")})[1])


def spent(victims):
    """Each application approves the message for one Reveal with each signer set, and gives no further word. A second coordinator, which the victims also
    serve, runs Commit and Reveal first. The honest one then keeps its list of parties as section 6 says."""
    key = born(OPEN, 2, 3)
    xs, words = {i: signer(key, i) for i in (1, 2, 3)}, {(i, S): 1 for S in core.subsets(3, 2) for i in S}

    def approves(i):
        def test(gid, S, ctx, message):
            words[i, S] -= (left := words[i, S] > 0)
            return left
        return test
    for i, S in [x for x in words if x[0] in victims]:
        hd = xs[i].offer(fresh(f"spent/{i}/{S}", 48))
        cm = xs[i].commit(hd + bytes(32) + core.set_code(S), fresh(f"spent/next/{i}/{S}", 48))[:64]
        xs[i].reveal(hd + bytes(32) + cm * 2 + bytes(sign.padded_size(key.P, key.P.K)) + b"\0" + MESSAGE, approves(i))
    order, out, log = [1, 2, 3], set(), []
    for n in range(6):
        S = tuple(sorted([i for i in order if i not in out][:2]))
        end = judged({i: xs[i] for i in S}, MESSAGE, f"spent/{n}", carry=lambda step, i, request, call: quiet(xs[i].reveal, request, approves(i)) if step == 3 else call(request))[1]
        log.append("set %d%d %s" % (*S, told(end)))
        if end[0] == "signed":
            break
        order, out = [i for i in order if i not in end[1]] + end[1], out | set(end[1])
        out = out if len(out) < 2 else set()
    return "; ".join(log)


def outsider(pid, data, i, l, name, said, pair):
    """The judge of an outsider. said maps each party to its hash and signature."""
    g = keygen.check(data)
    if pid not in (None, g.d.pid) or len(name) != 69 or name[0] not in (clear_form.RESIDUE, core.TAG) or not clear_form.key_matches(g, pair, i, l):
        return []
    return [x for x, y in ((i, l), (l, i)) if keygen.identity_verifies(g.d.keys[x], b"attest", clear_form.attested(g, x, y, name, said[x][:64]), said[x][64:])
            and said[x][:64] != clear_form.claim(g, i, l, name, clear_form.cell_value(pair, name))]


def stranger(kept, maker="stranger"):
    """A stranger makes a group of its own, and signs a false hash under its key at each number in turn."""
    trusted, own, out = born(CLEAR, 2, 3), born(CLEAR, 2, 3, maker), []
    for i, l in ((1, 2), (2, 3), (3, 1)):
        name = clear_form.cell(core.TAG, i, bytes(64))
        said = {i: bytes(64) + keygen.identity_sign(own.seeds[i], b"attest", clear_form.attested(own.g, i, l, name, bytes(64)), bytes(32)), l: bytes(64 + keygen.SIG)}
        out += outsider(trusted.g.d.pid if kept else None, own.data, i, l, name, said, own.shares[i].pair[l])
    return "convicted %s" % out


def abstains(job, sessions=400000):
    """How often the first signer of 3 of 5 abstains in 1,000 attempts, and twice or more in 1,000 sessions, if Q is this fraction
    of its ceiling. A session has about 17 attempts with no excuse. The chance of each comes from line 4 of Rule in floating
    point, which is held against the reference on 3,000 attempts."""
    kind, fraction = job
    place, rng = born(OPEN, 3, 5).P.place(1, (1, 2, 3)), np.random.default_rng([kind, int(100 * fraction)])
    Q, phi = int(fraction * place.ceiling), place.phi / 2**64
    E = np.rint(rng.normal(Q + place.lnMZ, (2 * place.Z * Q)**.5, (sessions, 17)))  # the inner product of a Gaussian nonce has variance 2 Z Q
    g = rng.normal(size=E.shape)
    g = np.rint(2**28 * [0 * g, 0 * g + 2, 0 * g + g[:, :1], g][kind])
    p = 1 - np.minimum(np.exp(-(E + place.ceiling - Q + (2 * (place.ceiling - Q) * place.Z)**.5 * g / 2**28) / place.Z) / phi, 1)
    for e, x, chance, r in zip(E.flat, g.flat, p.flat, rng.random(3000)):
        assert (open_form.outcome(place, int(e), Q, int(x), 0, int(r * 2**64)) == open_form.ABSTAIN) == (r > 1 - chance)
    none = np.prod(1 - p, 1)
    return 1000 * p.mean() * phi, 1000 * (1 - none - none * (p / (1 - p)).sum(1)).mean()


def many(job): return tally([job[0](job[1], n) for n in range(job[2])])
def run(job): return job[0](*job[1:])


JOBS = [("open, session signatures (V20), 3 of 5, party 5 corrupt", (stands_in, False), (stands_in, True)),
        ("open, aud in ssid", (split_audits, OPEN, False), (split_audits, OPEN, True)),
        ("clear, audited and aud in ssid", (split_audits, CLEAR, False), (split_audits, CLEAR, True)),
        ("clear, the signature in Accuse (V26)", (false_dispute, False), (false_dispute, True)),
        ("open, an opened coin seed gives its digest, coins searched at Sign", (many, (searched_coins, "digest", 4)), (many, (searched_coins, "", 4))),
        ("open, the list gives the handle, the same move", (many, (searched_coins, "handle", 2)), (many, (searched_coins, "", 2))),
        ("open, the list gives the handle, nonces searched at Commit", (searched_nonces, False), (searched_nonces, True)),
        ("open, audits", (many, (wide, "audits", 6)), (many, (wide, "", 6))),
        ("open, aud after Commit", (many, (wide, "aud is told", 6)), (many, (wide, "aud is guessed", 6))),
        ("clear, audits compare pair seeds", (many, (halves, False, 4)), (many, (halves, True, 4))),
        ("clear, two signers, the local value is the one that was sent", (other_value, False), (other_value, True)),
        *((f"{FORM[byte]}, frames, {words}", (crossed, byte, move, False), (crossed, byte, move, True)) for byte in (OPEN, CLEAR)
          for move, words in (("handle", "a handle of another key"), ("stored", "a stored reply to another request"))),
        ("clear, frames, a step taken for another, 3 of 4", (other_step, False), (other_step, True)),
        ("open, the link carries own replies alone, with frames", (relayed, False), (relayed, True)),
        ("open, a handle is served on the channel of its offer", (used_up, False), (used_up, True)),
        ("clear, an outsider compares pid", (stranger, False), (stranger, True))]
FRACTIONS = (0.56, 0.61, 0.66)
with Pool() as pool:
    done = pool.map(run, [x for _, *pair in JOBS for x in pair], 1)
    rates = pool.map(abstains, [(kind, x) for kind in range(4) for x in FRACTIONS], 1)
    seconds = pool.map(spent, [(), (1,), (1, 2)], 1)
print("form and rule | without it | with it. A number before an end counts sessions.")
for k, (words, *_) in enumerate(JOBS):
    print(words, "|", done[2 * k], "|", done[2 * k + 1])
print("control, the same false hash under the keys of the trusted group:", stranger(True, "key"))
key = born(OPEN, 3, 5)
place, share = key.P.place(1, (1, 2, 3)), core.share(key.P, key.shares[1].pieces, 1, (1, 2, 3))
seen = [core.exponent(key.P, place, fips.sample_in_ball(65, fresh(f"c/{n}", 48)), share, 0 * share)[1] / place.ceiling for n in range(300)]
print("\nopen, first signer of 3 of 5: over 300 challenges Q of its share runs from %.2f to %.2f times the ceiling" % (min(seen), max(seen)))
print("at Q of %s times the ceiling: abstentions in 1,000 attempts | sessions in 1,000 with two or more" % ", ".join(map(str, FRACTIONS)))
for k, words in enumerate(("no blur", "one blur of two deviations for all sessions", "one blur for each session", "control, a new blur for each attempt")):
    print(words + ":", ", ".join("%.2f" % x for x, _ in rates[3 * k:3 * k + 3]), "|", ", ".join("%.1f" % x for _, x in rates[3 * k:3 * k + 3]))
print("\nopen, Live alone: the share of strings aud that audit none of x attempts among 15, against the formula:", "; ".join(f"x = {x}: {escapes(x)}" for x in (1, 3, 6)))
print("open, under all rules: party 2 abstains on each attempt: %s; it is silent at Sign: %s" % (many((careful, "abstains", 3)), many((careful, "silent", 3))))
print("open, under all rules: a second coordinator fills a shared bound on the states of party 1: %s | control, a bound for each coordinator: %s" % (filled(True), filled(False)))
print("open, under all rules: a second coordinator spends approvals first, and no application gives a further one. Sessions of the honest one:")
for who, log in zip(("control, at no party", "at party 1", "at parties 1 and 2"), seconds):
    print(who + ":", log)
