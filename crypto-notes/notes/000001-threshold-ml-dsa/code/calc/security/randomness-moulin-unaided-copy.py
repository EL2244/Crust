"""Unaided Moulin: a copy of a ready batch or of the online rounds gives the key from two branches.

Run: python3 randomness-moulin-unaided-copy.py   (under a minute)
The signers follow the four online rounds on messages (_moulin_unaided_online.py says what is ideal). A copy is a
snapshot of a process that is resumed later. The adversary holds the coordinator and the memory of the corrupt signers,
and sees messages alone of all others. Branch 1 is a true run. In branch 2 the copies meet another challenge, by a false
W or a second message, and get the replies of branch 1 to rounds 2 and 3. A cover reads only the reply to round 3, so it
is the same in both branches. The covers sum to zero if branch 1 passed, and both responses open. Else their sum cancels
in the difference of the last sums. A key counts if it equals s1 and signs a new message for the verifier of the package
cryptography. Beside a good signer the play is judged on the piece of s1 that the copied signer holds in this batch.
"""
import copy

from _mldsa65 import GAMMA1, challenge, divide, expand_a, high, inverse, mul, ntt, report, sample_in_ball, sig_decode, unpack
from _moulin_unaided_online import *

APPROVED, SECOND = b"approved", b"also approved"


def run(public, signers, listed, message, sent=None, lie=lambda number, view, total: total):
    """A request from round 1 to round 4. It gives the coordinator's view and the last messages."""
    view = View(public, listed, message)
    sent = sent or {p.i: p.request(listed, message) for p in signers}
    for number in (1, 2, 3):
        reply = lie(number, view, sum(sent.values()) % P)
        view.take(reply)
        sent = {p.i: p.step(reply) for p in signers}
    return view, sent


def approve(signers, message):
    for p in signers:
        p.consent = message


def forges(pk, s1, rng, message=b"never approved"):
    """Signs from s1 and the public key alone."""
    A, t1, mu = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), message_hash(pk, message)
    for _ in range(300 if s1 is not None and np.abs(s1).max() < 5000 else 0):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        if sig := finish(A, t1, w1, ct, c, y + zmul(c, s1)):
            return stock_accepts(pk, message, sig)
    return False


def short(total):
    """True if a sum of last messages shows a response, that is, if the covers cancelled."""
    return bool(np.abs(centre(total % Q)).max() < GAMMA1)


def branches(seed, size, hit, good=(), at="request", false_w=True, old_check=True, pads_read_replies=True, attempts=8):
    """Signers in hit are copied, those in good run once, and all others are corrupt. The copy is taken after the step
    named in at: ready, approval or request. With None there is no copy, and branch 2 takes fresh attempts."""
    rng = np.random.default_rng(seed)
    public, signers, (key, hidden) = ready_batch(size, 2 * attempts, rng, pads_read_replies)
    corrupt, listed = [p for p in signers if p.i not in hit and p.i not in good], list(range(attempts))
    snapshot = lambda: [copy.deepcopy(p) for p in signers if p.i not in good]
    taken = {"ready": snapshot()}
    approve(signers, APPROVED)
    taken["approval"] = snapshot()
    first = {p.i: p.request(listed, APPROVED) for p in signers}
    taken["request"] = snapshot()
    one, sent = run(public, signers, listed, APPROVED, first)
    resumed, shift, message = taken.get(at, signers), 0 if at else attempts, SECOND if at == "ready" else APPROVED
    if at in ("ready", None):
        approve(resumed, message)  # a second approval

    def lie(number, view, total):
        old = lambda: np.concatenate([one.replies[number].get(b - shift, np.zeros(SIZES[number], np.int64)) for b in view.live])
        if number == 1:
            return ((old() if at else total) + false_w * 1024 * (np.arange(len(total)) % 768 == 0)) % P
        return old() if old_check else total
    two, sent2 = run(public, resumed, [a + shift for a in listed], message, {p.i: first[p.i] for p in resumed} if at == "request" else None, lie)

    def bare(view, messages):
        """The sum of the last messages of the hit signers, less their pads under the keys of the corrupt ones."""
        total = sum(messages[h] for h in hit)
        for h in hit:
            for p in corrupt:
                total = total - (1 if h < p.i else -1) * view.pad(p.keys[h], min(h, p.i), max(h, p.i), 4)
        return view.split(total % P)

    replayed = sum(sent[g] for g in good)  # a good signer sends nothing new, so its old message stands in
    z, z2 = one.split(sum(sent.values()) % P), two.split((sum(sent2.values()) + replayed) % P)
    own, own2, out = bare(one, sent), bare(two, sent2), []
    for a in one.live:
        if (b := a + shift) in two.live:
            over = lambda x: divide(x.reshape(L, N), one.picks[a][3] - two.picks[b][3])
            opened = over(z[a] % Q - z2[b] % Q) if short(z[a]) and short(z2[b]) else None
            difference, piece = over(centre(z[a] - z2[b], P)), over(centre(own[a] - own2[b], P))
            # The judge: only the lines from here on read honest state.
            wins = lambda s: s is not None and bool((s == key.s1).all()) and forges(key.pk, s, rng)
            out.append(dict(passed=bool(hidden[a]["cells"][one.admitted(a)].any()), first=short(z[a]), second=short(z2[b]),
                            mask=bool((-one.replies[3][a] % P == hidden[a]["phi"]).all()), opened=wins(opened), difference=wins(difference),
                            same=all((sent[h] == sent2[h]).all() for h in hit),
                            piece=0 if piece is None else int((piece % Q == sum(signers[h].s1 for h in hit) % Q).sum())))
    return out


def from_signatures(x, y):
    """s1 from two signatures on one nonce, or None. The first two polynomials are searched for the offsets of Pick."""
    (ct, z, _), (ct2, z2, _) = sig_decode(x), sig_decode(y)
    over = intt(inverse(ntt(sample_in_ball(ct) - sample_in_ball(ct2))))
    s = mul(over, z - z2)
    if np.abs(centre(s[2:])).max() > 4:
        return None
    turns = np.array([np.roll(np.concatenate([over, -over]), e)[:N] for e in range(512)])
    for i in (0, 1):
        near = np.abs(centre(s[i, :4] - turns[:, None, :4] + turns[None, :, :4])).max(-1) <= 4
        for e, f in np.argwhere(near)[:1]:
            s[i] += turns[f] - turns[e]
    return centre(s)


def signatures(public, signers, listed, message):
    approve(signers, message)
    view, sent = run(public, signers, listed, message)
    totals = view.split(sum(sent.values()) % P)
    return {a: sig for a in view.live if (sig := view.assemble(a, totals[a]))}


def refuses(signer, listed):
    try:
        signer.request(listed, APPROVED)
    except Refused:
        return True
    return False


count = lambda rows, name: sum(r[name] for r in rows)
seen = []
for seed, size, hit, at, name in ((3, 3, [1], "request", "A, 3 signers, copy after the request, one approval"),
                                  (17, 17, [9], "request", "A, 17 signers, copy after the request, one approval"),
                                  (6, 3, [1], "approval", "A, 3 signers, copy after the approval, one approval"),
                                  (7, 3, [1], "ready", "A, 3 signers, copy of the ready batch, two approved messages"),
                                  (4, 3, [0, 1, 2], "request", "B, 3 signers, the coordinator alone, one approval each")):
    seen += (rows := branches(seed, size, hit, at=at, false_w=at != "ready"))
    yes, no = [r for r in rows if r["passed"]], [r for r in rows if not r["passed"]]
    report("event", f"{name}; branch 1 passed: branch 2 opens in {count(yes, 'second')} of {len(yes)} attempts,"
           f" key and forgery from both responses in {count(yes, 'opened')}", count(yes, "opened") == len(yes) > 0)
    report("event", f"{name}; branch 1 was rejected: branch 2 opens in {count(no, 'second')} of {len(no)} attempts,"
           f" key and forgery from the difference in {count(no, 'difference')}", count(no, "difference") == len(no) > 0)
passes = [r["passed"] for r in seen]
print(f"        in branch 1 the accept bit is 1 in {sum(passes)} of these {len(seen)} attempts; in these alone the response opens:"
      f" {passes == [r['first'] for r in seen]}, and the reply to round 3 is minus phi: {passes == [r['mask'] for r in seen]}")
assert all(r["passed"] == r["first"] == r["mask"] == r["second"] and not r["same"] for r in seen)

for text, rows, new in (("A, no copy: fresh attempts, a false W and the old replies to rounds 2 and 3", branches(3, 3, [1], at=None), True),
                        ("A, a copy, a false W and then true sums", branches(3, 3, [1], old_check=False), True),
                        ("A, a copy, the true W, so the old messages again", branches(3, 3, [1], false_w=False), False)):
    keys = sum(r["opened"] or r["difference"] for r in rows)
    report("control", f"{text}: branch 2 opens in {count(rows, 'second')} of {len(rows)} attempts, key in {keys}", keys or new and count(rows, "second"))
    assert all(r["same"] != new for r in rows)
for kind, text, rule in (("control", "pads as specified", True), ("event", "a variant whose pads read no reply", False)):
    rows = branches(3, 3, [1], good=[2], pads_read_replies=rule)
    right, keys = [r["piece"] for r in rows], sum(r["opened"] or r["difference"] for r in rows)
    report(kind, f"one corrupt, one copied, one good, {text}: the piece of the copied signer is right at {min(right)} to {max(right)}"
           f" of 1280 places, key in {keys} of {len(rows)}", min(right) == 1280 if kind == "event" else max(right) > 4)
    assert keys == 0  # the good signer answers once, so its own piece is missing in both

rng = np.random.default_rng(5)
public, signers, (key, _) = ready_batch(3, 32, rng)
copies, listed = copy.deepcopy(signers), list(range(32))
one, two = signatures(public, signers, listed, APPROVED), signatures(public, copies, listed, SECOND)
tried = {(a, b): from_signatures(one[a], two[b]) for a in one for b in two}  # the outsider tries all pairs
won = {pair for pair, s in tried.items() if s is not None and (s == key.s1).all() and forges(key.pk, s, rng)}
twins = {(a, b) for a, b in tried if a == b}
print(f"        3 signers, all copied before two requests with true replies: of 32 attempts {len(one)} sign the first message and {len(twins)} sign both")
report("event", f"B, an outsider, two signatures on one attempt: key and forgery from {len(won & twins)} of {len(twins)} pairs", twins <= won and twins)
report("control", f"an outsider, two signatures on two attempts: key from {len(won - twins)} of {len(tried) - len(twins)} pairs", won - twins)
public, signers, _ = ready_batch(3, 4, rng)
early = copy.deepcopy(signers[1])
signatures(public, signers, [0], APPROVED)
approve(signers, APPROVED)
report("control", "no copy: a second request for a spent attempt", not refuses(signers[1], [0]), ("answered", "refused"))
report("control", "a copy of the ready batch, with no approval of its own", not refuses(early, [0]), ("answered", "refused"))
