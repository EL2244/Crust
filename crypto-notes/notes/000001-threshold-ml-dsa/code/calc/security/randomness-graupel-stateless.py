"""Graupel with no state, and Graupel under a repeated string or a copy: two responses on one nonce give the key.

Run: python3 randomness-graupel-stateless.py   (about three minutes)
The parties are those of _graupel.py (specs/graupel.md on messages at its sizes, with an ideal evaluation), three of three.
The plain stateless change puts a PRF value on the request in the place of the fresh string, and keeps nothing between
runs. Inside a run the party keeps its batch. The coin toss stays, so the names of the blocks follow from the request and
the coin keys. All checks stay.
The coordinator runs one request twice and moves one value of the sum of bodies in the second reply to P3. It opens both
responses of an attempt that passes twice, takes off the offsets and divides. An outsider reads two signatures alone.
Controls: the same reply twice; new strings at all signers, or at one; a second reply with no copy.
The last lines count passes on blocks in the clear (sections 5 and 6), under challenges that pass the filters.
"""
from _graupel import *

deal, S, MSG, ALL = Deal(3, 3, "stateless"), (1, 2, 3), b"approved", range(7)
kid = Hash("key", deal.group)


def approving(*messages):
    app = Application()
    for m in messages:
        app.approve(kid, S, b"", m)
    return app


def stateless(i, msg):
    """A new process on the stored record, whose string is a function of the request."""
    string = lambda n: PRF(deal.records[i]["ck"], "request", kid, bytes(S), msg).read(n)
    return deal.party(i, source=string, application=approving(msg))


def shift(j, body):
    body = body.copy()
    body[0] += 1024  # one step of w_1
    return body


def commit(parties):
    """P1 to P3."""
    co = Coordinator(deal.group)
    one = each(parties, "P1", co.task(1, S))
    return co, each(parties, "P3", co.relay(each(parties, "P2", co.relay(one))))


def respond(co, three, parties, change=None, msg=MSG):
    """End to R3. Gives challenge and response, less its offset, of each attempt whose lock opened, and the signatures."""
    each(parties, "End", co.after_P3(three, change))
    _, sent = session(co, parties, ALL, msg)
    out = {}
    for j, (k, _, _, c) in co.picked.items():
        lock, z = co.sums(j, sent)
        z = co.unmask(j, z, decode(lock, 3)) - samplers.offset(k)
        if np.abs(z).max() < 2**20:
            out[j] = c, z
    return out, {j: s for j in co.picked if (s := co.finish(j, sent))}, sent


def key_from(one, two):
    """The judge counts the attempts that opened twice, and those that give the true s1 and a forgery under the stock verifier."""
    both = [j for j in one if j in two]
    assert both
    found = [s1_from_two(one[j][1], one[j][0], two[j][1], two[j][0]) for j in both]
    return sum(x is not None and bool((x == deal.secret["s"][:5]).all()) and forges(deal.pk, x) for x in found), len(both)


def tell(kind, text, good, both):
    report(kind, f"{text}: {good} of {both} attempts that open twice", good == both if kind == "play" else good, words)


def twice(first, second, change=shift):
    one, two = (respond(*commit(p), p, c) for p, c in ((first, None), (second, change)))
    return key_from(one[0], two[0]), one[2] == two[2]


def from_signatures(a, b):
    """The first two polynomials carry unknown offsets X^e - X^e2. The pair that leaves a short quotient is the true one."""
    (t, z, _), (t2, z2, _) = mldsa.sig_decode(a), mldsa.sig_decode(b)
    c, c2, unit = mldsa.sample_in_ball(t), mldsa.sample_in_ball(t2), np.eye(5, 256, dtype=np.int64)
    s, u = s1_from_two(z, c, z2, c2), s1_from_two(unit, c, 0 * unit, c2)[0]
    turns = np.array([samplers.xpow(u, e) for e in range(512)])
    for n in (0, 1):
        fit = np.abs(centred(s[n, :3] - turns[:, None, :3] + turns[None, :, :3], q)).max(-1) <= 4
        if not fit.any():
            return None
        e, e2 = np.argwhere(fit)[0]
        s[n] = centred(s[n] - turns[e] + turns[e2], q)
    return s


words = ("s1 and a forgery", "nothing")
group = lambda make: {i: make(i) for i in S}
sound = lambda name: lambda i: deal.party(i, source=Source(f"{name} {i}"), application=approving(MSG))
stuck = lambda i: deal.party(i, source=Source(f"stuck {i}", stuck=True), application=approving(MSG))

print("The plain stateless change, nobody corrupt, one approved message")
again = lambda: group(lambda i: stateless(i, MSG))
tell("play", "the coordinator moves the sum of w in a second run", *twice(again(), again())[0])
got, same = twice(again(), again(), None)
tell("control", f"the same reply twice (equal messages of R3: {same})", *got)
tell("control", "as specified, with new strings in the second run", *twice(group(sound("a")), group(sound("b")))[0])

print("As specified, one approved message")
tell("play", "each string repeats, at the one honest signer by its source and at the others by choice", *twice(group(stuck), group(stuck))[0])
tell("control", "one signer draws a new string", *twice(group(stuck), {**group(stuck), 2: sound("c")(2)})[0])
parties = group(sound("d"))
co, three = commit(parties)
copies = group(lambda i: parties[i].clone())
first = respond(co, three, parties)[0]
tell("play", "copies taken after P3, before the reply that sums w", *key_from(first, respond(co, three, copies, shift)[0]))
for drop in ((), ("order",)):
    for p in parties.values():
        p.drop = frozenset(drop)
    try:
        got, why = key_from(first, respond(co, three, parties, shift)[0])[0], "answered"
    except Refuse as e:
        got, why = 0, f"refused ({e})"
    report("control", f"no copy{', and no test of the order of steps' if drop else ''}: the second run is {why}", got, words)

print("As specified, copies of a batch on true replies, two approved messages, an outsider")
parties = group(lambda i: deal.party(i, source=Source(f"e {i}"), application=approving(b"one", b"two")))
co, three = commit(parties)
copies = group(lambda i: parties[i].clone())
one, two = respond(co, three, parties, msg=b"one")[1], respond(co, three, copies, msg=b"two")[1]
both = [j for j in one if j in two]
found = [from_signatures(one[j], two[j]) for j in both]
report("play", f"two signatures on one attempt, {len(both)} pairs", all(x is not None and (x == deal.secret["s"][:5]).all() and forges(deal.pk, x) for x in found) and both, words)
report("control", "two signatures on two attempts", any(forges(deal.pk, from_signatures(one[i], two[j])) for i in one for j in two if i != j), words)

rng, s, gamma = np.random.default_rng(1), deal.secret["s"], deal.secret["Gamma"]


def passes_test(a):
    while not samplers.Filters(c := mldsa.sample_in_ball(rng.bytes(48))):
        pass
    return block.accepts(block.v_of(a["E"] + a["r"], c, a["u"], block.e_of(c), gamma), a["cell"])


attempts = [dict(a, u=block.u_of(a["x"], s)) for n in range(200) for a in deal.loaded.ev.clear(rng.bytes(48))[1]]
first = [a for a in attempts if passes_test(a)]
second = sum(passes_test(a) for a in first)
print(f"of {len(attempts)} attempts {len(first)} pass ({len(first) / len(attempts):.2f}); of these {second} pass a second challenge ({second / len(first):.2f})")
runs = []
for a in attempts:
    passed = np.cumsum([passes_test(a) for _ in range(60)])
    runs += [int(np.argmax(passed == 2)) + 1] if passed[-1] >= 2 else []
print(f"within 60 runs {len(runs)} of {len(attempts)} nonces pass twice ({len(runs) / len(attempts):.2f}), after a median of {np.median(runs):.0f} runs")
