"""Plays on the tables of inputs of proofs/resets-lift-seeds.md: two variants of seals and notes, approval first, and links.

Run: python3 resets_links_inputs.py   (about a minute)
Processes take messages and make the tests of Tables A to D. Values are forms over a small field, with one variable for each value of a stream and for each product.
Set-ups, hashes, MACs and the KEM are ideal. Salts, names, Join, pads, seals, layer keys, items, copies, restarts, swaps, periods and falls are as in the text.
The key, a nonce and each opened value are one element of the field, and Verdict tests one sum of rows with no folds. A key generation opens rho and t, and a batch two masked values.
Steps on cores are Top and the nonce. A run has approval, Top, Shift, one check, Low and Release, and no test refuses a response. Shift shows c s under a mask and stands for Fetch, so one false top does what 32 attempts do in Proposition 20.
The message stands for mu, with no digest h_M. The print of a salt covers the link, and later steps test the part on the store alone, since the link lies in memory. One line shows what a test of the whole print stops.
resets_links_verdict.py plays the move on Verdict at the sizes of ML-DSA-65.
A play on the key counts only if the view fixes the key, at most f holders have fallen, and each name has a good guard that never falls, or that falls after a period with no copy, on a secret draw or on no link.
This test is wider than "safe" in section 8, since it does not read the memory at the fall and lets a draw serve twice. The last lines play the limits of links under all rules.
"""
from functools import partial as on

from _resets_links_plays import *


@play
def doubled(n, summed):
    """A batch lists the good guard twice. Copies of all others take a false reply in round 1, and a run then opens the response."""
    yield won(n)
    st, ps, kid = born(n, profile("runs", M=5, T=4, summed=summed), 5)
    n.late, five, guards = None, [0, 1, 2, 3, 4], [0, G, G, 2]
    lid = links(n, ps, (G,))["lid"]
    gate = batch(n, ps, kid, lid, five, guards, "gate")
    sent = joined(n, ps, join(n, ps, request(n, ps, kid, lid, five, guards, "attempt")))
    again = copies(n, ps, [0, 2, 3, 4])
    g = finish(n, ps, answer(n, ps, answer(n, ps, sent)))[0]
    answer(n, again, sent, Lin(5))
    run(n, only(ps, ALL), kid, guards, S, [(g, "attempt"), (gate, "gate")])


def never_signed(n): return lambda: any(not n.signed(*x) for x in n.unsigned)      # Top went out on a message that is still not signed at the end


def stock(n, count, **more):
    st, ps, kid = born(n, profile("runs", approval=True, **more))
    n.late, lid = None, links(n, ps, (G,))["lid"]
    return ps, kid, [[(batch(n, ps, kid, lid, ALL, ALL, x), x) for x in ("attempt", "gate")] for _ in range(count)]


@play
def unsigned(n, how, panel=False):
    """Holder 2 is to send or tag Top on a message that signer 0 has not approved. Nobody falls."""
    yield never_signed(n)
    ps, kid, items = stock(n, 2, panel=panel)
    one, S2 = {2: ps[2]}, [0, 2]
    old = begin(n, ps, kid, ALL, S, items[0], "m")
    if how == "none":
        one = copies(n, ps, [2])                                 # a copy from before the test
    votes(n, ps, old)
    if how in ("mu", "none"):
        begin(n, one, kid, ALL, S, items[1], "other", again=True, approve=False)
    elif how == "sets":
        begin(n, one, kid, ALL, S2, items[1], "m", again=True)
    elif how == "mirror":
        sent = begin(n, one, kid, ALL, S2, items[1], "other")
        ask(n, ps[2], "approvals", total=sent[2]["macs"][0])
    else:
        begin(n, one, kid, ALL, S, items[1], "other", approve=False)
        if how != "early":
            ask(n, ps[2], "approvals", total=sum32(old[l]["macs"][2] for l in S) if how == "replay" else n.draw()[:32])


@play
def other_key(n):
    """All hold two keys. Holder 2 passes the test under the first. A run under the second names the kept approval and the mu of the first key, which no approval under the second gives."""
    yield never_signed(n)
    ps = start(n, n.setup(3, 1), profile("runs", approval=True))
    lid = links(n, ps, (G,))["lid"]
    kids = [keygen(n, ps, lid) for _ in range(2)]
    make = lambda k: [(batch(n, ps, k, lid, ALL, ALL, x), x) for x in ("attempt", "gate")]
    votes(n, ps, begin(n, ps, kids[0], ALL, S, make(kids[0]), "m"))
    begin(n, {2: ps[2]}, kids[1], ALL, S, make(kids[1]), "m", again=True, approve=False)


@play
def picked(n):
    """Copies of the approvers 0 and 2 start a run with no good party. The coordinator then picks the message on what it has seen of Top."""
    out = []
    yield lambda: len(out) == 2 and number("c", *out) % 256 == 0
    ps, kid, (items,) = stock(n, 1, panel=True)
    again = copies(n, ps, [0, 2])
    votes(n, again, begin(n, again, kid, ALL, [0, 2], items, "first"))
    top = n.guard(n.value(ps[0].store["name"], "top", ps[0].mem["items"][items[0]]["rid"]))
    mu = next(m for m in map(str, range(9999)) if number("c", m, top) % 256 == 0)
    out += [mu, run(n, ps, kid, ALL, [0, 2], items, mu)[0]]


def honest(n, f=1, size=3, spare=0, **more):
    """A key, two periods and a restart. Sums open to their values, a nonce is carried, and the key does not show. A run may name spare attempts."""
    cores = more.get("kind", "cores") == "cores"
    pro = profile(f=f, **more)
    st, ps, kid = born(n, pro, size)
    name, prep, ok = st[0]["name"], list(range(pro["M"])), True
    for turn in range(2):
        lid, who = links(n, ps, list(ps))["lid"], prep[:pro["T"]]
        make = lambda prog, carried=None: batch(n, only(ps, prep), kid, lid, prep, who, prog, carried)
        g = make("attempt")
        of = lambda what, item: n.value(name, what, ps[0].mem["items"][item]["rid"])
        xi = of("xi", (g, "attempt"))
        if cores:
            g = make("attempt", (g, "nonce"))
            true = of("top", (g, "attempt"))
            top, got = sign(n, only(ps, who), kid, g)
            ok &= top == true and got == xi + number("c", "m", top) * n.key
        else:
            first = [(make("attempt"), "attempt"), (make("gate"), "gate")]
            if pro["approval"]:
                votes(n, only(ps, who), begin(n, only(ps, who), kid, who, who[:f + 1], first))
            true, gate = of("top", (g, "attempt")), of("gate", first[1])
            top, (low, z) = run(n, only(ps, who), kid, who, who[:f + 1], [(g, "attempt"), first[1]] + [(make("attempt"), "attempt") for _ in range(spare)], again=pro["approval"])
            ok &= top == true and z == xi + number("c", "m", top) * n.key and low == gate + z
        period(*ps.values())
        ok &= not any(p.mem["links"] or p.mem["items"] for p in ps.values())
    return ok and not (pro["approval"] and n.unsigned) and n.covered(f) and not n.can(n.key)


def lost(n):
    """No cheater. All periods run out."""
    st, ps, kid = born(n, profile())
    links(n, ps, ALL)
    period(*ps.values())
    return not any(kid in x["shares"] for x in st.values())


noted = on(false_rho, noted=True, panel=True, verdicts=True)
late = [story, shifts, false_rho]
table = [
    ("guards once", "A: each guard once, seals on the sum: the key", [on(doubled, summed=True)]),
    ("top after test", "B: no term or tag of Top before the test: Top on a message that is not signed", [on(unsigned, how="early"), on(unsigned, how="early", panel=True)]),
    ("approvals test", "B: the test of approvals: the same", [on(unsigned, how="junk")]),
    ("vote on name", "B: the name of the run in the MAC: the same", [on(unsigned, how="replay")]),
    ("vote ends", "B: both ends in order in the MAC: the same", [on(unsigned, how="mirror")]),
    ("kept approval", "B: a = 1 needs a kept approval: the same", [on(unsigned, how="none")]),
    ("kept kid", "B: the kept approval is for this key: the same, on the mu of another key", [other_key]),
    ("kept mu", "B: the kept approval is for this message: the same", [on(unsigned, how="mu")]),
    ("top gated", "B: Top stays whole or sealed: a picked challenge", [picked]),
    ("form from profile", "C: the profile names links: the key", [on(p, bare=True) for p in late]),
    ("keys off the disk", "C: links in memory only: the key", late),
    ("load starts", "C: a load that counts anew is a start: the key", [on(reloaded, how="spare"), on(reloaded, how="relink")]),
    ("load starts, once", "C: the same, with keys once for a name: the key", [loaded]),
    ("ek digest", "C: ML-KEM keys from the record: the key", [on(foreign, how="message")]),
    ("own link salt", "C: the own salt in the list: the key", [on(stale, how="resalt")]),
    ("print at send", "C: the print at the send, beside a set-up with strangers: the key", [on(foreign, how="swap")]),
    ("z in link salt", "C: the count in the salt, with a fall after step 2: the key", [on(story, mid=served(2))]),
    ("z in link salt, once", "C: the same, with keys once for a name and a fall after step 3: the key", [on(story, mid=served(3))]),
    ("coins bytes", "C: coins read the bytes: the key", late),
    ("coins lid", "C: coins read the name, with new salts and a fall after step 2: the key", [on(story, mid=served(2, old=False))]),
    ("coins peer", "C: coins read the receiver: the key", [on(story, f=2, corrupt=[4])]),
    ("coins kappa, key pair key", "C: the lasting key in the coins, with the pair key in the link key: the key", [on(story, corrupt=[2], falls=False, secret=())]),
    ("erase bytes", "C: bytes erased: the key", late),
    ("erase coins", "C: coins erased: the key", late),
    ("erase inner", "C: values from the coins erased: the key", late),
    ("erase secrets", "C: secrets erased: the key", late),
    ("mac", "C: the MAC: the key", [on(stale, how="own")]),
    ("mac lid", "C: the name in the MAC: the key", [on(stale, how="old")]),
    ("mac ct", "C: the ciphertext in the MAC: the key", [on(stale, how="ct")]),
    ("print at form", "C: the print when keys are formed, beside a dealt set-up: the key", [on(stale, how="swap")]),
    ("whole reply, no lasting", "C, D: a whole reply, with no lasting key in place of a link key: the key", [on(story, cut=True)]),
    ("whole reply, no fixed", "C, D: a whole reply, with no fixed value in place of a link key: the key", [on(story, cut=True, corrupt=[2], falls=False)]),
    ("key both secrets", "C: both secrets in the key: the key", late),
    ("timer own", "C: the own clock ends the period: the key", late),
    ("timer fixed", "C: no run sets the clock back: the key", [on(story, mid=reset)]),
    ("erase keys", "C: link keys erased: the key", late),
    ("erase layer", "C: layer keys erased: the key", [story]),
    ("erase run", "C: a run in work erased, with a fall after the period: the key", [on(story, mid=pending)]),
    ("shares last", "C: shares outlast the period: the key is lost", [lost]),
    ("held at salt", "D: keys held at the salt: the key", [early_salt]),
    ("setup of link", "D: the set-up of the link, beside a dealt set-up: the key", [on(stale, how="setup")]),
    ("print received", "D: received ciphertexts in the print: the key", [on(restart, how="new")]),
    ("print ends", "D: sender and receiver in the print: the key", [on(restart, how="ends", f=2)]),
    ("lid of request", "D: the request names the link of the salt: the key", [on(restart, how="cross")]),
    ("lid in name", "D: the link in the name of a batch: the key", [two_links]),
    ("carried lid", "D: a carried item keeps its link: the key", [carried]),
    ("pad link", "D: pads under link keys: the key", [shifts, false_rho]),
    ("tag link", "D: tags under link keys: the key", [on(false_rho, panel=True)]),
    ("verdict link", "D: Verdict under link keys, after two more resumptions: the key", [on(false_rho, verdicts=True)]),
    ("layer link", "D: layer keys from link keys: the key", [story]),
    ("step lid", "D: a step or run reads the link of its attempt: the key", [moved, renamed]),
    ("run one lid", "D: a run takes attempts of one link: the key", [old_attempt]),
    ("run one lid", "D: a run takes a gate of this link: a response that nobody released", [old_gate]),
]
again = [story, on(restart, how="new"), on(restart, how="same"), on(stale, how="own")]
idle = [
    ("guards once", "A: each guard once, seals on the list", [on(doubled, summed=False)]),
    ("note after join", "A: the note after Join", [noted]), ("own note", "A: the own note", [noted]), ("notes in chain", "A: notes in the chain", [noted]),
    ("kept sets", "B: the sets of a kept approval", [on(unsigned, how="sets")]),
    ("list once", "C: each member once", [on(odd_list, members=[0, 1, 1, 2])]), ("list holders", "C: holders only", [on(odd_list, members=[0, 1, 2, 7])]),
    ("list self", "C: the own place", [on(odd_list, members=[0, 2, 3])]), ("list size, on list, no lasting", "C, D: the size of the list, targets on it, and no lasting key", [on(odd_list, members=[0, 1])]),
    ("once", "C: once alone", [on(story, mid=served(3)), loaded]),
    ("coins kappa", "C: the lasting key in the coins alone", [on(story, corrupt=[2], falls=False, secret=())]),
    ("key pair key", "C: the pair key in the link key alone", [on(story, corrupt=[2], falls=False, secret=())] + again),
    ("mac ends", "C: the ends in the MAC", [on(stale, how="reflect")]), ("key lid", "C: the name in the key", again), ("key cts", "C: the ciphertexts in the key", again),
    ("whole reply", "C: a whole reply alone", [on(story, cut=True)]), ("erase items", "C: items at the end", late),
    ("print lid", "D: the name in the print", again), ("print sent", "D: sent ciphertexts in the print", again),
    ("labels lid", "D: the link in labels", again), ("join link", "D: Join under link keys", [on(carried, new=False), on(restart, how="same")]),
]
runs = [honest, on(honest, panel=True, summed=True, noted=True), on(honest, f=2, size=6), on(honest, kind="runs"), on(honest, kind="runs", approval=True),
        on(honest, kind="runs", approval=True, panel=True, summed=True, M=4, size=4), on(honest, kind="runs", f=2, size=5, noted=True), on(honest, kind="runs", panel=True, spare=1)]

bad = []
def check(text, ok):
    print("pass" if ok else "FAIL", "|", text)
    if not ok:
        bad.append(text)

controls(check, table, idle, runs, World)
shown = [(rules, n.refused) for rules, _, plays in table for i, p in enumerate(plays) for n in [World(i)] if not p(n) and n.key is not None and n.can(n.key)]
check("under all rules the key shows with no refusal, on a name with no guard that passes the test, in a play on: %s" % "; ".join(r for r, _ in shown), shown == [("load starts", []), ("lid in name", [])])
strict = on(World, strict=True)
left = [rules for rules, _, plays in table if not any(p(strict(i, rules.split(", "))) for i, p in enumerate(plays))]
check("if later steps also test the part of the print on the link, honest runs end well, and no play works on: %s" % "; ".join(left), all(p(strict(i)) for i, p in enumerate(runs)) and len(left) == 7)
check("control: Low beside a new gate shows the response in %d of 3" % (got := sum(old_gate(World(i), new=True) for i in range(3))), got == 0)
def shows(p, **more):
    """In how many of three plays under all rules the view fixes the key, whether or not the play counts."""
    return sum(n.can(n.key) for i in range(3) for n in [World(i)] if p(n, **more) in (True, False))

got = shows(story, secret=()), shows(story)
check("limit: the draw of the guard is known: the key in %d of 3, and in %d of 3 if it is secret" % got, got == (3, 0))
got = shows(restart, how="same", secret=(), later=True), shows(restart, how="same", later=True)
check("limit: after a later run on a secret draw, the others restart on old bytes and meet a run in which this draw was known: the key in %d of 3, and in %d of 3 if it was secret" % got, got == (3, 0))
got = shows(story, mid=at_once), shows(story)
check("limit: the guard falls within its period: the key in %d of 3, and in %d of 3 after it" % got, got == (3, 0))
got = tuple(sum(story(World(i), mid=served(steps)) for i in range(3)) for steps in (1, 2))
check("limit: the draw of the guard returns to the same process: the key in %d of 3 if it falls after step 1, and in %d of 3 after step 2, which refuses the old salts" % got, got == (3, 0))
for steps in (1, 2, 3):
    got = [sum(story(World(i), mid=returns(steps), clocked=c) for i in range(3)) for c in (False, True)]
    check("limit: the draw of the guard returns after a restart, and it falls after step %d: the key in %d of 3, and in %d of 3 with the period in the salt" % (steps, *got), got == [3, 3 * (steps == 1)])
def image(n, kept):
    """An image of the guard from after its keys were formed is stored and never run."""
    st, ps, kid = born(n, profile())
    lid = links(n, ps, (G,))["lid"]
    q = n.copy(ps[G])
    if not kept:
        n.procs[G].remove(q)
    twice(n, ps, kid, batch(n, ps, kid, lid, ALL, S, "attempt"), S, [0])
    leave(n)
    return n.can(n.key)

got = [sum(image(World(i), kept) for i in range(3)) for kept in (True, False)]
check("limit: a stored image of the guard holds its link keys at the fall: the key in %d of 3, and in %d of 3 if it was destroyed" % (*got,), got == [3, 0])
print("rows with a play: %d; plays: %d; rows with no play found: %d" % (len(table), sum(len(p) for _, _, p in table), len(idle)))
raise SystemExit(bool(bad))
