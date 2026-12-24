"""Plays Table 5 of proofs/gyre-helped-quantum.md: helped Gyre, whose parties take messages and keep the rows of Tables A and B, against a lying coordinator.

Run: python3 helped_quantum_inputs.py   (about two minutes)
Real, on one slot: lasting keys, both passes of links, dealings of K in one form, both batches of key generation, stores, restarts, nonces, hand-offs, three rounds and locks.
Ideal: hashes and KEM; the circuits give random sharings. Left out: the check, the test of form, levels and Test. Queries are classical. A fall shows the whole history.
Small: a field of 32,003 elements, two coefficients of s1, a count of nonces that wraps at 16, and private seeds of 16 bits in the searches.
The rank of the view decides what shows. All rows run twice: on the view that leaves out values with a whole party's K among their coefficients, and on the wide view that keeps them.
Four rows drop a rule of counting (which keys count in N_p, and which listed keys have fallen). There the move is the same under the rule, and the count or the bound changes.
"""
import sys
from functools import partial as P

import _helped_quantum_lead as lead
from _helped_quantum_lead import *

bad, seen = [], {}
SECRETS, RUNS, BOTH = dict(links="named", runs="plain"), dict(links="plain", runs="named"), dict(links="named", runs="named")
LASTING = ("deal", "echo", "hand-off", "mac", "pad", "nonce", "signer-nonce", "draw")


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(net, form=BASE, count="kept"):
    """2 of 3, and party 2 falls."""
    k = Key(net, hosts(net, 3, count=count), form=form)
    k.helpers[2].fall()
    return k


def shown(k, task, msg=b"first", S=(0, 2), shift=0, senders=None):
    hand = k.hand(task, S, senders=senders)
    if not k.take(hand):
        return None
    a = Attempt(k, hand)
    return a if a.two(msg, shift) is not None else None


def honest(net, M, h, N, T, form, count):
    """Two batches with a restart between them. Then h helpers and T - 1 holders fall, and the key must stay hidden."""
    k = Key(net, hosts(net, M, count=count), N and hosts(net, N, 10, count=count), T, h, form)
    old, ok = [x.snapshot() for x in k.holders], k.ok
    for x in k.holders:
        x.bad["nonce"] = "stuck" if count == "kept" else None
    for i in range(2):
        task = k.batch(3)
        for S, groups in ((range(T), (0, 2)), (range(len(k.holders) - T, len(k.holders)), (1,))):
            hand = k.hand(task, S, groups)
            ok = ok and k.take(hand) and all(Attempt(k, hand, g).signs(b"message %d %d" % (i, g)) for g in groups)
            seen["signed"] = seen.get("signed", 0) + len(groups) * bool(ok)
        [x.restart(y) for x, y in zip(k.holders, old)]
    [x.fall() for x in k.helpers[:h] + k.holders[:T - 1]]
    return ok and not net.refused and k.counts() and net.sums(k.s1) == 0


def played(net, victim, whole, third):
    """The adversary acts as the victim, which takes no part and never falls."""
    own = victim.own if victim.own in net.close() else None
    return Key(net, [Host(net, "mask", "played", own, victim.ek), whole, third]).found()


def own_known(net):
    a, b, c = hosts(net, 3)
    c.fall()
    return played(net, a, b, c)


def other_design(net):
    """Recorded ciphertexts go to another design on machines 0 and 1, and the adversary reads what it files there."""
    k = world(net)
    for a, b in ((0, 1), (1, 0)):
        k.helpers[b].other_design(ct=k.first[a]["cts"][b])
        net.tell(*k.helpers[b].filed)
    return bool(shown(k, k.batch())) and k.found()


def weak_key(net, games=8, parties=256, a=1 / 128):
    """One key in 128 is weak and shows the secret of each ciphertext to it. The adversary looks at all keys that were shown and lists a weak one."""
    wins = 0
    for g in range(games):
        n = World(int(net.rng.integers(1 << 30)), net.drop, net.wide)
        n.weak, all_ = a, hosts(n, parties, 1)
        weak = [x for x in all_ if n.is_weak(x.ek)]
        wins += bool(weak) and played(n, weak[0], next(x for x in all_ if x not in weak), Host(n, "stranger", "made"))
    term = lambda counted: min(1, 2 * counted * (counted - 1) * a)      # n_ct times the advantage, for one key generation
    seen["weak"] = (wins, games, 1 - (1 - a) ** parties, term(3), term(parties + 1))
    return wins >= games / 2 > games * term(parties + 1 if net.keeps("shown keys count") else 3) * 4


def strangers(net, judge=Key.found): return judge(Key(net, [Host(net, 1), Host(net, "a", "made"), Host(net, "b", "made")]))


def old_fresh_key(net, judge=Key.found):
    """A party falls in its own committee, and the fresh key of its earlier process then stands on another list."""
    a, b, c, d = hosts(net, 4, 1)
    old = Key(net, [a, b, d])
    c.fall(), d.fall()
    return old.p[2].fresh_sk in net.close() and judge(Key(net, [a, Host(net, "old", "other", old.p[2].fresh_sk), c]))


def one_place(net):
    """Six whole hosts are started at place 0 of one list, beside two made keys. One name allows two strings under an address."""
    xs, a, b, ks = hosts(net, 6, 1), Host(net, "a", "made"), Host(net, "b", "made"), []
    for x in xs:
        a.lie[0] = b.lie[0] = x.ek
        ks.append(Key(net, [x, a, b], task=b"one", listed=[xs[0].ek, a.ek, b.ek]))
        ks[-1].ok and ks[-1].signer(0).nonce()
    return len({k.p[0].name for k in ks if k.ok}) == 1 and load(net, LASTING, [k for k in ks if k.ok]) > 2


def helper_copy(net, count):
    """2 of 4. Two sets of three senders share a fallen helper and one whole helper, which runs twice."""
    k = Key(net, hosts(net, 4, count=count))
    k.helpers[3].fall()
    task = k.batch()
    twin = k.helpers[0].clone_helper(task)
    shown(k, task, S=(1, 3), senders=(0, 1, 3))
    k.helpers[0].runs[task] = twin or k.helpers[0].runs[task]
    k.helpers[3].runs[task].spent.clear()
    shown(k, task, b"second", S=(1, 3), senders=(0, 2, 3))
    return k.found()


def run_again(net, how):
    xs = hosts(net, 3)
    xs[2].fall()
    for x in xs:
        x.bad["run"] = "stuck"
    old = [x.snapshot() for x in xs]
    k = Key(net, xs)
    [x.restart(y) for x, y in zip(xs, old)]
    xs[2].lie["K"] = 1
    again = Key(net, xs, task=None if how == "new task" else k.task)
    if how == "names":
        return again.ok and again.p[0].name == k.p[0].name and again.kid != k.kid and k.counts() and again.counts()
    return k.found() or again.found()


def batch_again(net, how="same task"):
    k = world(net)
    for x in k.helpers:
        x.bad["batch"] = "stuck"
    old, task = [x.snapshot() for x in k.helpers], k.batch()
    shown(k, task)
    [x.restart(y) for x, y in zip(k.helpers[:2], old)]
    shown(k, k.batch(task=task if how == "same task" else None), b"second")
    return k.found()


def twice(net, how, count="kept", source="stuck"):
    """Signer 0 is led to answer two challenges on one attempt. Its caller approves one message. Round 3 ends the first pass, and the second claims another E."""
    k = world(net, count=count)
    x, task, who = k.holders[0], k.batch(), {}
    x.bad["nonce"], old, first = source, {"start": x.snapshot(), "helper": k.helpers[1].snapshot()}, k.signer(0)
    if how == "process":
        try:
            who = {0: Signer(x, k.kid)}
        except Refused as e:
            return net.refused.append((x.name, "open", e.args[0]))
    if how == "filed":      # one operator keeps the counts of parties 0 and 1 in one file
        k.holders[1].disk["counts"], other = x.disk["counts"], k.signer(1)
        net.show(first.nonce())
    nonces = net.show([first.nonce(), k.signer(2).nonce()])
    if how == "copy":
        who = {0: x.clone(k.kid)}
        if not who[0]:
            return False
    old["live"], hand = x.snapshot(), k.hand(task, (0, 2), nonces=nonces)
    k.take(hand, {0: first})
    old["attempt"] = x.snapshot()
    a = Attempt(k, hand, who={0: first})
    a.two(b"first"), a.three()
    if how == "last":      # the source was sound up to here, and now repeats its last seed
        x.bad["nonce"] = x.history[-1]
    if how == "filed":
        net.show(other.nonce())
    if how == "batch":
        x.restart(old["start"]), k.helpers[1].restart(old["helper"])
        k.helpers[2].runs[task].spent.clear()
        return bool(shown(k, task, b"second")) and k.found()
    if how not in ("raised", "cap", "process", "copy"):
        x.restart(None if how in ("first", "filed") else old.get(how, old["start"]))
    if how not in ("live", "attempt", "copy"):
        any((who.get(0) or k.signer(0)).nonce() == nonces[0] for _ in range(WIDTH if how == "cap" else 1))
    k.signer(2).live.add(nonces[1])
    k.signer(2).take(rid=hand["rid"], mac=functools.reduce(xor, (m["macs"][2] for m in hand["sent"])), **hand["req"])
    if how != "attempt":
        k.signer(2).live.add(nonces[1])
        k.take(hand, who)
    Attempt(k, hand, who=who).two(b"first", 1)
    return k.found()


def gap(net, judge=lambda k, again: k.found()):
    """The count is stored just after the nonce leaves, and the first process ends before that. The second one stores in time, and the hand-off is offered twice."""
    k = world(net)
    x = k.holders[0]
    x.bad["nonce"] = "stuck"
    lost = net.show(k.signer(0).nonce())
    x.restart()
    task, nonces = k.batch(), net.show([k.signer(0).nonce(), k.signer(2).nonce()])
    x.disk["counts"][k.signer(0).filed()] = k.signer(0).issued
    hand = k.hand(task, (0, 2), nonces=nonces)
    for shift in (0, 1):
        k.take(hand)
        a = Attempt(k, hand)
        a.two(b"first", shift) is None or a.three()
        x.restart()
        net.show(k.signer(0).nonce()), k.signer(2).live.add(nonces[1])
    return judge(k, lost == nonces[0])


def batch_back(net, count):
    """Batches that were saved before the last echo pass again on the recorded MACs."""
    k, kept = world(net, count=count), {}
    task = k.batch(pause=lambda macs: kept.update(macs=macs, old=[x.snapshot() for x in k.helpers]))
    shown(k, task)
    [x.restart(y) for x, y in zip(k.helpers, kept["old"])]
    if all(x.work for x in k.helpers):
        last_echo(net, [x.work[-1] for x in k.helpers], kept["macs"])
        for x in k.helpers:
            x.runs[task] = x.work[-1]
        shown(k, task, b"second")
    return k.found()


def run_back(net, count):
    """Processes that were saved after their first message run again, beside a fallen holder with another K."""
    xs, old = hosts(net, 3, count=count), []
    xs[2].fall()
    k = Key(net, xs, swap=lambda first: old.extend(x.snapshot() for x in xs) or first)
    [x.restart(y) for x, y in zip(xs, old)]
    if all(x.work for x in xs):
        again = copy.copy(k)
        again.p = [x.work[0] for x in xs]
        again.p[2].K = nums(NS + 1, "another K")
        again.run()
    return k.found()


def store(net):
    k, got = world(net), b""
    for at in range(32):
        byte = next((b for b in range(256) if k.helpers[0].overwrite(kid=k.kid, peer=1, at=at, byte=b)), None)
        if byte is None:
            break
        got += bytes([byte])
    net.tell(got)
    return bool(shown(k, k.batch())) and k.found()


def other_form(net):
    """A ciphertext between whole parties is copied into a run of the built form under the same lasting key."""
    k = world(net, SECRETS)
    copy_ = lambda first: [first[0], dict(first[1], cts=first[1]["cts"] | {0: k.first[0]["cts"][1]}), first[2]]
    Key(net, [k.helpers[1], Host(net, "a", "made"), Host(net, "b", "made")], swap=copy_)
    return unnamed(net)


def mixed_list(net, copied):
    """Party 1 serves the built form alone and stands on a list of named secrets. It takes part there, or takes the ciphertext in a run of its own."""
    xs = hosts(net, 3)
    xs[1].form = BASE
    if net.keeps("other forms fall"):
        xs[1].fall()
    if copied:
        ct = Process(xs[0], b"one", dict(helpers=[x.ek for x in xs], holders=[x.ek for x in xs], T=2, h=1, form=SECRETS)).start()["cts"][1]
        Key(net, [xs[1], Host(net, "a", "made"), Host(net, "b", "made")], swap=lambda f: [f[0], dict(f[1], cts=f[1]["cts"] | {0: net.show(ct)}), f[2]])
    else:
        Key(net, xs, form=SECRETS, forms={1: BASE})
    return unnamed(net)


def told(net, what, run):
    """False copies of ciphertexts come with the first pass, or with the second alone."""
    xs = hosts(net, 3)
    Key(net, xs, form=SECRETS, told=lambda kind, ct: H("other", ct) if kind == what and run != any((x.ek, ct) in net.kem for x in xs) else ct)
    return unnamed(net) and run == any(c[1] == "run" for c in net.calls)


def stalls(net): return not Key(net, hosts(net, 3), form=SECRETS).ok


def crossed(net):
    """Party 0 in one run and party 1 in another take each other's ciphertexts."""
    xs = hosts(net, 3)
    com = dict(helpers=[x.ek for x in xs], holders=[x.ek for x in xs], T=2, h=1, form=SECRETS)
    one, two = ([Process(x, task, com) for x in xs] for task in (b"one", b"two"))
    a, b = ([p.start() for p in ps] for ps in (one, two))
    one[0].links(cts={1: b[1]["cts"][0], 2: a[2]["cts"][0]}, fresh={q: a[q]["fresh"] for q in (1, 2)})
    two[1].links(cts={0: a[0]["cts"][1], 2: b[2]["cts"][1]}, fresh={q: b[q]["fresh"] for q in (0, 2)})
    return one[0].pair[1] == two[1].pair[0]


def mixed(net):
    """Setting B: holder 0 runs the built form beside parties with named runs, since the callers name unlike forms. The game counts this holder as fallen, so the outcome is one of progress."""
    k = Key(net, hosts(net, 3), hosts(net, 3, 10), form=RUNS, forms={3: BASE})
    return k.ok and not k.take(k.hand(k.batch(), (0, 1))) and net.refused[-1][2] == "mac"


def search(net, how, form=RUNS, keys=32, bits=16, calls=4096):
    """32 keys on three hosts, private seeds of 16 bits and 4,096 calls. A seed that is found must open the masks on a false view.
    The search reads a value that party 0 has sent and the public fields of the input that gave it. It shares its calls among the different inputs."""
    net.rng.bytes(8 * len(how))
    net.short, xs = bits, hosts(net, 3, count="loose" if how == "helper" else "kept")
    xs[0].bad["batch" if how == "helper" else "nonce"] = "stuck"
    ks, aim = [Key(net, xs, form=form) for _ in range(keys)], {}
    xs[2].fall()
    for k in ks:
        if how == "draw":
            a = shown(k, k.batch(1))
            a.three()
            out, test = a.seeds[0], lambda g, at: int.from_bytes(flow(32, "draw", (g,), at), "little") % PRIME
        elif how == "helper":      # one task serves all keys
            out, test = xs[0].runs[k.batch(1, b"one task")].mine, lambda g, at: flow(64, "nonce", (g, net.stuck), at)
        else:
            out, test = k.signer(0).nonce(**dict(name=bytes(32)) if how == "told" else {}), lambda g, at: flow(64, "signer-nonce", (g, net.stuck), at)
        at = next(c[3] for c in reversed(net.calls) if c[0] is xs[0] and c[1] == dict(draw="draw", helper="nonce").get(how, "signer-nonce"))
        aim.setdefault(at, {})[out] = k
    tries = ((g.to_bytes(32, "little"), at) for g in range(calls // len(aim)) for at in aim)
    hits = [(g, aim[at][y]) for g, at in tries for y in [test(g, at)] if y in aim[at]]
    for g, k in hits[:4] or [(b"", ks[0])]:
        net.tell(g)
        a = shown(k, k.batch(1), b"second")
        if a and a.three(1) and k.counts():
            return True
    return False


def loaded(net, labels, most, runs=4):
    """Honest named runs. most is the count of section 10: R_k under nonce-seed, and 2 under the other labels."""
    xs = hosts(net, 3)
    ks = [Key(net, xs, form=RUNS) for _ in range(runs)]
    [shown(k, k.batch(), S=(0, 1)).three() for k in ks]
    return load(net, labels, ks) > most


def two_batches(net):
    """Key generation keeps all rules, so that the outcome rests on the two signing batches."""
    drop, net.drop = net.drop, set()
    k = world(net, RUNS)
    net.drop = drop
    return bool(shown(k, k.batch()) and shown(k, k.batch(), b"second")) and k.found()


def split(net):
    """Two whole signers get unlike claims, and the sum of their bare answers opens."""
    k = world(net, RUNS)
    a = shown(k, k.batch(), S=(0, 1), shift=lambda j: j)
    at = [x.held(a.at["lab"], 0) for x in a.who.values()]
    return net.sums(a.true[1:NS + 1] + sum(x.rec["share"][:NS] * y["c"] * y["w"] for x, y in zip(a.who.values(), at))) == NS


def old_seed(net):
    k = world(net, RUNS)
    task = k.batch()
    a = shown(k, task)
    a.three()
    b = shown(k, k.batch(), b"second")
    b.guess = a.seeds
    return b.three(1)


def last_echoes(net, empty):
    """The whole helpers get no MAC in the last echo (empty) or the true ones, in a batch and then in the first batch of a key generation. Gives whether the batch handed off and whether a key was stored."""
    def give(bs, macs):
        [b.passes(macs={} if empty and not b.corrupt else {i: m[b.me] for i, m in enumerate(macs) if i != b.me}) for b in bs]
    k, task = world(net), net.rng.bytes(16)
    old, lead.last_echo = lead.last_echo, lambda net, bs, macs: give(bs, macs)      # the coordinator goes on after the refusals
    try:
        return bool(k.hand(k.batch(task=task), (0, 1))), Key(net, hosts(net, 3, 20)).ok
    finally:
        lead.last_echo = old


KEY, OPEN = "the key", "the masks open on a false view"
TABLE = [(r, r + ": " + t, p) for r, t, *p in (
    ("own drawn", KEY, own_known), ("own here only", KEY, other_design), ("shown keys count", "wins pass the term for ML-KEM", weak_key),
    ("made keys fall", KEY, strangers), ("other keys fall", KEY, old_fresh_key), ("own place", "more than two keys under one address of one name", one_place),
    ("run seed fresh, run tasks stay", KEY, P(run_again, how="key")), ("run tasks stay", "two keys count under one name", P(run_again, how="names")), ("batch seed fresh, batch tasks stay", KEY, batch_again),
    *[(r, KEY, P(twice, how=x)) for r, x in (("count filed", "filed"), ("count raised", "raised"), ("count stays", "start"), ("count cap", "cap"), ("one process", "process"))],
    ("count first", KEY + ", if the store waits for the next nonce", P(twice, how="first")),
    ("batch seed fresh", "a search over keys under nonce, and " + OPEN, *[P(search, how="helper", form=BASE)] * 3), ("store shut", KEY, store),
    *[(r, KEY, P(twice, how=x, source=None), P(twice, how=x, count="loose", source=None)) for r, x in (("no live nonce", "live"), ("no attempt", "attempt"), ("no batch", "batch"), ("one copy", "copy"))],
    *[(r, KEY, P(p, count="kept"), P(p, count="loose")) for r, p in (("no batch under way", batch_back), ("no run under way", run_back), ("one helper", helper_copy))],
    *[("nonce seed fresh", KEY + ", " + t, P(twice, how=x, count="loose", source=y)) for t, x, y in (("on a stuck source", "start", "stuck"), ("on a source on the disk", "start", "pool"), ("on a source that sticks late", "last", None))],
    ("one form", "a hidden secret is hashed with no ciphertext", other_form), ("other forms fall", "the same", P(mixed_list, copied=False), P(mixed_list, copied=True)),
    *[(x + " ciphertext", "a hidden secret is hashed beside another ciphertext", P(told, what=x, run=False), P(told, what=x, run=True)) for x in ("own", "peer")],
    ("order", "honest runs stall", stalls), ("name in links", "one pair key under two names", crossed),
    ("form in shape", "a holder of another form stores a key and takes no hand-off", mixed), ("number in seed", "more seeds under one address than there are runs", P(loaded, labels=("nonce-seed",), most=2, runs=2)),
    *[("name in " + x, "more than two keys under one address", P(loaded, labels=(x,), most=2)) for x in LASTING],
    *[(r, "a search over keys, and " + OPEN, *[P(search, how=x)] * 3) for r, x in (("name in string, records by kid", "slot"), ("name formed", "told"), ("name in signer-nonce", "nonce"))],
    ("batch seed fresh, name in nonce", "a search over keys under nonce, and " + OPEN, *[P(search, how="helper")] * 3),
    ("rid kept", KEY, two_batches), ("label kept", KEY, two_batches), ("chain kept", "a round opens on unlike views", split), ("digest kept", OPEN, old_seed))]
IDLE = [(r, t, p) for r, t, *p in (
    ("run seed fresh", "fresh seeds for runs alone", P(run_again, how="key"), P(run_again, how="new task")), ("run tasks stay", "noted tasks of runs alone, as to the key", P(run_again, how="key")),
    ("batch seed fresh", "fresh seeds for batches alone, for a replay", batch_again, P(batch_again, how="new task")), ("batch tasks stay", "noted tasks of batches alone", batch_again),
    ("batch seed fresh", "fresh seeds for batches, for a search with named runs", P(search, how="helper")), ("name in nonce", "the name under nonce alone, for a search", P(search, how="helper")),
    ("name in draw", "the name under draw, for a search", P(search, how="draw")), ("name in string", "the name in the string alone, for a search", *[P(search, how="slot")] * 3),
    ("count first", "the count stored first, if the store comes just after the nonce has left", gap),
    *[(r, r + ", under the loose count", P(twice, how=x, count="loose", source=None)) for r, x in (("count filed", "filed"), ("count raised", "raised"), ("count first", "first"), ("count cap", "cap"), ("one process", "process"))])]
HONEST = [P(honest, M=M, h=h, N=N, T=T, form=f, count=c) for M, h, N, T in ((3, 1, 0, 2), (5, 2, 0, 3), (3, 1, 3, 2), (5, 1, 4, 3)) for f in (BASE, SECRETS, RUNS, BOTH) for c in ("kept", "loose")]

if __name__ == "__main__":
    lines, wide = [], []
    controls(lambda *x: lines.append(x) or check(*x), TABLE, IDLE, HONEST, World)
    print("rows %d with %d plays, idle rows %d, attempts signed %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), seen["signed"]))
    controls(lambda *x: wide.append(x), TABLE, IDLE, HONEST, P(World, wide=True))
    check("the wide view gives the same %d lines" % len(lines), wide == lines)
    print("weak keys: %d of %d games won, at a chance of %.2f for a weak key among 256; the term is %.2f for three listed keys and %.2f for all 257" % seen["weak"])
    out = lambda k: k.net.sums(k.s1) == NS and not k.counts()
    check("under all rules the key beside two made keys, and beside a fresh key and a fallen party, shows and does not count", strangers(World(0), out) and old_fresh_key(World(0), out))
    again = lambda k, x: x
    check("a count that is stored just after the nonce has left lets the nonce come again", gap(World(0, ["count first"]), again) and not gap(World(0), again))
    print("4,096 calls meet one of 32 seeds of 16 bits with chance %.2f at one input, and %.2f at 32 inputs" % tuple(1 - (1 - 4096 / n / 2 ** 16) ** 32 for n in (1, 32)))
    for form, text, tries in ((BASE, "in the built form", 20), (RUNS, "with named runs", 200)):
        got = sum(search(World(i), "nonce", form) for i in range(tries))
        check("%s the search under signer-nonce works under all rules: %d of %d" % (text, got, tries), (got > tries / 2) == (form == BASE) and got > 0)
    check("helpers that refuse the last echo hand nothing off and store no key, and do both on true echoes", last_echoes(World(0), True) == (False, False) and last_echoes(World(0), False) == (True, True))
    sys.exit(1 if bad else 0)
