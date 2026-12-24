"""Robust Graupel with no dealer: parties that take messages, and plays on their rules.

Run:  python3 robust_keygen_inputs.py   (numpy; about one minute)

Dealing, products, their check and the channel to the coordinator are ideal, and a signature stands for each tag. Uploads, projections, claims, stores and names are computed in the four fields of the design.
The table has three rows of degree 64 over two primes, a projection has 32 rows, each prime and field has two claims, and the bounds are the toy's own. The model is too small to hide anything, so only the named moves count.
A play reads messages and the state of corrupt parties. It reads the state of honest parties only to judge, and some plays add a failed write, a restart or a damaged record. Each play must fail under all rules and work with the rules of its row dropped.
"""
import sys

from _inputs_kit import controls
from _robust_keygen_plays import *

FIVE = dict(N=5, bad=(5,))


def tested(net, **k):
    c = Committee(net, **k)
    return c, Run(c).tests()


def lost(c, trusted): return trusted and len(c.holders(trusted["name"])) <= c.f      # too few honest holders are left to keep the key


# the list
def few_entries(net):
    c, r = tested(net)
    r.settle(who=[1, 2], to=[1, 2, 4])
    return c.trusted(r.reports(r.accepts(), [1, 2])) and all(x["entries"].count(ZERO) == 2 for x in c.held().values())


def left_out(net):
    c, r = tested(net)
    r.settle(who=[1, 2, 4], passing=[1, 3, 4])
    r.deads([2])
    return lost(c, c.trusted(r.lie(r.reports(r.accepts(), [1]))))


def planted(net, place, signed=False):
    """The coordinator lists an entry of its own making at the place of an honest party."""
    c, r = tested(net)
    entries, sigs = r.entries()
    entries[place - 1], sigs[place - 1] = net.rng.bytes(32), net.rng.bytes(32)
    r.settle(lists=(entries, sigs), to=[1, 2, 3, 4] if signed else [1, 2, 4])
    who = [i for i in (1, 2, 3) if i != place]
    return c.trusted(r.reports(r.accepts(), who)) and all(x["entries"][place - 1] not in c.hosts[place].signed + [ZERO] for x in c.held().values()) and (not signed or place in c.held())


def two_lists(net):
    c, r = tested(net)
    entries, sigs = r.entries()
    other = net.rng.bytes(32)
    r.settle(lists=(entries[:3] + [other], sigs[:3] + [net.sign(c.sk[4], "entry", base_of(r.p[4].x), other)]), to=[1])
    r.settle(lists=(entries, sigs), to=[2, 3, 4])
    c.ask("mark", [1, 2, 3], sigs=r.accepts())
    return len({x["name"] for x in c.held().values() if x["mark"]}) > 1


# stores
def replaced(net, ahead):
    """Two runs on one record. The second starts before or after the stores of the first."""
    c, r = tested(net)
    second = Run(c).tests() if ahead else None
    trusted = r.finish()
    (second or Run(c).tests()).settle()
    return lost(c, trusted)


def no_seed(net):
    c, r = tested(net)
    r.settle(passing=[1, 4])
    c.ask("give_up", [2, 3])
    r.passing([2, 3])
    return lost(c, c.trusted(r.lie(r.reports(r.accepts(), [1]))))


def timer(net):
    c = Committee(net)
    killed(c)
    trusted = Run(c).tests().finish()
    c.ask("timer", [1, 2, 3])
    return lost(c, trusted)


def given_up(net):
    c, r = tested(net)
    trusted = c.trusted(r.lie(r.settle().reports(r.accepts(), [1])))
    c.ask("give_up", [2, 3])
    return lost(c, trusted)


def other_record(net):
    c, r = tested(net)
    second = Run(c).upload()
    sigs = second.deads(second.D)
    trusted = r.finish()
    second.opens([1, 2, 3], sigs)
    return lost(c, trusted)


# accept beside dead
def after_accept(net):
    c, r = tested(net)
    r.settle(passing=[1, 2, 4])
    return both(c, r, [1], r.accepts(), r.deads([2, 3]) + r.forge("dead", [4]), 3)


def after_dead(net):
    c, r = tested(net)
    r.settle(passing=[1, 4])
    sigs = r.deads([2, 3]) + r.forge("dead", [4])
    return both(c, r.passing([2]), [1], r.accepts(), sigs, 3)


def sibling(net):
    c, r = tested(net)
    must(c.hosts[2].hello(via="coordinator", task=c.task))
    sig = must(c.hosts[2].procs[-1].dead(via="coordinator", fields=r.fields()))["dead"]
    r.settle(passing=[1, 2, 4])
    return both(c, r, [1], r.accepts(), [(2, sig)] + r.deads([3]) + r.forge("dead", [4]), 3)


def failed_write(net):
    c, r = tested(net)
    c.hosts[2].bad_disk = True
    r.settle(passing=[1, 2, 4])
    sigs = r.deads([2, 3]) + r.forge("dead", [4])
    c.hosts[2].restart()
    return both(c, r, [1], r.accepts() + [(2, must(c.ask("stored", [2]))[2]["accept"])], sigs, 3)


def unsure(net, how):
    """The write at member 2 reports a failure. It is lost at the next start, or it is read from a cache and lost later, or it stands and is damaged before its signature has left."""
    c, r = tested(net)
    c.hosts[2].bad_disk = how
    r.settle(passing=[1, 2, 4])
    if how != "lost": c.hosts[2].restart()
    if how == "damaged": c.hosts[2].seeds[c.purpose]["rec"]["salt"] = ZERO
    trusted = c.trusted(r.lie(r.reports(r.accepts() + [(2, must(c.ask("stored", [2]))[2]["accept"])], [1])))
    c.hosts[2].restart()
    if how == "cached": c.hosts[2].seeds[c.purpose]["rec"] = None      # a power cut
    return lost(c, trusted)


def between(net):
    """A request for dead reaches member 2 while it writes the table."""
    c, r = tested(net)
    got = []
    c.hosts[2].slow = lambda: got.extend(r.deads([2]))
    r.settle(passing=[1, 4, 2])
    return both(c, r, [1], r.accepts(), got + r.deads([3]) + r.forge("dead", [4]), 3)


def one_word(net):
    c, r = tested(net)
    r.settle(passing=[1, 2, 4])
    return both(c, r, [1], r.accepts(), r.accepts(), 3)


def replay(net, U=None):
    """Signatures for dead of an earlier run open a later one at member 3, before a table is agreed. With U the later run has a second approved task."""
    c = Committee(net)
    old = Run(c).run()
    sigs = old.deads(old.D)
    if U:
        c.task = dict(c.task, U=U)
        for h in c.hosts.values(): h.tasks.append(c.task)
    r = Run(c).run()
    inputs = r.masks(r.opens([3], sigs))
    rest = [1, 2, 4]
    return r.upload(to=rest).project(to=rest).finish(rest) and r.shows(r.key(inputs)[AT["ok"]])


def zero_dead(net):
    """Member 3 never passes the table and signs dead on zero bytes, while 1, 2 and the cheater go on."""
    c = Committee(net)
    r = Run(c).upload(until="table")
    early, rest = r.deads([3]), [1, 2, 4]
    r.run(to=rest).project(to=rest).settle(rest, rest, passing=[1, 4])
    pts = r.opens([2], early + r.deads([2]) + r.forge("dead", [4]))
    trusted = c.trusted(r.lie(r.reports(r.accepts(), [1])))
    return trusted and r.shows(r.key(r.masks(pts))[AT["ok"]])


def outsider(net, accept):
    """All members are honest, and the cheater stands outside the list. The members of accept pass the name, and the others sign dead."""
    c = Committee(net, U=[1, 2], **FIVE)
    r = Run(c).tests().settle(passing=accept)
    sigs = r.deads([i for i in r.D if i not in accept]) + r.forge("dead", [5])
    trusted = c.trusted(r.reports(r.accepts() + r.forge("accept", [5]), accept[:2]))
    return trusted and r.shows(r.key(r.masks(r.opens(r.D, sigs)))[AT["ok"]])


def counts(net, word, repeat=False):
    c, r = tested(net)
    r.settle(passing=[1, 4] if word == "accept" else [1, 2, 4])
    a, d = r.accepts(), r.deads([2, 3] if word == "accept" else [3]) + r.forge("dead", [4])
    if repeat: a, d = (a + a[-1:], d) if word == "accept" else (a, d + d[-1:])
    return both(c, r, [1], a, d, 3, **({} if repeat else {word[0]: dict(count=2)}))


def unmarked(net):
    c, r = tested(net)
    r.settle(passing=[1, 4])
    return both(c, r, [1], r.accepts(), r.deads([2, 3]) + r.forge("dead", [4]), 3)


def lifted(net):
    """After a restart, pending records go on too few signatures for dead."""
    c, r = tested(net)
    trusted = c.trusted(r.lie(r.settle().reports(r.accepts(), [1])))
    for i in (2, 3): c.hosts[i].restart()
    c.ask("lift", [2, 3], sigs=r.forge("dead", [4]), count=1)
    return lost(c, trusted)


# the user
def own_key(net, how):
    c = Committee(net, **TWO)
    task = dict(c.task, record=dict(c.record, f=1, T=3)) if how == "purpose" else c.task
    body = dict(task=task, pk=b"a key of the cheaters", table=ZERO, name=ZERO)
    reports = {i: dict(body, i=i, sig=net.sign(c.sk[i], "report", body)) for i in c.bad}
    if how == "repeat": reports[8] = reports[7]
    if how == "mixed":
        r = Run(c).tests().settle()
        reports.update(r.reports(r.accepts(), [1]))
    got = c.trusted(reports, **(dict(count=2) if how == "count" else {}))
    return got and got["pk"] == body["pk"]


# an honest coordinator
def ending(net, c, lead, out):
    """How a run beside an honest coordinator ends, if it ends badly. A play works if this is the end that its row names."""
    if isinstance(out, dict):
        net.end = "few holders" if len(c.holders(out["name"])) < c.T else ""
    else:
        net.end = "neither count" if out is None else "honest named" if out - set(c.bad) else "" if out else "nobody named" if hasattr(lead, "r") else "no run"
    return net.end


def unnamed(net, shape={}, end="nobody named", **how):
    c, lead = Committee(net, **shape), Lead(net, "lead")
    return ending(net, c, lead, lead.drive(c, **how)) == end


def aside(net, word, shape={}):
    """Cheaters reach members past an honest coordinator, while the tags on the name are on their way."""
    c, lead = Committee(net, **shape), Lead(net, "lead")
    def act(r):
        if word == "dead": return r.deads(r.D[1:], via="a cheater")
        fast = r.D[:c.T - c.f]
        sigs = [(i, m["accept"]) for i, m in c.ask("stored", r.passing(fast) and fast).items()] + r.forge("accept", c.bad)
        for i in r.D[c.T - c.f:c.T]: r.p[i].yields(via="a cheater", sigs=sigs)
        r.quiet = ()
    return ending(net, c, lead, lead.drive(c, aside=dict(name=act))) == ("neither count" if word == "dead" else "few holders")


def stolen(net, what, victim, shape={}):
    """A cheater hands one process a sum of its own, or leads a second run in which one member stores."""
    def act(r):
        if what == "rows": r.p[victim].rows(via="a cheater", rows=net.rng.integers(0, 2**20, (3, 2, 64)))
        if what == "sums": r.p[victim].sums(via="a cheater", pr=np.zeros((3, KR), np.int64))
        if what == "list": play(lambda n: Run(r.c, via="a cheater").tests().settle(passing=[victim]))(net)
    return unnamed(net, shape, "neither count" if victim != 1 else "honest named", aside={what: act}, fuss="name" if victim != 1 else None)


def add(x): return lambda j, m: m + x


class Noisy(Proc):
    """A cheater that picks its errors."""
    def upload(s, via):
        s.err = s.host.pick
        s.sent = (table(s.Mx, s.mine) + s.err[:, None]) % np.array(PR)[:, None]
        return dict(rows=s.sent, sig=s.net.sign(s.seed["sk"], "rows", s.sid, s.V, s.sent))


def noisy(net, shape, length):
    """Each cheater uploads on the same errors, of these lengths over the mean, with true projections."""
    e = net.rng.normal(0, 1, (3, 64))
    e = np.rint(e / (e * e).sum(1, keepdims=True)**0.5 * np.array(length)[:, None] * 8 * SIG).astype(np.int64)
    def inputs(r, j, x):
        r.p[j].__class__, r.c.hosts[j].pick = Noisy, e
        return x
    return unnamed(net, shape, inputs=inputs)


def aligned(net):
    m = net.rng.normal(0, 1, (3, KR))
    m = np.rint(m / (m * m).sum(1, keepdims=True)**0.5 * 1.4 * KR**0.5 * W).astype(np.int64).ravel()
    return unnamed(net, THREE, inputs=lambda r, j, x: whole(x, M_, m - small(centred(x["m"], PM))[M_]))


def framed(net):
    spoil = lambda pts: {j: shift(x, "q", slice(0, 1), 1) if j == 2 else x for j, x in pts.items()}
    return unnamed(net, dict(bad=(1,)), "honest named", inputs=lambda r, j, x: shift(x, "b", slice(0, 1), 1), spoil=spoil)


def made(net, shape={}, restart=False, leave=()):
    c = Committee(net, **shape)
    r = Run(c).tests()
    who = [i for i in r.D if i not in leave]
    r.settle(who, who)
    for h in c.hosts.values() if restart else (): h.restart()
    sigs = [(i, m["accept"]) for i, m in c.ask("stored", who).items()]
    trusted = c.trusted(r.reports(sigs, who))
    gone = all(r.p[i].yields(via="coordinator", sigs=sigs) for i in leave if not restart)
    return trusted and gone and not r.false() and len(c.holders(trusted["name"])) == len([i for i in who if i not in c.bad])


def calm(net, fuss):
    lead = Lead(net, "lead")
    return isinstance(lead.drive(Committee(net), fuss=fuss), dict) and not lead.r.false()


def ended(net, bits=(1, 1), shape={}, **how):
    """A failed run names exactly the cheaters that lied or fell silent, and its seeds go."""
    net.bits, c = bits, Committee(net, **shape)
    return Lead(net, "lead").drive(c, **how) == (set(c.bad) if how else set()) and len(c.ask("timer", c.hosts)) == c.T + c.f


FIELD = dict(inputs=lambda r, j, x: shift(x, "a", slice(5, 6), 1))
HONEST = [play(made), play(made, FIVE), play(made, dict(T=4, N=5, bad=(5,))), play(made, TWO), play(made, THREE), play(made, restart=True), play(made, leave=(3,)), play(made, TWO, True, (6, 7)),
          play(ended, (0, 1)), play(ended, (1, 0)), play(ended, **FIELD), play(ended, shape=TWO, **FIELD), play(ended, fuss="table"), play(calm, "name")]
N0 = N_.start
TABLE = [
    ("task approved", "approval of the task: a key on a task that no caller approved", [play(unasked)]),
    ("purpose", "the purpose is key generation: seeds of a move hold a new key", [play(for_a_move)]),
    ("count of uploaders", "f + 1 uploaders: the key", [play(known_masks, U=[4]), play(known_masks, TWO, U=[6, 7])]),
    ("distinct uploaders", "distinct uploaders: the key", [play(known_masks, TWO, U=[6, 6, 7]), play(known_masks, U=[4, 4])]),
    ("uploaders in D", "all uploaders in D: the key", [play(known_masks, D=[2, 3, 4]), play(known_masks, TWO, D=[2, 3, 4, 5, 6, 7])]),
    ("long list", "at most T + f listed: the key", [play(long_list)]),
    ("inputs from sigma, inputs name the run", "inputs from the seed of the run, with sid and i in their labels: the key, after a dead run", [play(twice, "inputs")]),
    ("errors from sigma, errors name the run", "the key of the errors from the seed of the run, with sid and i in its label: the key, after a dead run", [play(twice, "errors")]),
    ("a stream for each claim", "a stream for each claim: the key", [play(one_stream)]),
    ("digit masks as drawn", "digit masks as drawn: six exact sums on the key", [play(lowered)]),
    ("a place for each coin", "a place for each coin: a false row", [play(one_coin)]),
    ("key bit", "the key bit: a key above the cap", [play(bad_bit, (0, 1))]),
    ("norm bit", "the norm bit: a key above the cap", [play(bad_bit, (1, 0))]),
    ("one upload", "the same bytes at a repeat: the key, from a mean over 2,500 uploads", [play(averaged)]),
    ("a stream for each row", "a stream for each row: the key", [play(one_error)]),
    ("agreement on the table", "agreement on the table: a false row", [play(early_table)]),
    ("matrix in the agreement", "the matrix in the agreement: s1, beside a second build", [play(other_matrix)]),
    ("t after the agreement", "t after the agreement: s1, beside a second build", [play(other_matrix)]),
    ("projections on the own coin, one projection, erases after the projection", "the own coin with one projection and the erasure after it: the key", [play(many_coins)]),
    ("all groups", "a vector for each group: a false row", [play(false_row, 2, (0,), cut=2)]),
    ("K1", "the bound on errors: an error above the bound", [play(long_error)]),
    ("agreement on the projections", "agreement on the projections: a false row", [play(early_sums)]),
    ("totals on rows", "totals on rows: a false row", [play(false_row, 1, (0,)), play(false_row, 0, (0, 1))]),
    ("claims at each prime", "claims at each prime: a false row", [play(false_row, 1, (1,))]),
    ("claims across fields", "claims across fields: false points", [play(false_input, "q", slice(0, 1)), play(false_input, "a", slice(9, 10), TWO)]),
    ("claims in each field", "claims in each field: false points", [play(false_input, "a", slice(0, 1)), play(false_input, "b", slice(0, 1))]),
    ("s in the claims", "s in the claims at q: false points; a false t", [play(false_input, "q", slice(64, 65)), play(false_input, "q", slice(79, 80))]),
    ("permutation", "the permutations: a dead run that names nobody", [play(aligned)]),
    ("uploader in the permutation", "the uploader in their stream: the same", [play(aligned)]),
    ("permuted masks in the claims", "the permuted masks in the claims: an honest run dies", [play(unnamed, dict(bad=(), U=[1, 2]))]),
    ("T entries", "T entries: a trusted key with fewer entries", [play(few_entries)]),
    ("own entry", "the own entry: a trusted key with f honest holders", [play(left_out)]),
    ("entries signed", "signed entries: an entry of the coordinator at an honest place", [play(planted, 3)]),
    ("own entry, entries signed", "both: a member stores under such an entry", [play(planted, 3, True)]),
    ("agreement on the name", "agreement on the name: marks under two names", [play(two_lists)]),
    ("no name at the write, a store ends processes", "no name at the write, with the end of other processes: the key is lost", [play(replaced, True)]),
    ("no name at the write, no name at the hello", "no name at the write and at the hello: the key is lost", [play(replaced, False)]),
    ("seed stands, erasure ends processes", "the seed stands, with the end of processes at an erasure: the key is lost", [play(no_seed)]),
    ("a failed write bars dead", "a failed write bars dead: the key", [play(failed_write)]),
    ("a failed write serves nothing", "a failed write serves nothing before a restart: the key is lost", [play(unsure, "lost")]),
    ("durable after a restart", "a durable record after a restart: the key is lost", [play(unsure, "cached")]),
    ("sends from a whole record", "a stored signature leaves a whole record only: the key is lost", [play(unsure, "damaged")]),
    ("no accept after dead", "no accept after dead: the key", [play(after_dead)]),
    ("dead is tested in the write", "its test in the write: the key", [play(between)]),
    ("no dead after accept", "no dead after accept: the key", [play(after_accept)]),
    ("listed process", "the listed process signs dead: the key", [play(sibling)]),
    ("word", "word and context: the key", [play(one_word)]),
    ("sid in the fields, V in the fields", "sid and V in the fields: the key", [play(replay)]),
    ("accept from D, dead from D", "both counts from D: the key", [play(outsider, [1, 2])]),
    ("accept count", "T for accept: the key", [play(counts, "accept")]),
    ("dead count", "T for dead: the key; the key is lost", [play(counts, "dead"), play(lifted)]),
    ("accept distinct", "distinct signers for accept: the key", [play(counts, "accept", True)]),
    ("dead distinct", "distinct signers for dead: the key", [play(counts, "dead", True)]),
    ("report after the mark", "a report after the mark: the key", [play(unmarked)]),
    ("only the record of these fields, a store ends processes", "the record of these fields, with the end of other processes: the key is lost", [play(other_record)]),
    ("erasure tests the name", "the test at the erasure of seeds: the key is lost", [play(timer)]),
    ("no word ends a record", "no word ends a pending record: the key is lost", [play(given_up)]),
    ("known purpose", "the known purpose: a key of the cheaters", [play(own_key, "purpose")]),
    ("count of reports", "f + 1 reports: the same", [play(own_key, "count")]),
    ("distinct reports", "distinct reports: the same", [play(own_key, "repeat")]),
    ("one key", "reports on one key: the same", [play(own_key, "mixed")]),
    ("one channel", "one channel: fewer than T honest holders; neither count; an honest uploader is named", [play(aside, "accept"), play(aside, "accept", TWO), play(aside, "dead"), play(stolen, "rows", 2), play(stolen, "rows", 1), play(stolen, "sums", 2), play(stolen, "list", 2), play(stolen, "rows", 2, TWO)]),
    ("lists the uploaders first", "uploaders first: no run and no name", [play(unnamed, FIVE, "no run")]),
    ("names silence at the hello", "names for silence at the hello: the same", [play(unnamed, {}, "no run", mute=(4,))]),
    ("no dead after tags on the name", "no request for dead after tags on the name: neither count", [play(unnamed, {}, "neither count", fuss="name")]),
    ("no dead amid tags on the table", "no request for dead amid tags on the table: the same", [play(unnamed, {}, "neither count", fuss="table")]),
    ("names on decoded inputs", "names on 2f + 1 vectors: an honest uploader is named", [play(framed)]),
    ("names silence", "names a silent uploader: a dead run that names nobody", [play(unnamed, up=dict(silent=(4,)))]),
    ("names fields", "inputs that differ between fields: the same", [play(unnamed, **FIELD)]),
    ("names digit masks", "the relation among digit masks: the same", [play(unnamed, inputs=lambda r, j, x: whole(x, slice(N0, N0 + 1), 1))]),
    ("names long values", "values above 7.5 deviations: the same", [play(unnamed, inputs=lambda r, j, x: whole(x, slice(N0, N0 + 2), np.array([3 * 2**30, -2**30])))]),
    ("names long m2", "the same test on the mask of K2: the same", [play(unnamed, inputs=lambda r, j, x: whole(x, slice(M2_.start, M2_.start + 1), 2**22))]),
    ("names long masks", "the length of projection masks: the same", [play(lambda n: unnamed(n, inputs=lambda r, j, x: whole(x, M_, 160 * (2 * n.rng.integers(0, 2, 3 * KR) - 1) - small(centred(x["m"], PM))[M_])))]),
    ("names rows", "rows that do not follow: the same", [play(unnamed, up=dict(change=add(at_row(1, 1, (1,)))))]),
    ("names projections", "projections that do not follow: the same", [play(unnamed, pr=dict(change=add(1)))]),
    ("names long errors", "the length of errors: the same", [play(noisy, {}, (1, 5, 1))] * 3),
    ("names aligned errors", "the inner products: the same", [play(noisy, THREE, (1.44,) * 3)]),
]
IDLE = [
    ("short list", "the lower end of the list", [play(short_list)]),
    ("no name at the hello", "the test on the name at the hello alone", [play(replaced, False)]),
    ("projections on the own coin", "the own coin alone", [play(many_coins)]),
    ("one projection", "one projection alone", [play(many_coins)]),
    ("erases after the projection", "the erasure after the projection alone", [play(many_coins)]),
    ("projections on the own coin, one projection", "the own coin and one projection, with the erasure kept", [play(many_coins)]),
    ("a failed test closes", "the close after the test on errors", [play(long_error, True)]),
    ("K2", "the bound on masks", [play(long_mask, slice(NX, NX + 1), 2**20)]),
    ("K4", "the bound on digit sums", [play(long_mask, slice(N0, N0 + 1), 2**45)]),
    ("K2, K4", "both bounds", [play(long_mask, slice(NX, NX + 1), 2**45)]),
    ("no name at the write", "the test on the name at the write alone", [play(replaced, True), play(replaced, False)]),
    ("a store ends processes", "the end of other processes at a store alone", [play(replaced, True), play(other_record)]),
    ("seed stands", "the test on the seed alone", [play(no_seed)]),
    ("erasure ends processes", "the end of processes at an erasure alone", [play(no_seed)]),
    ("only the record of these fields", "the record of these fields alone", [play(other_record)]),
    ("inputs from sigma", "inputs from the seed of the run alone", [play(twice, "inputs")]),
    ("inputs name the run", "sid and i in their labels alone", [play(twice, "inputs")]),
    ("errors from sigma", "the key of the errors from this seed alone", [play(twice, "errors")]),
    ("errors name the run", "sid and i in its label alone", [play(twice, "errors")]),
    ("sid in the fields", "sid in the fields alone", [play(replay)]),
    ("V in the fields", "V in the fields alone", [play(replay)]),
    ("task in the fields", "the task in the fields", [play(replay, [2, 4])]),
    ("table in the fields", "the hash in the fields", [play(zero_dead)]),
    ("accept from D", "accept from D alone", [play(outsider, [1, 2]), play(outsider, [1, 2, 3])]),
    ("dead from D", "dead from D alone", [play(outsider, [1, 2]), play(outsider, [1, 2, 3])]),
]
LONG = [("K2", "a projection mask, taken out of the message", (slice(NX, NX + 1), 2**20, 2**20), "totals on rows"), ("K4", "a digit mask", (slice(N0, N0 + 1), 2**45), "totals on rows"),
        ("K4", "two digit masks that keep their relation", (slice(N0, N0 + 2), np.array([3 * 2**45, -2**45])), "none"), ("K2", "the mask m2", (slice(M2_.start, M2_.start + 1), 2**40), "none")]


def end_of(p, seed, drop=()):
    net = World(seed, drop)
    p(net)
    return net.end


if __name__ == "__main__":
    failed = []
    def check(text, ok):
        print(("ok    " if ok else "FAIL  ") + text)
        failed.extend([text] * (not ok))
    controls(check, TABLE, IDLE, HONEST, World)
    at_ = [rules for rules, _, _ in TABLE].index
    beside = [end_of(p, n) for _, _, plays in TABLE[at_("permutation"):][:3] + TABLE[at_("one channel"):] for n, p in enumerate(plays)]
    check("under all rules the plays beside an honest coordinator end in a key with T honest holders, or name cheaters alone: %d of %d" % (beside.count(""), len(beside)), not any(beside))
    for rule, text, how, want in LONG:
        kept, gone = long_alone(World(0), *how), long_alone(World(0, [rule]), *how)
        check("long, with no false row: %s: refused by %s, and without it by %s" % (text, kept, gone), (kept, gone) == (rule, want))
    rates = [[end_of(play(aligned), n, drop) for n in range(30)].count("nobody named") for drop in ((), ["permutation"])]
    print("aligned masks on 30 seeds, dead runs that name nobody: %d under all rules, an end that the model allows, and %d without the permutations" % tuple(rates))
    print("%d rows with %d plays, %d idle rows with %d plays, %d failed" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), sum(len(r[2]) for r in IDLE), len(failed)))
    sys.exit(bool(failed))
