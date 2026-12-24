"""Parts of certificates_inputs.py: plays on the judge after the lock, lies that are named, and the rows of the rule tables."""
from _cert_plays_rounds import *


def recorded(net, bad=(3, C), **kw):
    """A batch on true values, through its first attempt."""
    g = three(net, bad, **kw)
    r = g.run([1, 3])
    r.whole(tries=1)
    return g, r


def frame_share(a, make, net):
    """A certificate on the true message of signer 1 on row a, with a part that make changes."""
    g, r = recorded(net)
    return g.framed(r, cert_share(r, r.seen["row2"][1][a], r.att, **make(r)))


def false_file(net):
    g, r = recorded(net)
    sk, vk = net.pair("sig")
    file = dict(g.file, vk=g.file["vk"] | {1: vk})
    task = dict(r.task, file=H("file", file))
    id = name(task_hash(net, task), r.b.hashes, r.b.nonces)
    say = lambda x: (lambda m: dict(m, sig=net.sign(sk, label(net, m), None, x)))(dict(step="delta", frm=1, to=C, id=id, dg=JUNK * 2, body=x, root=None))
    d = r.seen["delta"][1]["body"]
    return g.framed(r, dict(head(r, "twice", msg=say(d), other=say(bump(d))), task=task, file=file))


def other_group(net):
    """A true complaint in a second group of the same parties goes to the judge of the first."""
    g = three(net)
    g2 = three(net)
    r = false_share(g2, 3, [3])
    return g.honest([Judge(net, g.file).judge(cert=r.end[2]["cert"])])


def bad_task(net):
    g, r = recorded(net)
    return g.framed(r, dict(head(r, "slots", row=r.seen["row"][1], msg=r.seen["delta"][1]), task=dict(r.task, n=13)))


def two_batches(kind, net):
    g, r = recorded(net)
    r2 = g.run([1, 3])
    r2.ready("delta")
    return g.framed(r, head(r, "slots", row=r.seen["row"][1], msg=r2.seen["delta"][1]) if kind == "slots" else head(r, "twice", msg=r.seen["delta"][1], other=r2.seen["delta"][1]))


def forged(net):
    g, r = recorded(net)
    m = r.seen["row2"][1][3]
    return g.framed(r, cert_share(r, plain_change(m, M=bump(m["body"]["M"])), r.att), head(r, "twice", msg=r.seen["delta"][1], other=dict(r.seen["delta"][1], body=bump(r.seen["delta"][1]["body"]))))


def other_step(net):
    g, r = recorded(net, ())
    return g.framed(r, head(r, "twice", msg=r.seen["set!"], other=dict(r.seen["loaded!"]["sig"], step="set")))


def complaint(r, t=None, **change):
    """A complaint of holder 3 on the true row of signer 1."""
    b, m = r.state(3), r.seen["row"][1]
    x = dict(row=m["body"], F=b.rec["pts"][1], fs=b.rec["salts"][1], rho=b.P[1, "mask", "rho"], rs=r.nodes[3].stream(b, 1, 3, "salt", "rho", 0)) | change
    lst = r.b.view["key mask"][1]
    if t:
        lst = lst | {3: H("told", b.id, 1, 3, "rho", x["rs"], x["rho"])}
    tt = b.t | tree({("key mask", 1): lst})
    return head(r, "complaint", row=m, msg=r.nodes[3].say(b, "complaint", 1, H(tt), x), t=tt, list=lst)


def false_points(own_digest, net):
    g, r = recorded(net)
    return g.framed(r, complaint(r, own_digest, rho=bump(r.state(3).P[1, "mask", "rho"])), complaint(r, F=bump(g.recs[3]["pts"][1])))


def two_rows(net):
    g = three(net)
    r = false_share(g, 3, [3])
    c, b = r.end[2]["cert"], r.state(3)
    true = coefficients([1, 2], weigh(b.chi, (b.rec["F"][:2] - b.rho[:2]) % Q))
    return g.framed(r, dict(c, row=resign(r, c["row"], body=(b.chi, true))))


def one_row_two_coins(net):
    """Signer 3 signs its false row again, on a coin under which it meets the points of helper 1."""
    g = three(net)
    r = false_share(g, 3, [3])
    c, b = r.end[2]["cert"], r.state(3)
    (chi, row), v = c["row"]["body"], (b.rec["F"][0] - b.rho[0]) % Q
    chi = np.array(chi)
    chi[:, 0] = (chi[:, 0] + (at(row, [1])[0] - weigh(chi, v[None])[0]) * pow(int(v.flat[0]), -1, Q)) % Q
    return g.framed(r, dict(c, row=resign(r, c["row"], body=(chi, row))))


def false_pieces(net):
    g, r = recorded(net)
    return g.framed(r, head(r, "coin", row=r.seen["row"][1], pieces=r.b.pieces | {3: JUNK}, t=r.b.t, hashes_=r.b.view["piece hash"]))


def false_hashes(net):
    g, r = recorded(net)
    x = r.b.view["piece hash"]
    return g.framed(r, head(r, "piece", msg=r.seen["piece"][2], t=r.b.t, hashes_=x | {2: JUNK}), head(r, "coin", row=r.seen["row"][1], pieces=r.b.pieces | {3: JUNK}, t=r.b.t, hashes_=x | {3: H("piece hash", r.b.id, 3, JUNK)}))


def equal(kind, net):
    g, r = recorded(net, ())
    if kind == "mixed":
        return g.framed(r, head(r, kind, msg=r.seen["piece"][2], other=r.seen["ack"][2]))
    return g.framed(r, *[head(r, kind, msg=m, other=m) for m in (r.seen["delta"][1], r.seen["set!"], r.seen["loaded!"]["sig"])])


def digest_cert(r, **change): return head(r, "loaded", **dict(msg=r.seen["loaded!"]["sig"], set=r.b.set, chi=r.b.chi, rows={j: m["body"][1] for j, m in r.seen["loaded!"]["rows"].items()}, t=r.b.t) | change)


def other_rows(net):
    g, r = recorded(net, (3,))
    return g.framed(r, digest_cert(r, set=dict(r.b.set, delta=bump(r.b.set["delta"]))), digest_cert(r, chi=bump(r.b.chi)))


def cor(r, j, a): return r.b.shown["cor", C, j, a]


TABLE_C = LOAD + ROUNDS
TABLE_D2 = [
    ("file of the judge", FRAME, [false_file]),
    ("task names file", FRAME, [other_group]),
    ("one identifier", FRAME, [P(two_batches, "slots"), P(two_batches, "twice")]),
    ("judge signature", FRAME, [forged]),
    ("label step", LEAD, [other_step]),
    ("judge path", FRAME, [P(frame_share, 3, lambda r: dict(cor={3: bump(cor(r, 1, 3), 0, r.att), "U": cor(r, 1, "U")})), P(frame_share, 2, lambda r: dict(delta=bump(r.b.set["deltas"][1]))), false_hashes]),
    ("judge place", FRAME, [P(frame_share, 3, lambda r: dict(cor={3: cor(r, 3, 3), "U": cor(r, 1, "U")}, places={3: ("cor", C, 3, 3)}))]),
    ("root of key", FRAME, [P(frame_share, 3, lambda r: dict(kappa=JUNK))]),
    ("challenge at the judge", FRAME, [P(frame_share, 2, lambda r: dict(c=words((4,), "other")))]),
    ("one digest", FRAME, [P(false_points, True)]),
    ("complaint holds row", FRAME, [two_rows]),
    ("points on hashes", FRAME, [P(false_points, False)]),
    ("pieces at the judge", FRAME, [false_pieces]),
    ("unequal values", FRAME, [P(equal, "twice")]),
    ("unequal sets", FRAME, [P(equal, "mixed")]),
    ("own rows of digest", LEAD, [other_rows]),
]
RULES_SIGN = RULES_LOAD + RULES_ROUNDS + [("complaint holds coin", "rule 6: a complaint that names no coin; an honest helper is named", [one_row_two_coins])]
IDLE_SIGN = IDLE_LOAD + IDLE_ROUNDS + [("judge tests task", "the tests of a task at the judge", [bad_task])]


def named(who, lie, net, shape=(7, 3, 2), S=(2, 4, 7), width=None, hook={}):
    """One party lies, and the judge names it and no other."""
    g = Group(net, *shape, (who,), width=width)
    r = g.run(S, n=12, lie={who: lie}, hook=hook)
    if who == C:
        r.co.corrupt = False
    r.whole()
    return r.end is not None and settle(r) == ({who}, [])


def best_row(net):
    g = Group(net, 7, 3, 2, (4,))
    return settle(false_share(g, 4, [4, 7], S=(2, 4, 7))) == ({4}, [])


def two_words(net):
    """Two unequal values under one step name their signer, and so do a piece and a digest on two sets."""
    g, r = recorded(net)
    d, s, t, p = r.seen["delta"][3], r.seen["set!"], r.seen["loaded!"]["sig"], r.seen["piece"][3]
    pairs = [(d, bump(d["body"]), 3), (s, dict(s["body"], delta=bump(s["body"]["delta"])), C), (t, t["body"] | {"chi": JUNK}, C)]
    return all(verdict(r, head(r, "twice", msg=m, other=resign(r, m, body=x))) == who for m, x, who in pairs) \
        and verdict(r, head(r, "mixed", msg=resign(r, p, body=(JUNK, p["body"][1])), other=r.seen["ack"][3])) == 3


def true_words(net):
    """Each kind of certificate on true values names no one, apart from a complaint, which names its author."""
    g, r = recorded(net)
    b, one = r.b, r.state(1)
    certs = [cert_share(r, m, r.att) for st in ("row1", "row2") for m in r.seen[st][1].values()]
    certs += [head(r, "key", kappa=one.kappa, msg=m, t=b.t, t2=b.t2, cor={y: b.shown["cor", 1, None, y] for y in (a, "U")}, delta=b.set["delta"], att=r.att) for st in ("sum1!", "sum2!") for a, m in r.seen[st]["sums"][1].items()]
    certs += [head(r, "piece", msg=m, t=b.t, hashes_=b.view["piece hash"]) for m in (r.seen["piece"][1], r.seen["pieces!"])]
    certs += [head(r, "coin", row=r.seen["row"][1], pieces=b.pieces, t=b.t, hashes_=b.view["piece hash"]), head(r, "slots", row=r.seen["row"][1], msg=r.seen["delta"][1]), digest_cert(r)]
    return all(verdict(r, c) is None for c in certs) and not net.refused and verdict(r, complaint(r)) == 3


def tag_lie(a, v): return {("row", a): lambda x, b: dict(x, tags=bump(x["tags"], len(x["tags"]) - 1, v, 1))}
def last_part(a): return {("row", a): lambda x, b: dict(x, M=bump(x["M"], len(x["M"]) - 1))}


HONEST_SIGN = [
    *[P(named, 4, lie_on(a)) for a in (1, 2, 3, 4)], *[P(named, 4, tag_lie(a, v), width=1) for a in (2, 3) for v in (0, 3)], *[P(named, 4, last_part(a), width=1) for a in (2, 3)],
    *[P(named, C, {("sum", a): lambda x, b: dict(x, M=bump(x["M"], len(x["M"]) - 1))}, width=1) for a in (1, 2, 3, 4)], P(named, C, {("sum", 2): lambda x, b: dict(x, tags=bump(x["tags"]))}),
    P(named, 4, {"delta": lambda x, b: bump(x)}), best_row, P(named, 5, {"piece": lambda x, b: (x[0], JUNK)}), P(named, 4, {"row": lambda x, b: (bump(x[0]), x[1])}), P(named, 5, {"complain": 2}),
    P(named, C, {"set": lambda x, b: dict(x, delta=bump(x["delta"]))}), P(named, C, {"pieces": lambda x, b: x | {3: JUNK}}), two_words, true_words,
    P(named, 4, lie_on(1), hook={"row1": lambda x, r: x | {4: {1: dict(x[4][1], to="all")}}}), P(named, 4, {"delta": lambda x, b: bump(x)}, hook={"delta": lambda x, r: x | {4: dict(x[4], dg=JUNK)}}),
    P(named, C, {("sum", 1): lambda x, b: dict(x, M=bump(x["M"]))}, hook={"sum1!": lambda y, r: dict(sums=y["sums"] | {2: {1: dict(y["sums"][2][1], to=4)}})}),
]
