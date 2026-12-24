"""Plays on Table C, on the row of Table B on replies, and on the decoder, for moulin_lead_inputs.py."""
from _moulin_lead_world import *

at_ = lambda fr, phase, rnd: fr["phase"] == phase and fr["round"] == rnd
FORM = dict(cheat=lambda w, i, fr, sent: w.as_(i, fr, {}))
def stranger(w): return w.net.pair("sig")
def shift(how, phase=0, rnd=6): return dict(cheat=lambda w, i, fr, sent: moved(w, i, fr, how(i)) if at_(fr, phase, rnd) else fr)


def lie(w, rep, lines, by=None): return [(i, rep, w.net.sign(w.m[by or i].sk, "report", rep)) for i in lines]
def blame(w, i, fr, sent): return w.as_(i, fr, ("complaint", 1)) if at_(fr, 0, 2) else fr


def low_list(net, how):
    """Honest party 1 also sits in a short list beside the cheaters of the naming. The list ended its key generation at the public key, or holds a key of the cheaters."""
    w = World(net, 7, 10, (2, 3, 4)) if how == "reports" else World(net, 5, 8, (2, 3))
    pk = w.I.key() if how == "own" else w.pk
    desc, name = w.committee({i: w.m[i] for i in {1} | w.bad}, 3, 1, pk, w.I.secret[pk] if how == "own" else 7)
    file = dict(key_file(w.I, desc, name, pk), **({} if how == "own" else dict(sig=net.rng.bytes(32))))
    told = dict(reports=lie(w, (H(desc), name, pk, b""), w.bad)) if how == "reports" else dict(file=file, tr=H("tr", pk))
    return w.lead.take_sharing(desc=desc, **told) and w.life(Calm(cheat=blame), 1) and w.named()


def after_move(w):
    """The key moves to five new parties, of which the last is a cheater. The old honest parties retire."""
    old = w.desc, w.name
    [x.shares.clear() for i, x in w.m.items() if i not in w.bad]
    w.old, w.m, w.bad = w.m, {i: Member(w.net, w.I, "n%d" % i, i == 5) for i in range(1, 6)}, {5}
    w.desc, w.name = w.committee(w.m, 3, 1, w.pk, w.I.secret[w.pk], 1, w.name)
    return old


def misnamed(net, how):
    """The coordinator is shown a false name or key on the true description."""
    w = World(net, 3, 5, (5,))
    pk = w.I.key() if how == "own" else w.pk
    rep, true = (H(w.desc), net.rng.bytes(32), pk, b""), [w.m[i].report(desc=H(w.desc)) for i in (1, 2)]
    if how == "other":
        far, name = w.committee({1: w.m[1], 2: w.m[2], **{i: Member(net, w.I, "x%d" % i, True) for i in (3, 4, 5)}}, 3, 1, pk, 7)
        told = dict(reports=[w.m[i].report(desc=H(far)) for i in (1, 2)] + lie(w, (H(far), name, pk, b""), [5]))
    elif how == "old":
        old = after_move(w)
        w.serve(w.desc, pk)
        told = dict(file=key_file(w.I, *old, pk))
    else:
        file = key_file(w.I, w.desc, rep[1], pk)
        told = dict(own=dict(file=file, tr=H("tr", pk)), sig=dict(file=dict(file, sig=net.rng.bytes(32))), link=dict(reports=lie(w, rep, [1, 2, 3], 5)), few=dict(reports=lie(w, rep, [5])),
                    again=dict(reports=lie(w, rep, [5] * 3)), mixed=dict(reports=lie(w, rep, [5]) + true))[how]
    return w.lead.take_sharing(desc=w.desc, **told) and w.life(Calm(), 1) and w.late()


def outdated(net):
    """The operator still names the old committee, and the coordinator holds the file of the new one."""
    w = World(net, 3, 5, (5,))
    old = after_move(w)
    w.lead.hold(file=key_file(w.I, w.desc, w.name, w.pk, old[1]))
    w.m = w.old
    return w.lead.take_sharing(desc=old[0], file=key_file(w.I, *old, w.pk)) and w.life(Calm(), 1) and w.late()


def later(net):
    """The file of the new committee comes after the coordinator has taken the old sharing."""
    w = World(net, 3, 5, (5,))
    old = after_move(w)
    w.lead.hold(file=key_file(w.I, w.desc, w.name, w.pk, old[1]))
    w.m = w.old
    return w.life(Calm(), 1) and w.late()


def false_higher(net, how):
    """The key has not moved, and the coordinator is shown a file of higher order."""
    w = World(net, 3, 5, (5,))
    high, pk = dict(w.desc, order=1), w.I.key() if how == "own" else w.pk
    file = dict(key_file(w.I, w.desc, w.name, pk), desc=high) if how == "desc" else dict(key_file(w.I, high, w.name, pk), **(dict(sig=net.rng.bytes(32)) if how == "sig" else {}))
    w.lead.hold(file=file)
    return w.life(Calm(), 9) == "ended"


def on_reports(net):
    """An honest run. After a move the coordinator starts on reports, which name the old sharing. A false report comes first."""
    w = World(net, 3, 5, (5,))
    ok = w.life(Noisy(), 30) == "signed"
    after_move(w), w.serve(w.desc, w.pk)
    return ok and w.lead.take_sharing(desc=w.desc, reports=lie(w, (H(w.desc), bytes(32), w.pk, b""), [5]) + [w.m[i].report(desc=H(w.desc)) for i in (1, 2, 3)]) and w.life(Noisy(), 30) == "signed" and not (w.named() or w.late())


def lower_f(net):
    w = World(net, 5, 8)
    w.lead.take_sharing(desc=w.desc, file=key_file(w.I, w.desc, w.name, w.pk), f=1)
    return w.life(Calm(), 2) and w.named()


def stale(net, good=None):
    """The cheater at line 3 is identified. The coordinator then starts on a committee where line 3 is honest, and two cheaters shift their shares along a polynomial through lines 4 and 5."""
    w = World(net, 3, 5, (3,))
    w.life(Calm(**FORM), 2)
    w.m, w.bad, pk = {i: Member(net, w.I, "q%d" % i, i < 3) for i in range(1, 9)}, {1, 2}, w.I.key()
    desc, name = w.committee(w.m, 5, 2, pk, w.I.secret[pk])
    w.serve(desc, pk), w.lead.take_sharing(desc=desc, file=key_file(w.I, desc, name, pk))
    return w.life(Calm(**shift(lambda i: [through(i, (4, 5))])), 1) and w.named(good)


def crowd(net, listed):
    """Strangers, or one coordinator of the list, open runs until the memory of each host is full."""
    w = World(net, 3, 5)
    task = dict(desc=H(w.desc), name=w.name, pk=w.pk, S=[1, 2, 3, 4, 5], W=[1, 2, 3, 4, 5], G=[1, 2, 3, 4, 5])
    for _ in range(2 * ROOM):
        sk, lk = w.second if listed else stranger(w)
        [x.open(fr=frame(net, sk, 0, w.greet(i, sk, lk), lk, H(task), 0, 0, task, i)) for i, x in w.m.items()]
    return w.life(Calm(), 1) and w.late()


def liars(net):
    """Three coordinators of the list lie, and each opens runs up to the largest cap."""
    w = World(net, 3, 5)
    task = dict(desc=H(w.desc), name=w.name, pk=w.pk, S=[1, 2, 3, 4, 5], W=[1, 2, 3, 4, 5], G=[1, 2, 3, 4, 5])
    keys = [w.second, stranger(w), stranger(w)]
    [x.leads.update(lk for _, lk in keys) for x in w.m.values()]
    [x.open(fr=frame(net, sk, 0, w.greet(i, sk, lk), lk, H(task), 0, 0, task, i)) for sk, lk in keys for _ in range(CAP) for i, x in w.m.items()]
    return w.life(Calm(), 1) and w.late()


def shared(net):
    """One honest coordinator, with one link key, serves two committees that share host 1."""
    w, v = World(net, 3, 5), World(net, 3, 5)
    w.approve(b"m")
    id, v.I, v.pk, v.second = w.batch(Calm()), w.I, w.I.key(), w.second
    v.m = {i: w.m[1] if i == 1 else Member(net, w.I, "b%d" % i) for i in range(1, 6)}
    v.desc, v.name = v.committee(v.m, 3, 1, v.pk, w.I.secret[v.pk])
    v.lead = w.lead.beside()
    v.serve(v.desc, v.pk), v.lead.take_sharing(desc=v.desc, file=key_file(w.I, v.desc, v.name, v.pk))
    [v.lead.live.pop(v.batch(Calm())) for _ in range(CAP)]
    return w.phase(id, Calm(), b"m") is not None and w.late()


def greetings(net):
    """The network sends party 1 copies of an old greeting, just before a new one."""
    w = World(net, 3, 5)
    w.life(Calm(), 1)
    old = next(x for x in w.replies if x["round"] < 0)
    return w.life(Calm(inject=lambda w, i, fr: [("hello", old)] * OPEN if i == 1 and fr["round"] < 0 else ()), 1) and w.late()


def whole(net, how):
    """Nobody is corrupt. The draws for channels repeat, and the network speaks for all parties with their frames of an earlier batch. The salts differ, by new draws or by a counter.
    With a coarse clock the caller asks for the second batch within the reading of the first, and once more at the next reading if it is refused."""
    w = World(net, 3, 5, stuck=True)
    count, w.lead.grain = itertools.count(), 64 if how == "coarse" else 1
    if how == "counter":  # the salts of a caller on the crates, where the task and a counter stand for rid
        w.lead.salt = lambda b, n: H("salt", w.lead.hedge, b["task"], next(count))
    w.life(Calm(), 1)
    old = {(x["sender"], x["round"]): x for x in w.seen if x["phase"] == 0}
    w.I.now += 0 if how == "coarse" else LIFE + 1
    if how != "counter":
        w.lead.source = lambda same=w.lead.source: same() if next(count) < 3 else net.rng.bytes(32)
    adv = Calm(extra=lambda w, fr, sent: [dict(fr=old[i, x["round"] + 1]) for i, x in fr.items() if (i, x["round"] + 1) in old])
    if w.batch(adv) is None:
        w.I.now += w.lead.grain
        w.batch(adv)
    return w.named()


def old_tasks(net):
    """The network sends party 1 old tasks of the coordinator again, while a batch runs."""
    w = World(net, 3, 5)
    [w.life(Calm(), 1) for _ in range(CAP)]
    old = [x for x in w.replies if at_(x, 0, 0) and x["chan"] in {y["chan"] for y in w.seen if y["sender"] == 1}]
    w.I.now += LIFE + 1
    return w.life(Calm(inject=lambda w, i, fr: [("open", x) for x in old] if i == 1 and at_(fr, 0, 2) else ()), 1) and w.late()


def held_tasks(net):
    """While it is slow, the network holds back the task to party 1, and the coordinator starts again after each such batch. The tasks come in a later batch, whose own frames are on time."""
    w, held = World(net, 3, 5), []
    def down(w, i, fr, call):
        if i == 1 and call == "open":
            held.append(fr)
            return dict(fr, sig=bytes(32))
        return fr
    for _ in range(CAP):
        w.batch(Calm(down=down))
        w.I.now += WAIT + 1
        w.lead.take_sharing(desc=w.desc, file=key_file(w.I, w.desc, w.name, w.pk))
    w.batch(Calm(inject=lambda w, i, fr: [("open", x) for x in held] if i == 1 and at_(fr, 0, 2) else ()))
    return len(held) == CAP and 1 in w.lead.log[-1].get("found", nothing())["silent"]


def borrowed(net):
    """Cheaters hand their greetings to honest party 4, return its bytes as their own, and send it the tasks that the coordinator signs on these channels."""
    w, own, tasks = World(net, 7, 10, (1, 2, 3)), {}, []
    def before(w, i, fr, ups):
        if fr["round"] < 0:
            own[fr["chan"]] = w.m[4].hello(fr=fr)["body"]["bytes"]
        elif at_(fr, 0, 0):
            tasks.append(fr)
            w.m[i].stamp = lambda a, lead, head, chan=fr["chan"]: chan[32:]  # the host of the cheater takes this channel
    cheat = lambda w, i, fr, sent: w.as_(i, fr, dict(bytes=own[fr["chan"]])) if at_(fr, 0, 0) else fr
    w.batch(Calm(before=before, cheat=lambda w, i, fr, sent: w.as_(i, fr, {}) if i == 1 and at_(fr, 0, 1) else cheat(w, i, fr, sent)))
    w.batch(Calm(before=before, cheat=cheat, inject=lambda w, i, fr: [("open", x) for x in tasks] if i == 4 and at_(fr, 0, 1) else ()))
    return w.late()


def twin(net):
    """The source of the coordinator repeats. Cheater 1 returns the bytes of honest party 2 as its own, and hands it a reply that was made for the cheater."""
    w = World(net, 3, 5, (1,), stuck=True)
    def before(w, i, fr, ups):
        if at_(fr, 0, 0):
            w.m[i].stamp = lambda a, lead, head, chan=fr["chan"]: chan[32:]  # the host of the cheater takes this channel
    cheat = lambda w, i, fr, sent: w.as_(i, fr, sent[2]["body"]) if at_(fr, 0, 0) else fr
    w.batch(Calm(before=before, cheat=cheat, inject=lambda w, i, fr: [("reply", x) for x in w.replies if x["to"] == 1 and at_(x, 0, 3)] if i == 2 and at_(fr, 0, 3) else ()))
    return w.late()


def two_desks(net):
    """One coordinator, whose source repeats, is asked for a batch on each of two committees at one time, and once more at the next reading if it refuses.
    The cheater at line 2 of the second returns the bytes of the honest party at line 2 of the first, and hands it a reply that was made for the cheater."""
    w, v = World(net, 3, 5, stuck=True), World(net, 3, 5, (2,))
    v.I, v.pk, v.m = w.I, w.I.key(), {i: Member(net, w.I, "b%d" % i, i == 2) for i in range(1, 6)}
    v.desc, v.name = v.committee(v.m, 3, 1, v.pk, w.I.secret[v.pk])
    v.lead = w.lead.beside()
    v.serve(v.desc, v.pk), v.lead.take_sharing(desc=v.desc, file=key_file(w.I, v.desc, v.name, v.pk))
    (id, first), second = w.lead.open(helpers=0), v.lead.open(helpers=0)
    own = w.carry(first, "hello", Calm())[2]["body"]
    second = second or v.lead.open(helpers=0)
    def before(v, i, fr, ups):
        if at_(fr, 0, 0):
            v.m[i].stamp = lambda a, lead, head, chan=fr["chan"]: chan[32:]  # the host of the cheater takes this channel
    calm = Calm(before=before, cheat=lambda v, i, fr, sent: v.as_(i, fr, own) if at_(fr, 0, 0) else fr)
    adv = Calm(inject=lambda w, i, fr: [("reply", x) for x in v.replies if x["to"] == 2 and at_(x, 0, 3)] if i == 2 and at_(fr, 0, 3) else ())
    v.carry(second[1], "hello", calm)
    for call in ("open", "reply", "reply", "reply"):
        v.carry(v.lead.close(id=second[0]), call, calm), w.carry(w.lead.close(id=id), call, adv)
    w.lead.close(id=id)
    return w.named()


def old_frames(net, stuck):
    """The network speaks for party 1 with its frames of an earlier batch on the same set."""
    w = World(net, 3, 5, stuck=stuck)
    w.life(Calm(), 1)
    old = {x["round"]: x for x in w.seen if x["sender"] == 1 and x["phase"] == 0}
    w.I.now += LIFE + 1
    w.batch(Calm(extra=lambda w, fr, sent: [dict(fr=old[fr[1]["round"] + 1])] if fr[1]["round"] + 1 in old else ()))
    return w.named() if stuck else w.late()


class Liar(Lead):
    def keeps(s, rule): return rule != "sets from Choose" and super().keeps(rule)


def short(net):
    """A coordinator of the list runs a helped batch on T = f + 1 holders, where each list fits."""
    w = World(net, 3, 5, (1, 2), 2)
    w.lead = Liar(net, w.I)
    w.serve(w.desc, w.pk), w.lead.take_sharing(desc=w.desc, file=key_file(w.I, w.desc, w.name, w.pk))
    w.batch(Calm(**shift(lambda i: [9 * i])), set=[1, 2, 3])
    return any(v != (w.I.secret[w.pk] - w.I.out[rid]["m"][0]) % PRIME for rid, v in w.m[3].opened)


def told(net):
    w = World(net, 3, 5)
    w.lead.outside(found=dict(nothing(), cheaters=[2]))
    return w.named()


def same_set(net):
    w = World(net, 3, 5, (1,))
    return w.life(Calm(**FORM), 6, set=[1, 2, 3]) and w.over()


def at_once(net):
    """The caller is asked for four batches, each on a reading of its own, before the first one runs."""
    w = World(net, 3, 5, (1,))
    def ask():
        w.I.now += 1
        return w.lead.open(helpers=0)
    [w.drive(Calm(**FORM), *x) for x in [ask() for _ in range(4)] if x]
    return w.over()


def misfit(net):
    w = World(net, 3, 5, (1,))
    return w.life(Calm(**shift(lambda i: [9])), 6) == "none"


def salts(net, guess, aim, stuck=True):
    """Cheaters guess the salts. They spoil the pairs that the audit will not open, or grind seeds until it fails on true messages.
    This audit bounds a sum of dithers at five deviations, so grinding is cheap here. ../moulin/majority-audit-grind.py grinds residues against the bound of the specification."""
    w = World(net, 5, 8, (1, 2), stuck=stuck)
    w.life(Calm(), 1)
    old = [next(x["body"]["common"]["salt"] for x in w.replies if at_(x, 0, n)) for n in (2, 3)]

    def cheat(w, i, fr, sent):
        r = next((x for x in w.m[i].runs.values() if x["chan"] == fr["chan"]), None)
        if at_(fr, 0, 1) and aim == "grind":
            rid = H(r["task"], {j: x["body"]["nonce"] for j, x in sorted(sent.items())})
            one, two = guess(rid, old, None)
            for p in audited(rid, two):
                r["seeds"][p] = max((net.rng.bytes(32) for _ in range(4000)), key=lambda x: dither(x, rid, one))
            return w.as_(i, fr, dict(fr["body"], seeds=[H("seed", x) for x in r["seeds"]]))
        if at_(fr, 0, 3) and aim == "dodge" and i == 1:
            shown = audited(r["rid"], guess(r["rid"], old, w.replies[-1]["body"]["common"])[1])
            return w.as_(i, fr, dict(fr["body"], vals=[v if p in shown else (v + 5000) % PRIME for p, v in enumerate(fr["body"]["vals"])]))
        return fr
    w.life(Calm(cheat=cheat), 3 if aim == "dodge" else 2)
    return sum(x.get("spoiled") == K for x in w.lead.log) == 3 if aim == "dodge" else any(not any(x.values()) for x in w.failures())


known = lambda source: lambda rid, old, seen: [H("salt", b"", (source, rid, n)) for n in (1, 2)]
again = lambda rid, old, seen: old
equal = lambda rid, old, seen: [seen["salt"]] * 2
early = lambda rid, old, seen: [seen["salt"], seen.get("next", seen["salt"])]


def frames(net, how):
    """The network adds a frame on the way to the coordinator, in the name of honest party 1."""
    w = World(net, 3, 5)
    sk, lk = stranger(w)
    mine = lambda phase, rnd: [dict(fr=x) for x in w.seen if x["sender"] == 1 and at_(x, phase, rnd)][:1]
    now = lambda sent, phase, rnd: sent.get(1) and at_(sent[1], phase, rnd)
    extra = {"key": lambda w, fr, sent: [dict(fr=frame(net, sk, 1, *(sent[1][k] for k in ("chan", "lead", "batch", "phase", "round")), {}), key=lk)] if now(sent, 0, 2) else (),
             "round": lambda w, fr, sent: mine(0, 2) if now(sent, 0, 3) else (), "copy": lambda w, fr, sent: [dict(fr=sent[1])] if now(sent, 0, 2) else (),
             "phase": lambda w, fr, sent: mine(1, 1) if now(sent, 2, 1) else ()}[how]
    w.approve(b"m")
    id = w.batch(Calm(extra=extra))
    [w.phase(id, Calm(extra=extra), b"m") for _ in range(2) if id in w.lead.live]
    return w.named()


def spoilt(net, fr): return dict(fr["body"], private={j: net.rng.bytes(32) for j in fr["body"]["private"]})


def between(net):
    """A second coordinator ends the channel of party 1 under its own key, and hands on what the party sends."""
    w = World(net, 3, 5)
    sk, lk = w.second
    down = lambda w, i, fr, call: frame(net, sk, 0, fr["chan"], lk, fr["batch"], 0, fr["round"], spoilt(net, fr) if fr["round"] == 3 else fr["body"], 1) if i == 1 else fr
    return w.batch(Calm(down=down)) is not None and w.named()


def replies(net, how):
    """The network adds a frame on the way to honest party 1."""
    w = World(net, 3, 5)
    sk, lk = stranger(w)
    if how == "run":
        w.life(Calm(), 1)
    chans = {x["chan"] for x in w.seen if x["sender"] == 1}
    def inject(w, i, fr):
        if i == 1 and how == "key" and at_(fr, 0, 3):
            return [("reply", frame(net, sk, 0, fr["chan"], fr["lead"], fr["batch"], 0, 3, spoilt(net, fr), 1))]
        if i == 1 and at_(fr, 0, 3 if how == "run" else 5) and how != "key":
            return [("reply", next(x for x in w.replies if at_(x, 0, 3) and x["chan"] in (chans if how == "run" else {fr["chan"]})))]
        return ()
    return w.batch(Calm(inject=inject)) is not None and (w.late() if how == "round" else w.named())


def first_reply(net):
    """Nobody is corrupt. The network sends party 1 the reply to round 1 of an earlier batch on the same set, which names its batch by the task."""
    w = World(net, 3, 5)
    w.life(Calm(), 1)
    old = next(x for x in w.replies if x["to"] == 1 and at_(x, 0, 1))
    return w.batch(Calm(inject=lambda w, i, fr: [("reply", old)] if i == 1 and at_(fr, 0, 1) else ())) == "failed" and w.late()


def old_phase(net):
    """The network sends party 1 the first reply of an earlier phase, in the first round of the next one."""
    w = World(net, 3, 5)
    w.approve(b"m")
    id = w.batch(Calm())
    inject = lambda w, i, fr: [("reply", next(x for x in w.replies if at_(x, 1, 1) and x["chan"] == fr["chan"]))] if i == 1 and at_(fr, 2, 1) else ()
    [w.phase(id, Calm(inject=inject), b"m") for _ in range(2)]
    return w.named()


def other_end(net):
    """A second coordinator opens a batch at party 1 just before the first one asks for disclosure."""
    w = World(net, 3, 5, (3,))
    sk, lk = w.second
    def down(w, i, fr, call):
        if i == 1 and fr["body"] == "End":
            task, chan = dict(desc=H(w.desc), name=w.name, pk=w.pk, S=[1, 2, 3], W=[1, 2, 3], G=[1, 2, 3]), w.greet(1, sk, lk)
            up = w.m[1].open(fr=frame(net, sk, 0, chan, lk, H(task), 0, 0, task, 1))
            w.m[1].reply(fr=frame(net, sk, 0, chan, lk, H(task), 0, 1, dict(common={1: up["body"]["nonce"], 2: net.rng.bytes(32), 3: net.rng.bytes(32)}, private={}), 1))
        return fr
    cheat = lambda w, i, fr, sent: w.as_(i, fr, dict(fr["body"], vals=[(v + 5000) % PRIME for v in fr["body"]["vals"]])) if at_(fr, 0, 3) else fr
    return w.batch(Calm(down=down, cheat=cheat)) == "failed" and w.named()


def notices(net, how):
    w = World(net, 3, 5)
    w.approve(b"m", but=(1,) if how == "refusal" else ())
    id = w.batch(Calm())
    if how == "restart":
        w.m[1].restart()
    up = lambda w, i, fr: dict(fr, sig=bytes(32)) if how == "lost" and i == 1 else fr
    w.phase(id, Calm(up=up, after=lambda w, id, phase, sent: w.lead.notice(id=id, phase=phase, i=1)), b"m")
    return w.named()


def helper(net):
    """A batch on nine parties, as the packed form takes at 7 of 10. The cheater is a helper, and gives signer 1 a false tag at the commit point."""
    w = World(net, 7, 10, (8,))
    w.batch(Calm(cheat=lambda w, i, fr, sent: false_tags(w, i, fr, {1}) if at_(fr, 0, 5) else fr), helpers=2)
    return w.named()


def last_reply(net):
    w = World(net, 3, 4, (1,))
    cheat = lambda w, i, fr, sent: false_tags(w, i, fr, {max(sent)}) if at_(fr, 0, 6) else fr
    return w.life(Calm(cheat=cheat, skips=True), 8) and w.over()


def two_phases(net):
    """The caller is asked for two phases at once, and closes the rounds of the second one step after those of the first. The cheater gives a false tag in the last phase,
    whose reply the network delivers first. The complaint on this tag comes between the two deadlines, on time for its own phase."""
    w, asked, held, timely = World(net, 3, 4, (1,)), [], [], True
    w.approve(b"m")
    def up(w, i, fr):
        if isinstance(fr["body"], tuple) and len(asked) > 1:
            held.append(fr)
            return dict(fr, sig=bytes(32))
        return fr
    adv = Calm(up=up, cheat=lambda w, i, fr, sent: false_tags(w, i, fr, {max(sent)}) if fr["phase"] and at_(fr, asked[-1][0], 1) else fr)
    for _ in range(8):
        id = w.batch(adv)
        if id == "none":
            break
        asked = [x for x in (w.lead.request(id=id, n=1, M=b"m", request="r", three=False) for _ in range(2)) if x]
        for call in ("request", "reply"):
            [w.carry(x[2], call, adv) for x in reversed(asked)]
            if held:
                w.I.now = w.lead.live[id]["phases"][1]["until"] + 1
                timely &= w.I.now <= w.lead.live[id]["phases"][2]["until"]
            closed = []
            for x in asked:
                if id in w.lead.live:
                    closed.append((x[0], 6, w.lead.online(id=id, phase=x[0])))
                    w.I.now += 1
                while held:
                    w.lead.take(fr=held.pop())
            asked = closed
        w.lead.live.pop(id, None)
    return timely and w.over()


def both_roles(net):
    w = World(net, 3, 5, host=1)
    return w.life(Calm(), 2) and w.late()


def retries(net, how):
    """A cheater spoils one request in three rounds and follows six, while other requests sign."""
    w, row, worst, id = World(net, 3, 5, (1,)), 0, 0, None
    cheat = lambda w, i, fr, sent: w.as_(i, fr, dict(terms=[(v + 1) % PRIME for v in fr["body"]["terms"]])) if "terms" in fr["body"] and aimed else fr
    for k in range(300):
        aimed = k % 4 == 0
        M = b"r%d" % (k if how == "bytes" else 0) if aimed else b"o%d" % k
        w.approve(M)
        got = "retired"
        while got == "retired":
            id = id if id in w.lead.live else w.batch(Calm())
            got = w.phase(id, Calm(cheat=cheat), M, request="r" if aimed else k, three=True, **(dict(counts=0) if how == "counts" else {}))
        row = row if not aimed else 0 if any(got) else row + (w.kind == 3)
        worst = max(worst, row)
    return worst > 5


def slow(net, each):
    """A cheater sends late, once past the wait of the parties or in each round just before the deadline."""
    w = World(net, 3, 5, (1,))
    def cheat(w, i, fr, sent):
        w.I.now += WAIT - 5 if each else (WAIT + 2) * at_(fr, 0, 2)
        return fr
    return w.life(Calm(cheat=cheat), 1) and w.late()


def task_again(net):
    w = World(net, 3, 5)
    inject = lambda w, i, fr: [("open", next(x for x in w.replies if x["chan"] == fr["chan"] and at_(x, 0, 0)))] if i == 1 and at_(fr, 0, 3) else ()
    return w.life(Calm(inject=inject), 1) and w.late()


def false_time(net):
    w = World(net, 3, 5)
    return w.life(Calm(extra=lambda w, fr, sent: w.lead.time(now=w.lead.now() + 99) or ()), 1) and w.late()


def old_batch(net):
    w = World(net, 3, 5)
    w.approve(b"m")
    id = w.batch(Calm())
    w.I.now = LIFE
    return w.phase(id, Calm(), b"m", K) and w.late()


def two_pairs(net):
    w = World(net, 7, 10, (1, 2, 3))
    w.batch(Calm(cheat=lambda w, i, fr, sent: false_tags(w, i, fr, {4, 5}) if i == 1 and at_(fr, 0, 3) else fr))
    w.batch(Calm(**shift(lambda i: [through(i, (6, 7, 8))])))
    return w.named()


def named_end(net):
    w = World(net, 7, 8, (5, 6, 7))
    w.batch(Calm(cheat=lambda w, i, fr, sent: false_tags(w, i, fr, {4}) if i == 5 and at_(fr, 0, 3) else fr))
    w.approve(b"m")
    w.phase(w.batch(Calm()), Calm(**shift(lambda i: [9, 0] if i == 5 else [0, through(i, (1, 2, 3))], 1, 2)), b"m", 2)
    return w.named()


def no_count(net):
    w = World(net, 5, 8, (1, 2))
    w.batch(Calm(**shift(lambda i: [through(i, (3, 4))])))
    return w.named()
