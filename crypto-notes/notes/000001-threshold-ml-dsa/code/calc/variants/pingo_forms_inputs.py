"""Pingo on keys off a ramp and in two further forms (streams by a block cipher, f readers), as parties that take messages and make the tests of Tables A to C. The plays are those of Table D (proofs/pingo.md).

Run: python3 pingo_forms_inputs.py   (about five minutes)

Keys, nonces, masks, the relation, the folding and locks have their true sizes, on ML-DSA-65. Keys are dealt. The engine of section 2 runs on messages in the lines that say so and in the last honest run, and is ideal elsewhere.
SHAKE256 stands for all hashes, and floats stand for the integer programs. Private draws, rotations, ideal coins and the seeds of keys come from numpy's generator.
Rotations are exact and never void, scores in the unit of section 2 have no dither, a root hashes the list of its leaves, and each piece of a mask takes 32 bytes of its stream.
Each named rule is dropped in turn, and the tests read as the base stay unless a row names them as its rule.
"""
import sys

from _inputs_kit import controls
from _pingo_forms_recover import *
from _shared_lack import high, low, totals

bad, FIVE, SEVEN, NINE = [], (1, 2, 3, 4, 5), (1, 2, 4, 5, 7, 9, 10), (1, 2, 4, 5, 7, 8, 10, 12, 13)
FAMILIES = ("four sets", FIVE, (1, 3)), ("Fano plane", (1, 2, 4, 6, 7), (1, 6)), ("affine plane", (2, 3, 5, 8, 9), (2, 8))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def start(net, kind, S, form=(), skip=0, **more): return Lead(net, deal(kind, form, S if kind == "covering 13" else None, skip), S, **more)
def signed(lead, sizes=(5,) * 12, pool={}, **more): return next((run["signature"] for run in lead.blocks(sizes, 2, pool, **more) if lead.lawful(run) and run["signature"]), None)
def released(lead, sizes=(5,) * 6, pool={}): return next((run for run in lead.blocks(sizes, 3, pool) if lead.lawful(run) and lead.opened_(run)), None)


def targets(lead, at=0, size=4, count=1, pool={}):
    """Blocks on the active set of block at, each with an attempt that no lawful score of a cheater lets pass. The scores show the total that this choice reads."""
    for _ in range(4):
        if not lead.pool((size,) * 13, **pool):
            return
        for b in (b for b, A in enumerate(lead.turns) if A == lead.turns[at]):
            run = lead.scored(b)
            k = run and next((k for k, pick in enumerate(run["picks"]) if pick and lead.outside(run, k)), None)
            if k is not None:
                yield run, k


def fits(lead, run):
    c, k = run["picks"][run["k"]][3], run["k"]
    gap = ml.mat_vec(lead.A, run["z"] % Q, ml.ZETAS) - ml.times(c, lead.t) - sum(WIDE * run["cells"][i][k] + WIDE // 2 for i in run["A"])
    return abs(ml.centred(gap)).max() < Q // 8


def on_messages(play, *how):
    """The play, with the engine of section 2 on messages."""
    def run(net):
        net.real, net.how = True, how
        return play(net)
    return run


def honest(kind, S, form=(), sizes=(5,) * 12):
    def run(net):
        lead = start(net, kind, S, form)
        sig = signed(lead, sizes, ctx=b"context")
        return sig and ml.stock_verify(PS, lead.pk, b"context", b"m", sig) and not ml.stock_verify(PS, lead.pk, b"context", b"n", sig) and not net.refused
    return run


def bent(**fields_):
    """Another value of a free field at an idle signer that reads no proof of party 1. Gives True if it answers and nothing opens."""
    def run(net):
        lead = start(net, "stock", FIVE, ("readers",), corrupt=(2, 3))
        for x in lead.blocks((5,) * 11):
            k = next((k for k, pick in enumerate(x["picks"]) if pick and lead.passes(x["b"], k, lead.row(x, k))), None)
            if x["b"] % 5 == 0 and k is not None:
                lists = dict.fromkeys(FIVE, lead.row(x, k))
                lead.prove(x, k, lists)
                sm = x["sums"][1] | {a: v(x["sums"][1][a]) for a, v in fields_.items()}
                return lead.answer(x, lists, {5: dict(items=[sm, *lead.items(x, 5)[1:]])}) and not lead.opened_(x)
    return run


# Table A

def kappa_shows(net):
    lead = start(net, "covering 10", (1, 2, 3, 4, 5, 6, 7, 8), corrupt=(1, 2, 3))
    return lead.pool((1,), until="roots") and (lead.entries_[3][0][0] - lead.view.kappa(0, 4, lead.label(lead.turns[0])) == obj(lead.who[4].part[lead.turns[0]]["kappa"])).all()


def named(kind, S, C, names, judge):
    def play(net):
        lead = start(net, kind, S, corrupt=C)
        run = released(lead, (6,) * 4, dict(names=names) if names else {})
        return run and judge(lead, run)
    return play


def doubled(lead, run):
    """The total that passed the window is the coin plus the scores of the cheaters and twice that of honest party 4."""
    b, k = run["b"], run["k"]
    coin, n = lead.net.coin[lead.pid, numbers(lead.net, lead.sizes)[b, k]], {i: lead.who[i].seen["n"][k] for i in run["A"]}
    return n[4] != 0 and (lead.coins[b, k] + sum(lead.row(run, k)) - coin - n[1] - n[3] - 2 * n[4]) % 2**13 == 0


def twice(net):
    """Party 4 is named twice, and the engine adds the masks of both slots. The total then moves by the difference of two masks."""
    lead = start(net, *FAMILIES[0][:2], corrupt=(1, 3))
    return any(lead.lawful(run) and lead.untested(run) for run in lead.blocks((6,) * 4, 2, dict(names=(1, 3, 4, 4))))


def lacks(lead, run):
    b, top = lead.d["B"] / 10**4, lead.d["level"] / 100
    return max(high(u, top) + low(d, top, lead.d["chain"]) for u, d in totals(len(run["A"]), lead.f, b, margin(b))) > 2.0**-65


def stalls(kind, S, second=(), form=()): return lambda net: not signed(start(net, kind, S, form, second=second))


def differences(kind, S, C):
    """The difference of two values kappa of an honest signer, once the known pieces are off."""
    def play(net):
        lead = start(net, kind, S, corrupt=C)
        lead.pool((1,) * 6, until="roots")
        seen = {(i, at): x - lead.view.kappa(0, i, lead.label(lead.turns[at])) for i, e in zip(S, lead.entries_) for at, x in zip(lead.firsts(i), e[0]) if i not in C}
        true = lambda i, at: obj(lead.who[i].part[lead.turns[at]]["kappa"])
        return any(i == j and (seen[i, a] - seen[j, b] == true(i, a) - true(j, b)).all() and (true(i, a) != true(j, b)).any() for (i, a), (j, b) in combinations(seen, 2))
    return play


def affine(skip):
    """One pool up to step 3 on each of the 126 signer sets, with no approval. Short differences of sent values give the key."""
    def play(net):
        key, diffs = deal("affine plane", skip=skip), []
        for S in combinations(range(1, 10), 5):
            lead = Lead(net, key, S, corrupt=[c for c in (1, 2) if c in S])
            lead.pool((1,) * 5, until="roots")
            seen = {(i, lead.turns[at]): x for i, e in zip(S, lead.entries_) for at, x in zip(lead.firsts(i), e[0])}
            diffs += [(i, A, B, d.astype(float)) for (i, A), (j, B) in combinations(seen, 2) for d in [seen[i, A] - seen[j, B]] if i == j and max(abs(d)) < 2**20]
        lead = Lead(net, key, FIVE, corrupt=(1, 2))
        return signs(lead, key_from(lead, diffs))
    return play


def cells_show(net):
    net.chosen = True
    lead = start(net, *FAMILIES[0][:2], corrupt=(1, 3))
    lead.pool((2,))
    sent = lead.scored(0, until="commit")[4]
    return ((unpack(sent[1], 10) - lead.pad(0, 4, bytes(48))[1]) % 1024 == lead.who[4].state[0]["cells"]).all()


def no_gate(net):
    net.chosen = True
    lead = start(net, *FAMILIES[0][:2], corrupt=(1, 3))
    return lead.pool((2,)) and lead.scored(0, skip=(2, 5))


def forged(net):
    lead = start(net, *FAMILIES[0][:2])
    sig = signed(lead, ctx=b"approved", pair=(b"", b"not approved"))
    return sig and ml.stock_verify(PS, lead.pk, b"", b"not approved", sig)


def empty(net):
    lead = start(net, *FAMILIES[0][:2])
    return lead.pool((1, 0)) and not signed(lead, (5, 0) * 8)


def shared(net):
    """Attempts with one value of b K_b + k. The difference of what the scores show is set against the difference of the honest totals."""
    lead, got = start(net, *FAMILIES[0][:2], corrupt=(1, 3)), {}
    for run in lead.blocks((4, 2, 1, 1), 1):
        for k in range(lead.sizes[run["b"]]):
            left = lead.coins[run["b"], k] + sum(lead.row(run, k)) - sum(lead.who[i].seen["n"][k] for i in run["A"])
            got.setdefault(run["b"] * lead.sizes[run["b"]] + k, []).append(left % 2**13)
    return [len(set(got[at])) for at in (2, 3)] == [1, 1] and [len(got[at]) for at in (2, 3)] == [3, 3]


def overwritten(net):
    """Blocks 1 to 7 have one attempt each, under the numbers of the attempts 1 to 7 of block 0, whose values d then hold the masks of other attempts."""
    lead = start(net, *FAMILIES[0][:2], corrupt=(1, 3))
    for _ in range(4):
        run = lead.pool((8,) + (1,) * 7) and lead.scored(0)
        for k in [k for k in range(1, 8) if run and run["picks"][k] and lead.passes(0, k, lead.row(run, k))][:1]:
            row = dict.fromkeys(FIVE, lead.row(run, k))
            if lead.prove(run, k, row) and lead.answer(run, row) and lead.untested(run):
                return True


def unequal(net):
    """Party 5 is told other sizes with the same sum. The cheaters follow the engine."""
    return released(start(net, *FAMILIES[0][:2], corrupt=(1, 3)), (3, 2, 3), dict(told={5: (2, 3, 3)}))


# Tables B and C: false scores

def false(kind, S, form, C, at, how=None, second=(), bend=None, keys=None, form_=None):
    """Cheater at claims the score that puts the total into the window. bend gives other fields of step 9, and keys a way to the keys."""
    def play(net):
        lead = start(net, kind, S, form, corrupt=C, how=how, second=second)
        for run, k in targets(lead, pool=dict(form=form_) if form_ else {}):
            lists = dict.fromkeys(S, lead.lift(run, k, at))
            return lead.prove(run, k, lists) and lead.answer(run, lists, bend(lead, run) if bend else {}, keys and (lambda x: keys(lead, x, at))) and lead.untested(run)
    return play


def delta(lead, run, at): return run["gammas"][run["A"].index(at)] * lead.check(run, at, 0) % P
def known(lead, run, label, r, owner=None, j=0): return int(lead.view.field(j, label, run["vw"], r, owner))


def divide(lead, run, at):
    d, out = delta(lead, run, at), []
    for r, i in enumerate(run["A"][:lead.f + 1]):
        key = known(lead, run, "key", r, i)
        out.append(key if i in lead.C else (key + (run["parts"][r] - key - known(lead, run, "blind", r) * d) * pow(1 + d, -1, P)) % P)
    return out


def borrow(lead, run, at):
    """The keys, if the hidden group reads the stream of a group that the cheaters hold. Public values show which try opens."""
    for x in lead.view.seed.values():
        piece = fields(lead.view.st(x, "key", run["vw"], 32 * (lead.f + 2)))
        keys = [(known(lead, run, "key", r, i) + piece[r] * (i not in lead.C)) % P for r, i in enumerate(run["A"][:lead.f + 1])]
        if lead.unlock(run, keys) and fits(lead, run):
            break
    return keys


def collide(net):
    """Two views whose cut names are equal, found by varying the last value of a false proof."""
    lead, runs = start(net, *FAMILIES[0][:2], ("cipher",), corrupt=(1, 3)), []
    for run, k in targets(lead):
        runs = [x for x in runs if x["pid"] == lead.pid] + [run | dict(pid=lead.pid, k=k, row=lead.lift(run, k, 1))]
        if len(runs) == 2:
            break
    seen = {}, {}
    for run in runs:
        lead.prove(run, run["k"], dict.fromkeys(FIVE, run["row"]))
        run["head"], run["tail"] = enc({a: v for a, v in run["proofs"][1].items() if a != "x"})[:-1], [enc(run["proofs"][i]) for i in run["A"][1:]]
    for x in range(1 << 16):
        for side, run in enumerate(runs):
            seen[side][H("cut", lead.seal(run["ct"], run["k"], run["ctilde"], run["row"], [run["head"] + enc(("x", x)) + b")", *run["tail"]])[0], size=CUTBITS // 8)] = x
        if x % 256 == 0 and seen[0].keys() & seen[1].keys():
            break
    cut = min(seen[0].keys() & seen[1].keys())
    for side, run in enumerate(runs):
        run["proofs"][1]["x"] = lead.who[1].state[run["b"]]["proof"]["x"] = seen[side][cut]
        lead.again(run, 1)
        lead.answer(run, dict.fromkeys(FIVE, run["row"]))
    one, two = (delta(lead, run, 1) for run in runs)
    lead.unlock(run, [known(lead, run, "key", r, i) if i in lead.C else (a * two - b * one) * pow(two - one, -1, P) % P for r, (i, a, b) in enumerate(zip(run["A"], runs[0]["parts"], run["parts"]))])
    return lead.untested(run)


def wraps(net):
    lead = start(net, *FAMILIES[0][:2], ("cipher",))
    run = released(lead)
    i, k = run["A"][0], run["k"]
    v, a = run["proofs"][i]["v"], obj(lead.who[i].seen["a"][k])
    return (v[:128] - v[128:256] == a[:128] - a[128:256]).all()


def zero(at, unread=(), count=None, copy=False):
    """All take a summary under which the check value of the cheater is zero. unread: readers that get it in place of the proof. copy: they get its values beside the proof."""
    def bend(lead, run):
        run["sums"][at] = sm = lead.zeroed(run, at)
        out = {j: dict(items=lead.items(run, j, count, [at] * (j in unread or j in lead.C))) | ({"count": count} if count else {}) for j in lead.S}
        out[at]["items"][run["A"].index(at)] = sm
        for x in out.values():
            x["items"] = [p | dict(values=sm["values"]) if copy and p is run["proofs"][at] else p for p in x["items"]]
        return out
    return bend


def cancel(how):
    """Party 1 does not read cheater 3. Its point moves so that the hidden piece of each blind cancels in the sum."""
    def bend(lead, run):
        run["move"] = move = -lead.check(run, 3, 0) * pow(lead.view.L[1] * weight((2, 3), 1, P), -1, P) % P
        if how == "value":
            sm = run["sums"][3]
            return {1: dict(items=[None, run["sums"][2], sm | dict(values=sm["values"][:3] + [(sm["values"][3] - move) % P])])}
        w = run["weights"][3]
        slope = lead.check(run, 3, 1, [w[0] + 1] + w[1:]) - lead.check(run, 3, 1)
        return {1: dict(handed={3: [(w[0] + move * pow(slope, -1, P)) % P] + w[1:]})}

    def keys(lead, run, at):
        left = lambda r: known(lead, run, "blind", r) * lead.check(run, 3, 0) + lead.view.L[1] * known(lead, run, "blind", r, j=1) * run["move"]
        return [known(lead, run, "key", r, i) if i in lead.C else (run["parts"][r] - run["gammas"][2] * left(r)) % P for r, i in enumerate(run["A"])]
    return false("stock", FIVE, ("readers",), (2, 3), 3, bend=bend, keys=keys)


def lists(kind, S, C, early, late, unread=()):
    """All proofs are true. Each signer is shown a list that is false at the place that early names in step 8, and late in step 9."""
    def play(net):
        lead = start(net, kind, S, ("readers",), corrupt=C)
        for run, k in targets(lead):
            return (lead.prove(run, k, {i: lead.lift(run, k, early[i]) for i in run["A"]})
                    and lead.answer(run, {j: lead.lift(run, k, late[j]) for j in S}, {c: dict(items=lead.items(run, c, None, unread)) for c in C}) and lead.untested(run))
    return play


def handed(on, own=False):
    """All proofs are true, and the list of step 9 is false at honest party 1, whose readers cheat. All take its summary on the kept or the listed score. own: party 1 is handed it too."""
    def play(net):
        lead = start(net, "stock", FIVE, ("readers",), corrupt=(2, 3))
        for run, k in targets(lead):
            if not lead.prove(run, k, {i: lead.lift(run, k, {1: 2, 2: 1, 3: 1}[i]) for i in run["A"]}):
                return False
            late = lead.lift(run, k, 1)
            if on == "listed":
                run["own"][1] = late[0]
                lead.again(run, 1)
            bend = {c: dict(items=lead.items(run, c, None, (1,))) for c in lead.C} | ({1: dict(items=[run["sums"][1], *lead.items(run, 1)[1:]])} if own else {})
            return lead.answer(run, dict.fromkeys(FIVE, late), bend) and lead.untested(run)
    return play


def aimed(net):
    lead = start(net, "stock", FIVE, ("readers",), corrupt=(2, 3))
    for run, k in targets(lead):
        for c in lead.C:
            run["scores"][c][k] = lead.who[c].aim(run["b"], k)
        row = dict.fromkeys(FIVE, lead.row(run, k))
        if lead.passes(run["b"], k, row[1]):
            return lead.prove(run, k, row) and lead.answer(run, row) and lead.untested(run)


def offset(lead, run):
    """The summary of honest party 1, whose readers cheat, moves against the false score of cheater 3."""
    sm = run["sums"][1]
    run["sums"][1] = sm = sm | dict(values=sm["values"][:3] + [(sm["values"][3] + lead.check(run, 3, 0)) % P])
    return {j: dict(items=[sm, *lead.items(run, j)[1:]]) for j in lead.S}


R, LINE = ("readers",), (1, 2, 4)
reading = lambda at, **more: false("stock", FIVE, R, (2, 3), at, **more)
after = {j: SEVEN[(r + 1) % 7] for r, j in enumerate(SEVEN)}
TABLE = (("size of S", "A: T signers; among T + 1 kappa shows", [kappa_shows]),
         ("no names", "A: no names; an honest score counts twice in a release, with the engine on messages", [on_messages(named("four sets", FIVE, (1, 3), (1, 3, 4, 4), doubled))]),
         ("no names", "A: the same, with a mask for each slot in the engine; a release outside the window", [on_messages(twice, "slots")]),
         ("no names", "A: no names; a release among T' + 1 has a lack above 2^-65", [named("stock", FIVE, (1, 3), (1, 2, 3, 4), lacks)]),
         ("no names", "A: no names; a release on a line of the plane does not fit t", [named(*FAMILIES[1][:2], (1, 2), LINE, lambda lead, run: not fits(lead, run))]),
         ("number of an attempt", "A: the number of an attempt; under b K_b + k in the streams differences of honest totals show, with the engine on messages", [on_messages(shared)]),
         ("number of an attempt", "A: the same, with wires and values d at this number too; a release outside the window", [on_messages(overwritten, "wires")]),
         ("worker sets", "A: worker sets; under windows of places four sets sign nothing", [stalls("four sets", FIVE)]),
         ("worker sets", "A: worker sets; under windows of places a release does not fit t", [named(*FAMILIES[1][:2], (1, 2), None, lambda lead, run: any(not fits(lead, x) for x in [run, *filter(None, (released(lead, (6,)) for _ in range(2)))]))]),
         ("one list of turns", "A: one list of turns; under two builds nothing signs, with the engine on messages", [on_messages(stalls(kind, S, S[-2:])) for kind, S, _ in FAMILIES]),
         ("number of kappa", "A: the least b names a mask of kappa; under the first place a difference shows", [differences(*x) for x in FAMILIES]),
         ("number of kappa", "A: the same; on the affine plane the differences give the key and a forgery, for the first three dealt keys", [affine(n) for n in range(3)]),
         ("sd from the draws", "A: sd from the draws; on chosen bytes cells show, and a keeper scores with no gate", [cells_show, no_gate]),
         ("approved pair", "A: context and message of the approval; a forgery", [forged]),
         ("label in the key", "B: the label in the key; a false score passes", [false(*FAMILIES[0][:2], ("cipher",), (1, 3), 1, keys=divide)]),
         ("whole input", "B: the whole input in the key; under 24 bits in the counter block a false score passes", [collide]),
         ("counter", "B: a counter that does not wrap; under 8 bits differences in a direction show", [wraps]),
         ("weights", "C: weights are formed; a false score passes", [cancel("weight")]),
         ("ring of S", "C: the ring of S; under two builds a false score passes", [reading(2, second=(4,), bend=zero(2))]),
         ("f readers", "C: f from the row; with one reader a false score passes", [reading(2, bend=zero(2, count=1))]),
         ("own score, own summary", "C: the own score, with the own summary; a release outside the window", [handed("kept", True)]),
         ("whole proof", "C: a whole proof at a reader; a false score passes", [reading(3, bend=zero(3, (4, 5)))]),
         ("lengths", "C: lengths at a reader; a false score passes", [reading(3, how="long")]),
         ("path", "C: the path at a reader; directions picked after the toss pass", [aimed]),
         ("four values", "C: a reader forms the four values; a false score of one cheater passes", [false("stock", FIVE, R, (3,), 3, bend=zero(3, copy=True))]),
         ("scores in the view", "C: scores in the view; a release outside the window, beside one cheater and beside none",
          [lists("stock", FIVE, (3,), {1: 3, 2: 3, 3: 1}, {1: 3, 2: 3, 3: 1, 4: 1, 5: 1}, (1,)), lists("covering 10", SEVEN, (), after, after)]),
         ("whole summary in the view", "C: whole summaries in the view; a false score passes", [cancel("value")]))
IDLE = (("no empty block", "blocks that are not empty", [empty]),
        ("sizes in pid", "the sizes in pid on the engine of section 2, on messages", [on_messages(unequal)]),
        ("no form", "the form from kid, with readers named", [false("stock", FIVE, (), (2, 3), 3, bend=zero(3), form_=R)]),
        ("group in the key", "the group in the key", [false(*FAMILIES[0][:2], ("cipher",), (1, 3), 1, keys=borrow)]),
        ("own score", "the own score alone", [handed("kept"), handed("listed"), handed("kept", True)]),
        ("own summary", "the own summary alone", [reading(3, bend=offset), handed("kept", True)]))
HONEST = (*(honest(kind, S) for kind, S, _ in FAMILIES), honest("stock", FIVE), honest("covering 10", SEVEN), honest("covering 13", NINE, (), (8,) * 8),
          honest("four sets", FIVE, ("cipher",)), honest("stock", FIVE, R), honest("covering 10", SEVEN, R),
          honest(*FAMILIES[1][:2], ("cipher", "readers"), (3, 1, 4, 2, 6, 5, 7, 7)),
          bent(h=lambda x: bytes(64)), bent(coins=lambda x: [0] * 10), bent(values=lambda x: x[:3] + [0]),
          on_messages(honest("four sets", FIVE, (), (3, 1, 4, 2, 6, 5, 7, 7))))

if __name__ == "__main__":
    pick = lambda rows: [x for x in rows if not sys.argv[1:] or x[0] in sys.argv[1:]]
    controls(check, pick(TABLE), pick(IDLE), HONEST if not sys.argv[1:] else (), World)
    sys.exit(1 if bad else 0)
