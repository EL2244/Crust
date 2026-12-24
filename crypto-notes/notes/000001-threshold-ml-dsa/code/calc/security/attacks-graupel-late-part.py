"""Graupel: a part of w that is chosen after an honest part has opened gives a chosen challenge, and sums of three responses can fit the verifier.

Run: python3 attacks-graupel-late-part.py   (about three minutes on four cores)
  1. On messages (_graupel.py at full size, 2 of 3, party 2 corrupt, so the gate of R1 hides nothing). After R1 the adversary
     knows w. It tries values for its part until the hash behind the challenge starts with a zero byte, and asks for the
     answer to that one. C6 and the first half of C9 each bar a choice that is made before w opens. Such a choice
     cannot tie challenges to the hash of a sum of w.
     With two honest signers and no gate, a later fall gives one of two challenges. There each attempt stands for a game.
  2. In the clear (_graupel_clear.py, with the true matrix and key). The relation c1 + c2 - c3 = c* is planted, since the
     search for it is far too long to run. If all three attempts pass, z1 + z2 - z3 answers c* at w1 + w2 - w3 plus an
     offset. The script counts how often it then meets the bounds on z and on the hints, with all steps of Verify but the
     hash, under the dither of one, three and 17 signers (corrupt signers need add none). The forger steers by the offset,
     and by a choice among eight planted relations on c* t0, which t gives. It can steer further.
So no forgery is played.
"""
from multiprocessing import Pool

from _graupel import *
from _graupel_clear import *
from numba import njit
from scipy.special import erfc

deal = Deal(2, 3, "late part")
TESTS = [rule for rule in RULES if rule[0] == "C" or rule == "order"]  # the corrupt party runs the steps and tests nothing


def chosen(drop, road):
    """True if the sum of the answers is y + c s1 for a challenge of the adversary's choice."""
    parties, co = {1: deal.party(1, drop=drop), 2: deal.party(2, drop=TESTS)}, Coordinator(deal.group)
    three = prepare(co, parties)[2]
    for j in range(7):
        listed = co.after_R1(each(parties, "R1", co.request([j], b"", b"m"), b"", b"m"))
        for n in range(10000):
            if road == "opener":
                op, shift = seed("late opener", 48, n), 0
            else:
                op, shift = listed[48:], uniform(G("late shift", n), W_MOD, 1536)
            w = open_w(co.bid, j, co.S, co.body[j] + shift, {1: listed[:48], 2: op})
            picked = pick(deal.pk, co.mu, w)
            if picked and picked[2][0] == 0:
                break
        if road == "sum":
            each(parties, "End", co.after_P3(three, lambda k, body: body + shift * (k == j)))
        co.picked = {j: picked}
        v = co.after_R2(each(parties, "R2", listed[:48] + op))
        true, sent = truth(deal, co, parties, v), each(parties, "R3", co.values(v))
        lock, z = co.sums(j, sent)
        if (co.unmask(j, z, decode(lock, 2)) == true[j][0]).all():
            return n + 1


def early(drop, own=""):
    """The coordinator lists commitments of its own in the reply to P3, with a sum that fixes four bits of the hash.
    With own set, party 1 finds its true commitments or openers at its place."""
    parties, co = {1: deal.party(1, drop=drop), 2: deal.party(2, drop=TESTS)}, Coordinator(deal.group)
    three = each(parties, "P3", co.relay(each(parties, "P2", co.relay(each(parties, "P1", co.task(1, [1, 2]))))))
    co.after_P3(three)
    co.request([0], b"", b"m")
    ops, bodies = {i: seed("early opener", 48, i) for i in (1, 2)}, []
    for j in range(7):
        tries = (uniform(G("early sum", j, n), W_MOD, 1536) for n in range(10000))
        bodies.append(next(b for b in tries if (r := pick(deal.pk, co.mu, open_w(co.bid, j, co.S, b, ops))) and r[2][0] < 16))
    cms = b"".join(G("commit-w", co.bid, j, i, ops[i]).read(64) for i in (1, 2) for j in range(7))
    cms = three[1][64:512] + cms[448:] if own == "commitments" else cms
    co.reply = cms + b"".join(pack(b, W_MOD) for b in bodies)
    each(parties, "End", co.reply)
    true = co.after_R1(each(parties, "R1", co.request(range(7), b"", b"m"), b"", b"m"))
    co.picked = {j: pick(deal.pk, co.mu, open_w(co.bid, j, co.S, bodies[j], ops)) for j in range(7)}
    v = co.after_R2(each(parties, "R2", (true[:336] if own == "openers" else ops[1] * 7) + ops[2] * 7))
    true, sent = truth(deal, co, parties, v), each(parties, "R3", co.values(v))
    return any((co.unmask(j, co.sums(j, sent)[1], decode(co.sums(j, sent)[0], 2)) == true[j][0]).all() for j in v)


for kind, drop, road in (("play", ["C9 opens"], "opener"), ("control", [], "opener"), ("play", ["order"], "sum"), ("control", [], "sum")):
    try:
        tries, stop = chosen(drop, road), ""
    except Refuse as refused:
        tries, stop = None, f" (stops at {refused})"
    move = "another opener at the corrupt place" if road == "opener" else "a second reply to P3 with another sum of bodies"
    report(kind, f"dropped {drop or 'nothing'}, {move}: the answer to a chosen challenge" + (f", found in {tries} tries" if tries else stop), tries)


for kind, drop, own in (("play", ["C6", "C9 own"], ""), ("control", ["C6"], ""), ("control", ["C6"], "openers"),
                        ("control", ["C9 own"], ""), ("control", ["C9 own"], "commitments")):
    try:
        got, stop = early(drop, own), ""
    except Refuse as refused:
        got, stop = None, f" (stops at {refused})"
    report(kind, f"dropped {drop}, " + (f"true {own} at the honest place" if own else "the coordinator's entries at both places")
           + f": the answer to a challenge chosen before w opens{stop}", got)


def split_views(drop, message):
    """Both signers are honest, and each gets R1 on its message. The adversary forms both challenges from what was sent. Then
    it corrupts one signer and runs it on the survivor's message. The judge plays both falls. Gives the attempts on which the
    two challenges differ and were both known before the fall, and the signatures on the one with the lower hash."""
    parties, co = {i: deal.party(i, drop=drop) for i in (1, 2)}, Coordinator(deal.group)
    prepare(co, parties)
    known = signed = 0
    for j in range(7):
        before, after = ({i: p.clone() for i, p in parties.items()} for _ in range(2))
        sent = {i: p.R1(co.request([j], b"", message[i]), b"", message[i]) for i, p in after.items()}
        early, true, signs = {}, {}, {}
        for i in (1, 2):
            co.request([j], b"", message[i])
            co.after_R1(sent, "gate" not in drop)
            early[i] = co.picked[j][2] if co.picked else None
        for keep in (1, 2):
            run = {keep: after[keep], 3 - keep: before[3 - keep]}  # the state of the fallen signer gives its values again
            request = co.request([j], b"", message[keep])
            listed = co.after_R1({keep: sent[keep], 3 - keep: run[3 - keep].R1(request, b"", message[keep])}, "gate" not in drop)
            v = co.after_R2(each(run, "R2", listed))
            last = each(run, "R3", co.values(v))
            true[keep], signs[keep] = co.picked[j][2] if v else None, bool(v) and bool(co.finish(j, last))
        if early == true and None not in true.values() and true[1] != true[2]:
            known, signed = known + 1, signed + signs[min(early, key=early.get)]
    return known, signed


for kind, drop, message in (("play", ["gate"], {1: b"one", 2: b"two"}), ("control", [], {1: b"one", 2: b"two"}), ("control", [], {1: b"one", 2: b"one"})):
    known, signed = split_views(drop, message)
    report(kind, f"dropped {drop or 'nothing'}, R1 on {len(set(message.values()))} message(s) and a fall: two challenges were known before the fall "
           f"on {known} of 7 attempts, and the kept one signs on {signed}", known)

s, gamma, a_hat = deal.secret["s"], np.array(deal.secret["Gamma"]), mldsa.expand_a(deal.pk[:32])
t1, picker = mldsa.pk_decode(deal.pk)[1], Picker(deal.pk[:32])
t0 = deal.t - t1 * 2**13


@njit(cache=True)
def least_crossings(w, r0, r1, chance):
    """The offset with the least expected number of hints."""
    best, at = 1e9, 0
    for hi in range(len(r1)):
        for lo in range(len(r0)):
            total = 0.0
            for t in range(len(w)):
                total += chance[(w[t] + r0[lo, t] + r1[hi, t] + 512) & 1023]
            best, at = (total, 512 * hi + lo) if total < best else (best, at)
    return at


def related(rng):
    """c1 = a + p, c2 = b + r, c3 = a + b and c* = p + r on disjoint places. The first three pass the filters."""
    while True:
        at, sign = rng.permutation(256), rng.choice([-1, 1], 256)
        a, p, b, r = (np.where(np.isin(np.arange(256), x), sign, 0) for x in np.split(at[:98], [25, 49, 73]))
        if all(passes_filters(np.flatnonzero(c), c[c != 0], np.empty(256, np.int64)) for c in (a + p, b + r, a + b)):
            return a + p, b + r, a + b, p + r


def fits(first, signers):
    """Draws three attempts and eight relations. Gives counts: draws, those whose attempts pass on the first relation, of
    these the ones where z fits, all fits, and all fits with the best offset; then, for the best offset and the relation
    whose c* t0 suits it best, those whose attempts pass, and of these the ones where all fits."""
    rng, source, count, pool = np.random.default_rng(first), generator(first), np.zeros(7, dtype=int), []
    unit, spread = W_MOD / q, np.sqrt(3 * (params.TUNED["dev_kx"][1]**2 + noise_of(signers)**2))
    crossing = lambda x, width: (erfc((x + 0.5) / width / 2**0.5) + erfc((1023.5 - x) / width / 2**0.5)) / 2
    chance = crossing(np.arange(1024), np.hypot(spread, 7 * 2**13 / 12**0.5) * unit)
    while count[1] < 150:
        if len(pool) < 3:
            pool = list(zip(*attempts(residues(source))))
        three, relations = [pool.pop() for _ in range(3)], [related(rng) for _ in range(8)]
        u = [block.u_of(x, s) for x, _, _ in three]
        passes = lambda cs: all(block.accepts((int(head) - 40 * int(c @ w) - int(block.e_of(c) @ gamma)) % P4, cell)
                                for (_, head, cell), c, w in zip(three, cs, u))
        count[0] += 1
        if not any(passes(r) for r in relations):
            continue
        y = [np.rint(6 * KAPPA2 * x[:5] + rng.normal(0, 7887.62 * signers**0.5, (5, 256))).astype(np.int64) for x, _, _ in three]
        y2 = [np.rint(KAPPA2 * x[5:] + rng.normal(0, noise_of(signers), (6, 256))).astype(np.int64) for x, _, _ in three]
        w = sum(sign * samplers.rd((times_a(a_hat, a) + b) % q).ravel() for a, b, sign in zip(y, y2, (1, 1, -1))) % W_MOD

        def verdict(star, k):
            """Whether z fits, and whether all fits. The three responses sum to y1 + y2 - y3 + c* s1."""
            moved = w if k is None else w + picker.R0[k % 512] + picker.R1[k // 512]
            z = y[0] + y[1] - y[2] + np.array([block.negmul(star, p) for p in s[:5]]) + (0 if k is None else samplers.offset(k))
            w1 = (((moved + 512) % W_MOD) // 1024).reshape(6, 256)
            near = (times_a(a_hat, z) - intt_q(ntt_q(star)[None] * ntt_q(t1 * 2**13) % q)) % q
            h, short = (mldsa.high_bits(near) != w1).astype(np.int64), np.abs(z).max() < mldsa.gamma1 - mldsa.beta
            return short, short and h.sum() <= 55 and (mldsa.use_hint(h, near) == w1).all()

        k = least_crossings(w, picker.R0, picker.R1, chance)
        if passes(relations[0]):
            count[1:5] += 1, *verdict(relations[0][3], None), verdict(relations[0][3], k)[1]
        low = (w + picker.R0[k % 512] + picker.R1[k // 512] + 512) % 1024
        hints = lambda r: crossing(low + unit * np.array([block.negmul(r[3], p) for p in t0]).ravel(), spread * unit).sum()
        best = min(relations, key=hints)
        if passes(best):
            count[5:] += 1, verdict(best[3], k)[1]
    return count


with Pool(4) as workers:
    for signers in (1, 3, 17):
        n = sum(workers.starmap(fits, [(n + 100 * signers, signers) for n in range(16)]))
        print(f"dither of {signers}: all three attempts pass in {n[1]} of {n[0]} draws. Of these, z fits in {n[2] / n[1]:.1%}, all fits in "
              f"{n[3] / n[1]:.1%}, and with the best of the 8,192 offsets in {n[4] / n[1]:.1%}. With the best of eight c* as well, {n[5]} pass, and all fits in {n[6] / n[5]:.1%}")
