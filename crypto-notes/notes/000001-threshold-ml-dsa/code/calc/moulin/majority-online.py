"""The four rounds of helped Moulin and the three rounds of majority Moulin, honest and under lies.

Run, from code/calc/moulin: python3 majority-online.py   (about seven minutes of processor time, on up to four processes)

The parties are those of _majority_rounds.py, whose head says what is real and what is ideal. A lie that names a dropped rule runs again
under all rules, on the same dealt values. A judge holds the dealer's values. A response opens if the adversary reads all 1,280
coefficients of the first part of y^ plus c s1. An attempt is rejected if b = 0 at the true v. A challenge is steered if it is not the
pick on the true commitment, and the lines on responses to such a challenge count the attempts with b = 1 on it.

The forgery without verdicts needs two equal challenges, at about the root of their number in hash calls. It runs in two forms. In the
first, the signers' hash is set on one input in place of the search, and the verifier is the stock one. In the second, SampleInBall
reads only k bits of its seed at signers and verifier, and the search is real. This verifier falls to about 2^k calls with no signer.
"""
import zlib
from math import comb, log2, pi, sqrt
from multiprocessing import Pool

from _majority_rounds import *

PASSES = 0.68  # the chance that a challenge passes the filter (rates.py)
printed, agree = [], [0]


def honest(adv, r, total):
    return adv.same(total)


def added(at, part, place, amount):
    """Adds to one value of the sum of round at, modulo P (part 0) or q (part 1)."""
    def move(adv, r, total):
        if r == at:
            total[part][:, place] = (total[part][:, place] + amount) % (P, Q)[part]
        return adv.same(total)
    return move


false_w = added(1, 1, 0, Q // 2)


def verdict_round(adv):
    return 3 if adv.batch.kind == "four" else 2


def false_w_and_zeros(adv, r, total):
    """A false commitment, and 0 for each sum of verdicts."""
    if r == verdict_round(adv):
        total[1][:] = 0
    return false_w(adv, r, total)


def one_false_verdict(adv, r, total):
    """True values, and a false sum at the place of the last signer."""
    return added(verdict_round(adv), 1, -1, 1)(adv, r, total)


def false_share(adv, r, total):
    """A corrupt signer adds 1 to the first value of its last message, and so to the sum."""
    return added(verdict_round(adv) + 1, 0, 0, 1)(adv, r, total)


def gap(adv, m, aim):
    """An honest signer i and a small gap t between two replies. The secrets enter the share of i with the factor L_i V(i), so the two
    replies act as one reply that lies L_i V(i) t under the first. The choice brings this shift near the aim. This needs f corrupt
    holders and a factor that is a fraction, as for the corrupt sets below. A whole factor leaves the shift small."""
    factor = lambda i: weight(adv.batch.signers, i, 0, m) * adv.point(lambda h: NONE, i, m)[0] % m
    _, i, t = min((abs(factor(i) * t % m - aim * m), i, t) for i in adv.honest for t in range(-16, 17))
    return i, t, factor(i) * t % m, weight(adv.batch.signers, i, 0, m) * t % m


def two_values(adv, r, total):
    """Two replies on v that admit the same cells and act as the true v. The corrupt points remove what the gap leaves in round 3."""
    i, t, shift, rest = gap(adv, P, 0.46)
    if r == 2:
        replies = added(2, 0, 0, shift)(adv, r, total)
        replies[i] = [(total[0] - t) % P, total[1]]
        return replies
    if r == 3:
        e = adv.views[0].left[0]
        known = adv.point(lambda h: h.once["mac"] if adv.batch.kind == "four" else h.each[e.a]["a"], i, P)[1]
        total[0] = (total[0] - mul(known, rest, P)) % P
    return adv.same(total)


def two_commitments(adv, r, total):
    """Two false replies on w^ that round alike and act as the true one in the check on w."""
    i, t, shift, rest = gap(adv, Q, 0.5)
    if r == 1:
        w = (total[1][0] + adv.batch.w_pub[adv.views[0].left[0].a] + shift) % Q
        adv.place = int(np.flatnonzero(rd(w) == rd((w - t) % Q))[0])
        replies = added(1, 1, adv.place, shift)(adv, r, total)
        replies[i] = added(1, 1, adv.place, -t)(adv, r, [x.copy() for x in total])[0]
        return replies
    if r == 2:
        unit = (np.arange(1536) == adv.place).astype(np.int64)
        total[1] = (total[1] - inner(adv.point(lambda h: h.once["mac_w"], i, Q)[1], unit, 8) * rest) % Q
    return adv.same(total)


def one_nonce_twice(adv, r, total):
    """The second entry gets a false commitment, and the masked checks of the first entry serve both."""
    if r == 1:
        total[1][1, 0] = (total[1][1, 0] + Q // 2) % Q
    if r in (2, 3):
        total[3 - r][1] = total[3 - r][0]
    return adv.same(total)


def collide(adv, r, total):
    """After round 1 the coordinator knows w. It seeks a message and high bits w1' that give one challenge, and replies so that Pick takes w1'."""
    if r != 1:
        return adv.same(total)
    public, view = adv.public, adv.views[0]
    w_pub = adv.batch.w_pub[view.left[0].a]
    w14 = rd((total[1][0] + w_pub) % Q)
    k = int(np.argmin(public.offsets.scores(w14)))
    high = pack((public.offsets.moved(w14, k) + 512) % 2**14 // 1024, 4)
    name, bits = lambda n: b"never approved %d" % n, lambda n: n.to_bytes(8, "little") + bytes(760)
    seed = lambda mu, w1: public.seed(hashlib.shake_256(mu + w1).digest(48))
    passes = lambda n: (public.challenge(public.mu(name(n)), k, w14).auto[1:] ** 2).sum() <= FILTER
    if public.cut is None:
        adv.calls, found, other = 0, next(n for n in range(99) if passes(n)), 1
        public.granted[view.mu + bits(other)] = seed(public.mu(name(found)), high)
    else:
        names, lists, n = {}, {}, 0
        while True:
            x, y = seed(public.mu(name(n)), high), seed(view.mu, bits(n))
            names[x], lists[y], n = n, n, n + 1
            hit = next((s for s in (x, y) if s in names and s in lists and passes(names[s])), None)
            if hit:
                break
        adv.calls, found, other = 2 * n, names[hit], lists[hit]
    adv.forged = name(found), public.challenge(public.mu(name(found)), k, w14)
    nibbles = np.frombuffer(bits(other), dtype=np.uint8).astype(np.int64)
    target = (1024 * np.stack([nibbles & 15, nibbles >> 4], 1).reshape(-1) - public.offsets.moved(np.zeros(1536, dtype=np.int64), 0)) % 2**14
    total[1][0] = ((target * Q + 2**13) // 2**14 - w_pub) % Q
    return adv.same(total)


def phases(truth, name, kind, t, corrupt, drop, runs, lists=([0], [1], [2], [3])):
    """Batches of four attempts. The honest signers approve one new message for each phase."""
    for n in range(runs // len(lists)):
        adv = prepare(truth, [zlib.crc32(repr((name, kind, t, corrupt, truth.public.cut)).encode()), n], kind, t, 4, corrupt, drop)
        for attempts in lists:
            message = b"approved %d %d" % (n, attempts[0])
            for signer in adv.honest.values():
                signer.approved.add(message)
            yield adv, attempts, message


def count(pairs):
    """Of the cases that a judge asks for, how many gave the gain."""
    pairs = [gain for asked, gain in pairs if asked]
    return sum(pairs), len(pairs)


def opened(which):
    def judge(truth, adv, attempts, message, move):
        for e, _, z in adv.run(attempts, message, move):
            b, steered = truth.b(e.a, e.pick), truth.steered(e.a, message, e.pick)
            same = int((z == truth.z(e.a, e.pick)).sum())
            agree.append(same % 1280)
            yield {"rejected": not b, "steered": b and steered, "accepted": b, "any": True}[which], same == 1280
    return judge


def small(bit):
    """After a steered challenge, the adversary takes b for 1 if the last sum lies under T q."""
    def judge(truth, adv, attempts, message, move):
        for e, sums, _ in adv.run(attempts, message, move):
            yield truth.steered(e.a, message, e.pick) and truth.b(e.a, e.pick) == bit, sums.max() < len(adv.batch.signers) * Q
    return judge


def signed(truth, adv, attempts, message, move):
    for e, _, z in adv.run(attempts, message, move):
        parts = adv.public.assemble(z, e.pick, adv.batch.y_pub[e.a])
        stock = parts is not None and adv.public.stock_verifies(message, parts)
        assert parts is None or all(adv.public.stock_verifies(x, parts) == adv.public.verifies(x, parts) for x in (message, b"another"))
        yield True, stock


def passes_cut(ending):
    """The verifier with the cut, on an honest signature and its message with an ending added."""
    def judge(truth, adv, attempts, message, move):
        for e, _, z in adv.run(attempts, message, move):
            parts = adv.public.assemble(z, e.pick, adv.batch.y_pub[e.a])
            yield True, parts is not None and adv.public.verifies(message + ending, parts)
    return judge


def shifted(truth, adv, attempts, message, move):
    for e, _, z in adv.run(attempts, message, move):
        yield truth.b(e.a, e.pick), np.array_equal((z - truth.z(e.a, e.pick)) % Q, np.arange(1280) == 0)


def spoiled(truth, adv, attempts, message, move):
    """On attempts that sign once the known shift is removed: the shifted response through Assemble, and under the hints of the true one."""
    for e, _, z in adv.run(attempts, message, move):
        shift, y_pub = (np.arange(1280) == 0).astype(np.int64), adv.batch.y_pub[e.a]
        true = adv.public.assemble(z - shift, e.pick, y_pub)
        if true is not None and adv.public.stock_verifies(message, true):
            forms = adv.public.assemble(z, e.pick, y_pub), (true[0], true[1] + shift, true[2])
            yield True, any(x is not None and adv.public.stock_verifies(message, x) for x in forms)


def statistic(truth, adv, attempts, message, move):
    for e, _, _ in adv.run(attempts, message, move):
        yield truth.steered(e.a, message, e.pick), adv.sums[1][0][0, 0] == truth.v(e.a, e.pick)


def difference(truth, adv, attempts, message, move):
    """The first values modulo q of rounds 1 and 2 from one honest signer, less its pads with corrupt signers, against its shares."""
    adv.run(attempts, message, move)
    i = min(adv.honest)
    bare = [(adv.heard[r][i][1][0, :8] + sum(pad(c, {i: adv.contexts[r][i]}, h.keys, Q, 8) for c, h in adv.own.items() if c in adv.batch.signers))
            for r in (0, 1)]
    plain = adv.honest[i].plain
    yield True, not ((bare[0] - bare[1] - plain[0][1][0, :8] + plain[1][1][0, :8]) % Q).any()


def key_found(truth, adv, attempts, message, move):
    """Both entries carry one cover, so the two last sums differ by (c - c') s1 and multiples of q, whatever b is."""
    try:
        (e, x, _), (e2, x2, _) = adv.run(attempts, message, move)
    except Refused:
        yield True, False
        return
    guess = np.linalg.solve(rotations(e.pick.c - e2.pick.c), centre(centre(x - x2, P), Q).reshape(5, 256).T)
    yield True, np.array_equal(np.rint(guess).T.reshape(-1), truth.s[:1280])


def forged(calls):
    def judge(truth, adv, attempts, message, move):
        for e, _, z in adv.run(attempts, message, move):
            name, pick = adv.forged
            calls.append(adv.calls)
            parts = adv.public.assemble(z, pick, adv.batch.y_pub[e.a])
            verifier = adv.public.verifies if adv.public.cut else adv.public.stock_verifies
            new = all(name not in signer.approved for signer in adv.honest.values())
            yield True, parts is not None and new and verifier(name, parts)
    return judge


def line(text, setting, move, judge, *forms, seed=None, **how):
    """One lie under each form, which is a dropped rule (None for all rules) and the range that the share of gains must meet."""
    truth, kind, t, corrupt, runs = setting
    out = []
    for drop, low, high in forms:
        gains, cases = count(x for adv, *rest in phases(truth, seed or text, kind, t, corrupt, drop, runs, **how) for x in judge(truth, adv, *rest, move))
        good = cases > 0 and low <= gains / cases <= high
        out.append(f"{'all rules' if drop is None else drop if drop == 'nested mask' else 'no ' + drop} {gains} of {cases}" + ("" if good else " UNEXPECTED"))
    printed.append(f"  {text}: " + ", ".join(out))


NEVER, ALWAYS = (None, 0, 0), (None, 1, 1)
often = lambda drop, low=1: (drop, low, 1)
half = lambda drop: (drop, 0.35, 0.8)


def shared_lines(setting):
    line("honest, the stock verifier accepts", setting, honest, signed, half(None), seed="honest")
    line("honest, accepted responses open", setting, honest, opened("accepted"), ALWAYS, seed="honest")
    line("honest, rejected responses open", setting, honest, opened("rejected"), NEVER, seed="honest")
    line("report v - 1, rejected responses open", setting, added(2, 0, 0, -1), opened("rejected"), often("Z"), NEVER)
    line("report v + P/2, rejected responses open", setting, added(2, 0, 0, P // 2), opened("rejected"), often("check on v", 0.8), NEVER, seed="half")
    line("report v + P/2, accepted responses open", setting, added(2, 0, 0, P // 2), opened("accepted"), NEVER, seed="half")
    line("false w, responses open on a steered challenge", setting, false_w, opened("steered"), often("verdict"), NEVER)
    line("false w and zero sums of verdicts, the same", setting, false_w_and_zeros, opened("steered"), often("kept share"), NEVER)
    line("false w, v opens on the steered challenge", setting, false_w, statistic, ALWAYS)
    line("false check on w alone, responses open", setting, added(2, 1, 0, 1) if setting[1] == "four" else added(1, 1, 1536, 1), opened("any"), NEVER)
    line("one false sum of verdicts alone, responses open", setting, one_false_verdict, opened("any"), NEVER)
    if set(setting[3]) & set(range(1, setting[2] + 1)):
        line("false share of z, the response moves by it", setting, false_share, shifted, ALWAYS, seed="share")
        line("false share of z, the stock verifier still accepts", setting, false_share, spoiled, NEVER, seed="share")


def who(corrupt):
    return "the coordinator" + (" alone" if not corrupt else (" and party " if len(corrupt) == 1 else " and parties ") + ", ".join(map(str, corrupt)))


def helped(f, n, t, corrupt, runs):
    setting = Truth([4, n], f, n), "four", t, corrupt, runs
    printed.append(f"helped Moulin, {t} of {n}, f = {f}, signers 1 to {t}, against {who(corrupt)}")
    shared_lines(setting)
    line("honest under the nested mask, the stock verifier accepts", setting, honest, signed, half("nested mask"), seed="honest")
    line("false w, responses open under the nested mask", setting, false_w, opened("steered"), ("nested mask", 0, 0), seed="nested")
    line("false w, the last sum is small at b = 1", setting, false_w, small(1), often("nested mask"), NEVER, seed="nested")
    line("false w, the last sum is small at b = 0", setting, false_w, small(0), ("nested mask", 0, 0), NEVER, seed="nested")
    line("one attempt named twice, s1 is found", setting, one_nonce_twice, key_found, often("rising list"), NEVER, lists=([0, 0], [1, 1], [2, 2], [3, 3]))
    line("the same replies on two attempts, s1 is found", setting, one_nonce_twice, key_found, ("rising list", 0, 0), lists=([0, 1], [2, 3]))
    line("two equal challenges granted, a forgery passes the stock verifier", setting, collide, forged([]), half("verdict"), NEVER)


def helped_views(f, n, t, corrupt, runs):
    setting = Truth([4, n], f, n), "four", t, corrupt, runs
    printed.append(f"the same committee against {who(corrupt)} (f holders, a helper among them)")
    line("two messages of one signer differ as its shares do", setting, honest, difference, often("new contexts"), ("replies in contexts", 0, 0), NEVER)
    both = lambda low: (often("new contexts", low), often("replies in contexts", low), NEVER)
    line("two replies on v, rejected responses open", setting, two_values, opened("rejected"), *both(0.8))
    line("two replies on w, responses open on a steered challenge", setting, two_commitments, opened("steered"), *both(1))


def search(k):
    setting, calls = (Truth([5, k], 1, 3, k), "four", 2, [1], 40), []
    printed.append(f"helped Moulin, 2 of 3, against {who([1])}, on challenges from k = {k} bits")
    line("honest, the verifier with the cut accepts", setting, honest, passes_cut(b""), half(None), seed="honest")
    line("honest, it accepts for another message", setting, honest, passes_cut(b"!"), NEVER, seed="honest")
    line("two equal challenges found, a forgery passes it", setting, collide, forged(calls), half("verdict"), NEVER)
    mean, rule = sum(calls[:40]) / 40, sqrt(pi * 2**k / PASSES)
    printed.append(f"  mean calls of the challenge hash for one pair 2^{log2(mean):.1f}, by the rule sqrt(pi 2^k / {PASSES}) 2^{log2(rule):.1f}"
                   + ("" if 0.75 < mean / rule < 1.25 else " UNEXPECTED"))


def scaled():
    size = log2(comb(256, 49)) + 49
    printed.append(f"scaled by this rule to all 2^{size:.1f} challenges: 2^{log2(sqrt(pi / PASSES)) + size / 2:.1f} calls for one pair")


def three(f, runs):
    corrupt = list(range(2, 2 * f + 1, 2))
    setting = Truth([3, f], f, 2 * f + 1), "three", 2 * f + 1, corrupt, runs
    printed.append(f"majority Moulin in three rounds, {2 * f + 1} signers, f = {f}, against {who(corrupt)}")
    shared_lines(setting)
    line("two replies on v, rejected responses open", setting, two_values, opened("rejected"), often("replies in contexts", 0.8), NEVER)


def block(job):
    printed.clear()
    job[0](*job[1:])
    return list(printed), max(agree)


if __name__ == "__main__":
    jobs = [(helped, 1, 3, 2, [], 40), (helped_views, 1, 3, 2, [3], 40), (helped, 2, 5, 3, [1, 2], 40), (helped_views, 2, 5, 3, [1, 4], 40),
            (helped, 4, 9, 5, [1, 2, 3, 4], 24), (helped_views, 4, 9, 5, [1, 2, 4, 6], 24), (search, 16), (search, 24), (search, 32), (scaled,),
            (three, 1, 40), (three, 2, 40), (three, 8, 16)]
    with Pool(4) as pool:
        done = pool.map(block, jobs, chunksize=1)
    lines, most = [x for part, _ in done for x in part], max(x for _, x in done)
    print("\n".join(lines))
    print(f"where a response does not open, at most {most} of its 1,280 coefficients agree with the adversary's reading")
    if most > 3 or any("UNEXPECTED" in x for x in lines):
        raise SystemExit("unexpected result(s)")
    print("all results are as expected")
