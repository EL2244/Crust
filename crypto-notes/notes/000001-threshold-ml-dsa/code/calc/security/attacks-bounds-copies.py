"""Copying the coalition at 17 of 25, and a skipped hash query (ideas/walls/walls.md, with the notes on leaks, short shares and handover).

Run: python3 attacks-bounds-copies.py   (about a minute)

1. A signer of FROST's shape with a cap. The key lies in Shamir shares modulo q, and t is public in full. A process opens w_h = A y_h + y'_h, answers
   z_h = y_h + c L_h s1_h with no test, and counts its answers in memory up to a cap. Sixteen corrupt parties sign beside one honest process. They add c times
   their weighted shares, and w_h - (A z - c t) is y'_h + c s2. With no second nonce one answer gives them the key, and gives the share
   to an onlooker, who solves A y_h = w_h. With a second nonce, nine worlds beside the nine honest parties pool their answers, and so do copies of one party from one
   backup. The caps sum to 1.5 times the count that rounding needs. Controls: one world, caps that sum to a sixth of the count, a count that no restore undoes.
   Last, the skipped hash query: the process takes c from the request, and the others give it the challenge of another message.
2. A resharing that ends beside f late newcomers, under three rules: the shares of silent parties are posted, the threshold is lowered, or a late share is
   rebuilt from f + 1 others. First the honest run, in which f others crash and the rest sign with the late ones. Then N - 2f corrupt parties run the code of
   the late ones on the board and their own messages. Controls: one party fewer, shares sealed under listed ML-KEM keys, old parties that wait for all.
3. A late party's own key on the committee's matrix, with mu from the caller. The holder of the difference of the keys converts its signature.
   Controls: a matrix of its own, and a signer that forms mu itself.

Ideal: dealers, links, and in part 2 the joint signer, which takes shares. The second nonce is narrower than at full size, and a line scales the count.
"""
from math import log2, sqrt

from cryptography.hazmat.primitives.asymmetric import mlkem
from scipy.special import erfcinv

from _bounds_plays import *

T, PARTIES, F = 17, 25, 8
count_for = lambda width: (2 * sqrt(2) * erfcinv(1 - 0.5 ** (1 / (K * N))) * width) ** 2 / TAU


def shamir(rng, secret, degree, points):
    poly = [secret % Q] + [rng.integers(0, Q, secret.shape) for _ in range(degree)]
    return {i: sum(a * pow(i, k, Q) % Q for k, a in enumerate(poly)) % Q for i in points}


def product(c, v):
    """c v modulo q, for a batch of challenges."""
    low, top = times(c, v & 4095), times(c, v >> 12)
    return (low + (top << 12)) % Q


# Part 1.
class Process:
    """One start of an honest party from its disk. The disk holds the share, and in one control the count."""

    def __init__(p, disk, rng):
        p.disk, p.rng, p.count = disk, rng, disk.get("count", [0])

    def commit(p, n):
        n = min(max(n, 0), p.disk["cap"] - p.count[0])
        p.count[0] += n
        p.y = np.rint(p.rng.normal(0, 124000 / sqrt(T), (n, L, N))).astype(np.int64)
        return (apply_many(p.disk["A"], p.y) + np.rint(p.rng.normal(0, p.disk["width"], (n, K, N))).astype(np.int64)) % Q

    def respond(p, messages, w1, weight, given=None):
        """It hashes the point itself, unless this rule is dropped and the request gives the challenge."""
        hashed = given if p.disk.get("no hash") else [challenge(message_hash(p.disk["pk"], m), x) for m, x in zip(messages, w1)]
        assert len(hashed) == len(p.y)
        return hashed, (p.y + product(np.array([x[1] for x in hashed]), weight * p.disk["share"] % Q)) % Q


def world(pk, t, own, h, process, sums, rng, swap=False):
    """The coalition signs beside one process until it refuses. Gives the number of valid signatures in a sample, and the sample's size."""
    A, t1, signers, valid, sample = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), [h, *own], 0, 0
    weights = lagrange(signers, 0)
    rest = sum(w * own[i] % Q for w, i in zip(weights[1:], own)) % Q
    while len(wh := process.commit(512)):
        y = np.rint(rng.normal(0, 124000 * sqrt(1 - 1 / T), (len(wh), L, N))).astype(np.int64)
        w1, messages = high(wh + apply_many(A, y)), [rng.bytes(16) for _ in wh]
        if swap:
            messages, shown = [b"never approved " + m for m in messages], messages
            hashed = [challenge(message_hash(pk, m), x) for m, x in zip(messages, w1)]
            zh = process.respond(shown, w1, weights[0], hashed)[1]
        else:
            hashed, zh = process.respond(messages, w1, weights[0])
        c = np.array([x[1] for x in hashed])
        whole = centre(zh + product(c, rest))
        sums.add(c, centre(wh - apply_many(A, whole) + product(c, t)))
        for j in range(len(c) if swap else min(4, len(c))):
            sig = finish(A, t1, w1[j], *hashed[j], whole[j] + y[j])
            valid, sample = valid + (bool(sig) and verify(pk, messages[j], sig)), sample + 1
    return valid, sample


def pooled(width, cap, parties, starts, lasting=False):
    rng = np.random.default_rng([width, cap, parties, starts])
    key, sums, seen = Key(rng), Sums(K), np.zeros(2, int)
    shares = shamir(rng, key.s1, T - 1, range(1, PARTIES + 1))
    own = {i: shares[i] for i in range(PARTIES - T + 2, PARTIES + 1)}
    for h in range(1, parties + 1):
        disk = dict(share=shares[h], cap=cap, A=key.A, pk=key.pk, width=width, **({"count": [0]} if lasting else {}))
        for _ in range(starts):
            seen += world(key.pk, key.t, own, h, Process(disk, rng), sums, rng)
    estimate = sums.least_squares()
    error = (estimate - key.s2).std() * sqrt(TAU * sums.count) / max(width, 1)
    return sums.count, error, forges(key.pk, key_from(key.pk, np.rint(estimate) - power2round(key.t)[1]), rng), seen


def part_one():
    print("1. Width of y'_h; cap; honest parties; starts of each; answers pooled; error over width / sqrt(49 answers); valid signatures in a sample; forgery")
    for name, width, part, parties, starts, lasting, event in (
            ("no second nonce", 0, None, 1, 1, False, True), ("control, a second nonce", 60, None, 1, 1, False, False),
            ("nine worlds", 60, 9, 9, 1, False, True), ("nine worlds", 120, 9, 9, 1, False, True), ("control, one world", 60, 9, 1, 1, False, False),
            ("control, caps that sum to a sixth of the count", 60, 81, 9, 1, False, False), ("copies from one backup", 60, 81, 1, 81, False, True),
            ("control, a count that no restore undoes", 60, 81, 1, 81, True, False)):
        cap = int(1.5 * count_for(width) / part) if part else 1
        count, error, won, seen = pooled(width, cap, parties, starts, lasting)
        check(f"{name}: {width}; {cap}; {parties}; {starts}; {count}; " + (f"{error:.2f}" if count > 50 else "-") + f"; {seen[0]} of {seen[1]}; {won}",
              won == event and (count < 50 or abs(error - 1) < 0.1 and seen[0] > 0.8 * seen[1]))
    check(f"scaled: at a width of 6,000 all of s2 rounds right with chance 1/2 after 2^{log2(count_for(6000)):.1f} answers, {count_for(6000) / 9e6:.1f} million"
          " from each of nine, under the proved 2^26", count_for(6000) < 2**26)
    check(f"an onlooker finds the share from one answer: {onlooker(0)}; control, a second nonce: {onlooker(60)}", onlooker(0) and not onlooker(60))
    dropped, kept = swapped(False), swapped(True)
    check(f"a process that takes c from the request: {dropped[0]} of {dropped[1]} answers sign a message that it never saw; control, it hashes the point: {kept[0]}",
          dropped[0] > 30 and kept[0] == 0)


def onlooker(width):
    """Whether one commitment and answer give the share to a reader that holds no secret."""
    rng = np.random.default_rng(10)
    key = Key(rng)
    share, weight = shamir(rng, key.s1, T - 1, [1])[1], lagrange(range(1, T + 1), 0)[0]
    process = Process({"share": share, "cap": 1, "A": key.A, "pk": key.pk, "width": width}, rng)
    wh = process.commit(1)
    ((_, c),), zh = process.respond([b"approved"], high(wh), weight)
    return bool((divide(zh[0] - preimage(key.A, wh[0], list(range(L))), c * weight) % Q == share).all())


def swapped(hashes):
    rng = np.random.default_rng(11)
    key = Key(rng)
    shares = shamir(rng, key.s1, T - 1, range(1, T + 1))
    disk = {"share": shares.pop(1), "cap": 40, "A": key.A, "pk": key.pk, "width": 2500, "no hash": not hashes}
    return world(key.pk, key.t, shares, 1, Process(disk, rng), Sums(K), rng, swap=True)


# Part 2.
class Newcomer:
    """The code of a new party. It starts empty, but for a listed decapsulation key under the rule sealed."""

    def __init__(p, i, rule, secret=None):
        p.i, p.rule, p.secret, p.share, p.column = i, rule, secret, None, None

    def wake(p, board, inbox):
        """Forms the share from private messages and posts. None if they do not suffice."""
        got = {m["dealer"]: m["value"] for m in inbox if m["kind"] == "deal"} | {d: v for (d, i), v in board["posted"].items() if i == p.i}
        if p.secret:
            for (d, i), (ct, v) in board["sealed"].items():
                if i == p.i:
                    got[d] = (v - pad(p.secret.decapsulate(ct))) % Q
        if set(got) == set(board["dealers"]):
            p.share = interpolate(list(got), list(got.values()), 0)
        columns = {m["dealer"]: m["value"] for m in inbox if m["kind"] == "column"}
        if set(columns) == set(board["dealers"]):
            p.column = {k: interpolate(list(columns), [v[k] for v in columns.values()], 0) for k in range(1, PARTIES + 1)}
        points = {m["sender"]: m["value"] for m in inbox if m["kind"] == "repair"}
        if p.share is None and len(points) > F:
            p.share = interpolate(list(points), list(points.values()), 0)

    def help(p, late):
        return [dict(kind="repair", sender=p.i, value=p.column[late])] if p.column else []


pad = lambda k: np.frombuffer(shake256(k, 4 * L * N), dtype=np.uint32).astype(np.int64).reshape(L, N) % Q


def reshare(rule, old, prompt, listed, rng):
    """T old parties deal to the parties that said hello. Gives the board and the private messages, or None if the old parties do not stop."""
    everyone, board, inbox = range(1, PARTIES + 1), dict(dealers=list(old), posted={}, sealed={}), {i: [] for i in prompt}
    if len(prompt) < (PARTIES if rule == "wait" else PARTIES - F):
        return None
    board["need"] = PARTIES - 2 * F if rule == "lowered" else T
    for d, value in old.items():
        sub = shamir(rng, value, board["need"] - 1, everyone)
        rows = {k: shamir(rng, sub[k], F, prompt) for k in everyone} if rule == "rebuilt" else None
        for i in everyone:
            if i in prompt:
                inbox[i].append(dict(kind="deal", dealer=d, value=sub[i]))
                if rows:
                    inbox[i].append(dict(kind="column", dealer=d, value={k: rows[k][i] for k in everyone}))
            elif rule == "posted":
                board["posted"][d, i] = sub[i]
            elif rule == "sealed":
                k, ct = listed[i].encapsulate()
                board["sealed"][d, i] = ct, (sub[i] + pad(k)) % Q
    return board, inbox


def sign(pk, board, awake, late, rng):
    """The parties that are awake help the late ones, and the joint signer takes the shares. True if the stock verifier accepts."""
    for p in late:
        p.wake(board, [m for x in awake for m in x.help(p.i)])
    shares = {p.i: p.share for p in awake + late if p.share is not None}
    some = list(shares)[:board["need"]]
    return len(shares), forges(pk, centre(interpolate(some, [shares[i] for i in some], 0)), rng)


def part_two():
    print("2. Rule; whether the old parties stop beside eight late ones; the honest run of nine with the eight late: shares, signature; corrupt parties with copies of the late: shares, forgery")
    late, rest = range(1, F + 1), range(F + 1, PARTIES + 1)
    for rule in ("posted", "lowered", "rebuilt", "sealed", "wait"):
        rng = np.random.default_rng(list(rule.encode()))
        key = Key(rng)
        old = shamir(rng, key.s1, T - 1, range(1, T + 1))
        secrets = {i: mlkem.MLKEM768PrivateKey.from_seed_bytes(rng.bytes(64)) for i in late}
        listed = {i: s.public_key() for i, s in secrets.items()}
        dealt = reshare(rule, old, rest, listed, rng)
        board, inbox = dealt or reshare(rule, old, [*late, *rest], listed, rng)  # old parties that wait stop only once the network lets all say hello
        prompt, true = [Newcomer(i, rule) for i in rest], [Newcomer(i, rule, secrets[i] if rule == "sealed" else None) for i in late]
        for p in prompt + true * (dealt is None):
            p.wake(board, inbox[p.i])
        honest = sign(key.pk, board, prompt[:PARTIES - 2 * F], true, rng)
        nine, eight = (sign(key.pk, board, prompt[:n], [Newcomer(i, rule) for i in late], rng) for n in (PARTIES - 2 * F, PARTIES - 2 * F - 1))
        control = rule in ("sealed", "wait")
        check(f"{'control, ' * control}{rule}; {dealt is not None}; {honest[0]}, {honest[1]}; nine: {nine[0]}, {nine[1]}; control, eight: {eight[0]}, {eight[1]}",
              honest[1] and nine[1] != control and not eight[1] and (dealt is None) == (rule == "wait"))


def part_three():
    print("3. Tokens converted into signatures under the committee's key, of 40")
    for name, shared, outside in (("one matrix, mu from the caller", True, True), ("control, a matrix of its own", False, True), ("control, the signer forms mu", True, False)):
        rng = np.random.default_rng(3)
        group, own, won = Key(rng), Key(rng), 0
        if shared:
            own.rho, own.A = group.rho, group.A
            own.t1, own.t0 = power2round(apply(own.A, own.s1) + own.s2)
            own.pk = own.rho + pack(own.t1, 10)
        difference = group.s1 - own.s1
        for j in range(40):
            text, token = b"text %d" % j, None
            mu = message_hash(group.pk if outside else own.pk, text)
            while token is None:
                token = stock_attempt(own, mu, rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)))
            ct, z, h = sig_decode(token)
            c = sample_in_ball(ct)
            w1 = use_hint(h, apply(own.A, z) - mul(c, own.t1 << D))
            sig = finish(group.A, group.t1, w1, ct, c, z + zmul(c, difference))
            won += bool(sig) and verify(group.pk, text, sig)
        check(f"{name}: {won}", won > 30 if shared and outside else won == 0)


if __name__ == "__main__":
    part_one()
    part_two()
    part_three()
    done()
