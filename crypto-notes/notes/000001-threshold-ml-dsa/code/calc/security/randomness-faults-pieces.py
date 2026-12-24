#!/usr/bin/env python3
"""What a party's check of its own piece stops in Rime and Nilas, and what the faults that pass it give (security/randomness-faults.md).

Run: python3 randomness-faults-pieces.py      (about four minutes on four cores)
Parties run the reference programs on bytes, at the sizes of ML-DSA-65: Rime at 2 of 2 and 2 of 3 in suite 2 with fewer attempts, and Nilas at 2 of 3.
Party 2 is honest, and its fault strikes at each run of one step (two names joined by + are two faults). The coordinator and, unless a line says otherwise, party 1 are corrupt.
They know the fault and read messages and their own shares alone. Party 2 approves each session on the messages that a move names as approved.
'The key' is a forgery that the package cryptography accepts. The check is that of Table D in each proof, and 'again' is a check that forms the
commitment again from working memory. Table D of Nilas also ends a run after a few failed checks, and Table D of Rime counts none. Only part 3 plays
this stop. The long plays of part 3 on Rime steer on 16 offsets and take SHAKE256 for the keyed function F. Their moves read no secret of party 1.
"""
import math
from multiprocessing import Pool

from _faults_pieces import *

STOPPED = ("wrong sign", "dropped polynomial", "changed share", "changed nonce", "skipped nonce")
PASSING = ("narrow nonce", "replayed nonce", "build flips a sign", "skipped check + skipped nonce")
CHECKS, RUNS, SEEDS = ("", "kept", "again"), 10, 4


# Part 1. Which pieces leave.

def released(design, fault, check, more={}):
    g = group(design, 1, fault, check, **more)
    return sum(g.piece()[2] is not None for _ in range(RUNS))


# Part 2. What leaves. Each move runs with its fault and check, and again as a control.

def key_from(g, d, z):
    """z = d times the share of party 2. With the share of party 1 it must sign."""
    share = M.divide(z, d)
    return share is not None and forges(g.pk, M.centre(share + g.true(1)), g.rng)


def one_piece(design, seed, fault, check):
    g = group(design, seed, fault, check)
    return any(z is not None and key_from(g, c, z) for c, _, z in (g.piece() for _ in range(3)))


def two_pieces(design, seed, fault, check):
    """Two pieces of two sessions. In Rime they are of one attempt, and in Nilas the move turns the rotation of the nonce back."""
    g, seen = group(design, seed, fault, check), {}
    for _ in range(8):
        c, at, z = g.piece()
        if z is None:
            continue
        if design is Nilas:
            c, z, at = N.X(-at % 512, c), N.X(-at % 512, z), 0
        if at in seen and key_from(g, c - seen[at][0], z - seen[at][1]):
            return True
        seen[at] = c, z
    return False


def state_stays(design, seed, fault, check):
    """Two approved messages on one commitment."""
    g = group(design, seed, fault, check, idle=True)
    g.words.add(b"approved too")
    for _ in range(6):
        co = g.commit()
        c, k, z = g.piece(co)
        try:
            c2, _, z2 = g.piece(co, b"approved too", k)
        except core.Abort:
            continue
        if z is not None and z2 is not None and key_from(g, c - c2, z - z2):
            return True
    return False


def unapproved(design, seed, fault, check):
    g = group(design, seed, fault, check)
    for _ in range(8):
        try:
            sig = g.signature(b"not approved")
        except core.Abort:
            continue
        if sig and stock_verifies(g.pk, b"", b"not approved", sig):
            return True
    return False


def refused_leaves(design, seed, fault, check):
    """The judge reads the verdict that the accept test gave on each piece that left."""
    g = group(design, seed, fault, check, idle=True)
    for _ in range(10):
        g.piece()
    return not all(g.faulty.left)


def new_coins(design, seed, fault, check):
    """An attempt that the accept test has refused is tried again on one state, under a sum that differs in another attempt. This gives new coins."""
    g = group(design, seed, fault, check, idle=True)
    for _ in range(6):
        co, K = g.commit(), g.g.P.K
        bits = core.unpack(g.flags(co, b"approved")[2], 1)[:K]
        for k in [k for k, p in enumerate(co.picks) if p and not bits[k]][:1]:
            for _ in range(30):
                co.m[1].sw.reshape(K, -1)[(k + 1) % K] = g.rng.integers(0, 1024, 1536)
                try:
                    if g.piece(co, want=k)[2] is not None:
                        return True
                except core.Abort:
                    break
    return False


def overspent(design, seed, fault, check):
    """On a budget of 3,000 units. The judge adds the charges of the pieces that left."""
    g = group(design, seed, fault, check, budget=3000)
    for _ in range(60):
        g.piece()
    return int(sum(g.faulty.left).max()) > 3000 << 32


def halves(design, seed, fault, check):
    """2 of 3, where both signers are honest and run the check. Party 3 lacks the piece that they split. Halves in the sum of their responses show it modulo 2."""
    g = group(design, seed, fault, check.split(",")[0], N_=3)
    g.p[1].masks_read_c = g.p[2].masks_read_c = "," in check
    hidden, strings = g.shares[1].pieces[3,][:1280].reshape(5, 256), lambda picks: [p and p.ctilde for p in picks]
    for _ in range(20):
        co = g.commit()
        flags = g.flags(co, b"approved")
        theirs = [steer(fault if fault.startswith("build") else "")(g.g, co.mu, w) for w in core.opened(g.g.P, co.total, [m.pad for m in co.m.values()])]
        if strings(theirs) == strings(co.picks) and (asks := co.respond_requests(flags)):      # It takes a session in which both builds pick alike.
            try:
                z = M.centre(2 * sum(core.unpack(g.p[i].respond(b)[:3680], 23) for i, b in asks.items()).reshape(5, 256)) % 2
            except core.Abort:
                continue
            c = co.picks[int(np.argmax(co.wanted))].c
            inverse = c % 2
            for _ in range(7):      # c^255 is the inverse of c modulo 2.
                inverse = M.zmul(M.zmul(inverse, inverse), c) % 2
            return any((x % 2 == hidden % 2).all() for x in (N.X(-int(np.flatnonzero(c)[0]) % 512, z), M.zmul(inverse, z)))
    return False


def signs(design, seed, fault, check):
    """Honest signers at 2 of 3 whose masks read c."""
    g = group(design, seed, fault, "kept", N_=3)
    g.p[1].masks_read_c = g.p[2].masks_read_c = True
    return any(sig and stock_verifies(g.pk, b"", b"approved", sig) for sig in (g.signature(b"approved") for _ in range(6)))


BOTH = (Rime, Nilas)
MOVES = (  # move, designs, gain, the fault and check under which it is played, and those of the controls
    (one_piece, BOTH, "the key from one piece", ("skipped nonce", ""), [("skipped nonce", "kept"), ("", "")]),
    (one_piece, BOTH, "the key from one piece", ("wiped nonce", "again"), [("wiped nonce", "kept"), ("", "again")]),
    (one_piece, BOTH, "the key from one piece", ("skipped check + skipped nonce", "kept"), [("skipped check", "kept")]),
    (two_pieces, BOTH, "the key from two pieces", ("replayed nonce", "kept"), [("", "kept")]),
    (state_stays, (Rime,), "the key from two pieces", ("no erasure + no test of the step", "kept"), [("no erasure", "kept"), ("no test of the step", "kept")]),
    (unapproved, (Rime,), "a signature with no approval of party 2", ("approval", "kept"), [("", "kept")]),
    (refused_leaves, (Rime,), "a piece that the accept test refused", ("accept test", "kept"), [("", "kept")]),
    (new_coins, (Rime,), "the same, on new coins", ("no test of the step", "kept"), [("no erasure", "kept"), ("", "kept")]),
    (overspent, (Nilas,), "pieces beyond the budget", ("ledger", "kept"), [("", "kept")]),
    (halves, (Rime,), "the hidden piece modulo 2, beside an honest signer", ("build drops a term", "kept"),
     [("build drops a term", "kept, masks"), ("build flips a sign", "kept"), ("", "kept")]),
    (halves, (Rime,), "the same", ("wrong weight", "shared"), [("wrong weight", "kept")]),
    (signs, (Rime,), "a signature on the approved message", ("", "kept, masks"), []),
)


# Part 3. Verdicts add up.

def reduced(rows, x):
    while x > 1 and x.bit_length() in rows:
        x ^= rows[x.bit_length()]
    return x


def solved(rows, free):
    """The solution modulo 2 of rows in echelon form, with the value 1 at each place of free. The lowest bit of a row is its right side."""
    found = sum(1 << top - 2 for top in free)
    for top in sorted(rows):
        found |= ((rows[top] & 1) ^ bin(rows[top] >> 1 & found).count("1") % 2) << top - 2
    return found


def low_bit(design, seed, fault, stop):
    """A release says that the bit was 0, and a refusal that it was 1. It gives the counts at which the polynomial is fixed, and whether it is the true one."""
    g = long_group(design, seed, seed, fault, stop)
    number = lambda v: int("".join(map(str, v % 2)), 2)
    true, kept, every, out, left = number(g.true(2)[0]), {}, {}, {}, 0
    for tries in range(1, 701):
        try:
            c, _, z = g.piece()
        except (core.Abort, N.Abort):      # Party 2 commits no more.
            break
        left += z is not None
        for rows, counts in ((kept, z is not None), (every, True)):
            if counts and (x := reduced(rows, 2 * number(row(c)) + (z is None))) > 1:
                rows[x.bit_length()] = x
        if len(kept) == 255 and "kept" not in out:
            out["kept"] = left, tries, solved(kept, set(range(2, 258)) - set(kept)) == true
        if len(every) == 256 and "every" not in out:
            out["every"] = tries, solved(every, ()) == true
        if len(out) == 2:
            break
    return out.get("kept"), out.get("every"), len(every)


if __name__ == "__main__":
    bad = []

    def expect(holds, text):
        print(text if holds else "UNEXPECTED " + text, flush=True)
        bad.extend([] if holds else [text])

    with Pool(4, maxtasksperchild=1) as pool:
        print("Part 1. Pieces that leave, of %d, with Rime at 2 of 2. Columns: no check, the check, again. A replay starts at the second piece." % RUNS)
        faults = ("",) + STOPPED + PASSING
        got = iter(pool.map(call, [(released, d, f, k) for f in faults for d in BOTH for k in CHECKS], 3))
        for f in faults:
            a = {(d, k): next(got) for d in BOTH for k in CHECKS}
            holds = all(a[d, ""] == RUNS and a[d, "kept"] == RUNS * (f not in STOPPED) and a[d, "again"] == RUNS * (f not in STOPPED or f == "changed nonce") for d in BOTH)
            expect(holds, "%-30s | Rime %2d %2d %2d | Nilas %2d %2d %2d" % (f or "no fault", *a.values()))
        a = pool.map(call, [(released, Rime, "wrong weight", k, {"N_": 3}) for k in ("kept", "shared")] + [(released, Nilas, "shared rotation", "kept")], 1)
        expect(a == [0, RUNS, RUNS], "a wrong weight in Rime at 2 of 3: %d under the check, and %d if the check reads the weights of the product; a wrong rotation in Nilas, which the check reads too: %d" % tuple(a))

        print("Part 2. Seeds on which the move works, of %d." % SEEDS)
        jobs = [(m, d, s, *c) for m, ds, _, event, controls in MOVES for d in ds for c in (event, *controls) for s in range(SEEDS)]
        got = iter(pool.map(call, jobs, SEEDS))
        for m, ds, gain, event, controls in MOVES:
            for d in ds:
                n = [sum(next(got) for _ in range(SEEDS)) for _ in (event, *controls)]
                say = lambda c: "%s, %s" % (c[0] or "no fault", {"": "no check", "kept": "the check", "again": "again", "kept, masks": "the check and masks that read c", "shared": "a check on the weights of the product"}[c[1]])
                expect(n[0] == SEEDS and not any(n[1:]), "%s | %s | %s: %d" % (d.name, gain, say(event), n[0]) + " | controls: " * bool(controls) + "; ".join("%s: %d" % (say(c), k) for c, k in zip(controls, n[1:])))

        print("Part 3. The low bit of the first coefficient of c s1 is stuck at 0, under the check. A try is one request for a piece.")
        cases = {Rime: (("low bit", "", 3), ("low bit", "in memory", 1), ("low bit", "kept", 3), ("", "", 1)), Nilas: (("low bit", "", 3), ("low bit", "kept", 3), ("", "", 1))}
        jobs = [(low_bit, d, s, f, stop) for d in BOTH for f, stop, seeds in cases[d] for s in range(seeds)]
        for (_, d, s, f, stop), (kept, every, rank) in zip(jobs, pool.map(call, jobs, 1)):
            rule = {(Rime, ""): "Table D", (Rime, "in memory"): "a count of failures that ends with the process", (Nilas, ""): "the stop of Table D dropped",
                    (Rime, "kept"): "control, a stop after %d failures" % STOP, (Nilas, "kept"): "control, Table D with its stop after %d failures" % STOP}[d, stop]
            if f and stop != "kept":
                expect(kept[2] and every[1], "%s, %s, seed %d: the first polynomial modulo 2 from %d releases in %d tries, or from the verdicts of %d tries" % (d.name, rule, s, *kept[:2], every[0]))
            elif f:
                expect(not kept and not every, "%s, %s, seed %d: %d of 256 equations" % (d.name, rule, s, rank))
            else:
                expect(not kept[2] and not every[1], "%s, control with no fault: all pieces leave, and the same move gives a false polynomial" % d.name)

    print("Part 4. The bound on the solution of MSIS, honest failures and sizes.")
    print("Nilas: twice the largest bound of TestResponse is %d" % max(2 * max(r.zsup, r.esup) for r in N.ROWS))
    for T, n in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)):
        P = suites.params(suites.suite_of(2), T, n)
        print("Rime, %d of %d: L = %d, 2 L B = %.2f million at six deviations and %.2f at ten; q / 2 = %.2f" % (T, n, P.L, *(2 * P.L * k * math.sqrt(32 * P.places[0].V) / 1e6 for k in (6, 10)), q / 2e6))
    for k in (6, 10):
        print("a response of 1,280 normal values passes %d deviations with chance 2^%.1f" % (k, math.log2(1280 * math.erfc(k / math.sqrt(2)))))
    rng, row = np.random.default_rng(0), N.ROWS[0]
    peaks = [int(sum(N.Charge(N.SampleInBall(rng.bytes(48))) for _ in range(row.L)).max() >> 32) for _ in range(4)]
    print("Nilas with no ledger, first row: the cap of %d nonces still holds, and their charges peak at %d to %d units, beside the budget of %d" % (row.L, min(peaks), max(peaks), row.B))
    print("a kept commitment takes %d bytes" % (1536 * 23 // 8))
    sys.exit(1 if bad else 0)
