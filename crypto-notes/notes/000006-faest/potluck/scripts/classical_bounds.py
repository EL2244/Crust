#!/usr/bin/env python3
"""Recomputes the classical figures of the paper: tab:rom, the example after thm:e2e and those in the text.

It also checks the numerical side conditions of Appendices A and B, apart from the bound on the
fraction of admissible challenges, which is proved in Lean. The figures give each assumption the
value of the best generic attack that we know (app:generic), so they are heuristic.
"""
from fractions import Fraction
from math import comb, e as EULER, expm1, factorial, floor, log2
from runpy import run_path

from common import LEVELS, LOG_SESSIONS, POTLUCK, SETS, blocks, check_row, committee_streams, lean_blocks, marked_keys, sponge_collisions


def two(exponent):
    return Fraction(2) ** exponent


ETA = two(-10)


def coefficient(s):
    """After T hash and cipher calls, the bound of thm:rom is at most this times T / 2^lambda."""
    return 28 if s.even_mansour else 44


def check_side_conditions(s):
    """Returns the quantities that the conditions compare."""
    lam, tau = s.lam, s.tau

    # The ranges of the parameters (app:scheme).
    assert 11 <= tau <= 33 and min(s.depths) >= 7 and 6 <= s.w_grind <= 12
    assert s.leaves < 2**16 and s.n_mult <= 704 and lam <= s.ell <= 2208 and s.constraints <= 2537
    assert s.ell + 6 <= 2**12 and s.constraints**2 <= 2**26 and 2 ** min(s.depths) > tau
    assert s.ell % 8 == 0 and s.n_mult % 8 == 0
    assert blocks(2 * lam) + max(blocks(s.stream_bits), blocks(10 * s.w_grind)) <= 32 and blocks(4 * lam) <= 32
    assert 32 * s.nu < 2**14 and log2(s.nu) < 8.5 and s.n_mult + tau + 8 < 2**10

    # The probability of a bad answer per query in the extraction lemma, in units of 2^-lambda.
    c_ext, c = (Fraction(701, 100), 8) if s.even_mansour else (Fraction(33, 2), 17)
    ambiguous = 0 if s.even_mansour else Fraction(tau, 2)
    out_of_order = Fraction(tau + 1, 8)
    first = two(3 * s.n_delta - 3 * lam) * (1 + two(-4))
    second = 1 + two(-38)
    cells = tau * two(-3 * s.w_grind)
    assert out_of_order < 5 and first < 1 and second < 2 and cells < Fraction(1, 100)
    assert max(out_of_order + first, out_of_order + second, 7 + cells, ambiguous) <= c_ext <= c - two(-10)

    # The rare events of the reduction. Their sum is convex in n, so the end points suffice.
    unbalanced = two(2 * lam + 128) / factorial(lam + 1)
    assert unbalanced < two(-2 * lam)
    q = 2 ** (lam - 3)
    rare = {
        n: n * (two(-4096) + q * two(-2 * lam) + q * two(-6 * lam)) + unbalanced + n**2 * s.n_mult * two(-120 - lam) + n**7 * two(-720)
        for n in (0, 1, 2**64)
    }
    assert all(total < (n + 1) * two(-lam) for n, total in rare.items())

    # What one call adds to the bound, in units of 2^-lambda. For a cipher call, the tree gives 4.02,
    # plus 0.01 for its term in the number of sessions. One-wayness gives 7/3. Almost-injectivity gives 1,
    # plus 1 for its term in the number of leaves. Second preimages give 1.
    per_cipher_call = Fraction(403, 100) + (1 + ETA) * (Fraction(7, 3) + 2 + 1)
    per_hash_call = (1 + ETA) * ((9 if s.even_mansour else 25) + 8 * Fraction(7, 3))
    assert per_cipher_call < 10 and per_hash_call <= coefficient(s)
    # Calls divided as the forger runs: every term at T calls, and 8 T keys for one-wayness.
    any_split = Fraction(403, 100) + (1 + ETA) * ((9 + 2 if s.even_mansour else 25) + 1 + 8 * Fraction(7, 3))
    assert coefficient(s) < any_split <= (35 if s.even_mansour else 49) and log2(49 / 44) < 0.2
    # The same for EM with the ideal-cipher bound for one-wayness, at 8 T keys for T = 2^lambda / 44.
    a = Fraction(8, 44)
    rates = Fraction(5, 3) / (1 - a), 1 / (Fraction(3, 4) - 2 * a)
    rate = min(rates) + 1 / (1 - a)
    assert (1 + ETA) * (9 + 8 * rate) < 44 and per_cipher_call + rate < 44
    assert Fraction(403, 100) + (1 + ETA) * (9 + 2 + 1 + 8 * rate) < 44
    return c_ext, c, ambiguous, out_of_order, first, second, cells, *rare.values(), per_cipher_call, per_hash_call, any_split, *rates, rate


def log_signer_calls(s):
    """log2 of the calls that tab:rom counts for one signature."""
    return log2(2**10 + s.tree_calls + blocks(10 * s.w_grind))


def single_key_coefficient(s, sessions):
    """The coefficient of T / 2^lambda if the tree's term comes from single-key security."""
    return coefficient(s) + s.nu * sessions * (1 + two(-45))


def bits_of_security(s):
    """The columns of tab:rom for one set. Zero means that the signer's own work exceeds the bound."""
    log_work = log_signer_calls(s)
    row = [s.lam - log2(coefficient(s))]
    assert row[0] > 64 + log_work
    for e in LOG_SESSIONS:
        bits = s.lam - log2(single_key_coefficient(s, 2**e))
        row.append(bits if bits > e + log_work else 0)
    return row


def end_to_end(signer_coefficient=28):
    """The example after thm:e2e: EM-128f, 2^32 presignatures, 2^64 requests and 2^80 calls."""
    calls, sessions, requests, eta, n = map(two, (80, 32, 64, -11, 128))
    signer = signer_coefficient * calls / n
    streams = (Fraction(201, 100) * calls + 1) / n
    prf = (calls + 3 * sessions) * (3 * sessions + 3) / two(256)
    rest = 173 * (sessions + 1) / n + sponge_collisions(calls, 256, 256) + prf
    return {
        "single signer": signer,
        "streams": streams,
        "requests": requests / n,
        "the rest": rest,
        "total": streams + (1 + eta) * (signer + requests / n + rest),
        "key search, for comparison": Fraction(7, 3) * calls / n,
    }


def guesses(t, n):
    """The factor of cor:guess."""
    return sum(comb(n, f) for f in range(t))


def extensions_of_the_example():
    """The example with calls divided at run time, under prop:round2, under one adaptive guess per sharing (app:reshare),
    and for larger committees."""
    terms = end_to_end()
    sharings = next(m for m in range(1, 100) if 4**m * terms["total"] > 1)
    # cor:e2e-shamir with cor:guess. The terms left out are below 2^-63 for each guess.
    adaptive = [guesses(t, n) * (terms["single signer"] + rate * two(80 - 128)) for t, n, rate in ((3, 5, 2.01), (11, 21, 2.2))]
    signer = [guesses(t, n) * terms["single signer"] for t, n in ((22, 43), (23, 45), (14, 63))]
    assert guesses(23, 45) == 4**22
    assert two(128) / two(129) == Fraction(1, 2)
    divided = end_to_end(35)
    assert divided["total"] <= 16 * divided["key search, for comparison"]
    return {
        "calls divided as the adversary runs: log2 of the bound": f"{log2(divided['total']):.2f}",
        "prop:round2: log2 of the single signer's term": f"{log2(terms['single signer'] * (2**32 + 1)):.1f}",
        "adaptive sharings at which the bound passes 1": f"{sharings}",
        "adaptive 3-of-5 and 11-of-21: log2 of the bound": ", ".join(f"{log2(x):.3f}" for x in adaptive),
        "signer's terms: 22-of-43, 23-of-45 and 14-of-63": ", ".join(f"{float(x):.2f}" for x in signer),
    }


def black_box_figures():
    """The figures of app:blackbox, the constants of app:rom that depend on no set, and two comparisons."""
    # app:rom-final and prop:tree-icm, for at most 2^64 sessions. (1 - 2^-20)^n is below e^(-n / 2^20).
    assert 2**32 // 2**20 * log2(EULER) >= 4096 and max(LEVELS) * two(-128) <= two(-120) and 7 * 64 - 720 == -272
    assert 14 - 120 == -106 and 64 - 106 == -42 and 2 * two(14 - 42) / 2 <= two(-28)
    assert 2 * Fraction(2003, 1000) * (1 + two(-45)) <= Fraction(402, 100)
    # Running out of counters, for one string and for all strings that precede the counter.
    assert 2**31 // 2**20 * log2(EULER) > 2900 and 2**32 // 2**20 * log2(EULER) > 5800
    assert 12 * max(LEVELS) + 64 == 3136 and 3136 - 5800 < -2600
    # Repeats of rho in thm:tov3 and prop:noentropy. Both ratios are worst at an end point.
    for lam in LEVELS:
        assert (8 * two(-lam)) ** 3 <= 4 * two(-2 * lam)
        assert (4 * two(126 - lam)) ** 40 / factorial(40) <= two(126 - 2 * lam)
    assert 40 * 2**19 <= 2**25 and 128 - 25 == 103 and 63 - 103 == -40
    # The proof of prop:pred.
    keys, encrypted = zip(*map(marked_keys, SETS))
    mean = 2 + sum(two(128 - 52 * m) for m in range(3, 40))
    assert max(encrypted) <= 2**12 and max(keys) * two(-117) <= two(-100) and max(keys) * two(24 - 129) <= two(-97)
    assert mean < 2 + two(-27) and mean * (2 + mean) <= Fraction(81, 10)
    assert (1 + two(-100)) * (Fraction(81, 10) + two(64 - 97)) <= Fraction(85, 10) and 8.5 + 3.5 <= 12
    assert all(10 * s.w_grind <= s.lam for s in SETS)
    # The remark after prop:stem. Its condition is qs t <= 2^123, and t includes qs signatures.
    assert 18 * 1.01 * 2**123 <= 2**128 and all(2 ** (2 * 55) * s.tree_calls > 2**123 for s in SETS)
    stem = [(lam + 128 - 32 - log2(18 * 1.01)) / 2 for lam in LEVELS]

    small = max(k for k, s in zip(keys, SETS) if s.lam == 128)
    assert 1.01 * max(keys) <= 2**8 and 1.01 * small <= 2**7
    # To find u, expand the tree, then the seeds and the first ell bits of the strings of repetition 0.
    per_root = [
        (s.leaves - 1) * blocks(2 * s.lam) + 2 ** s.depths[0] * ((0 if s.even_mansour else blocks(s.lam)) + blocks(s.ell))
        for s in SETS
    ]
    # The Lean bound from AES as a PRP has one advantage per level of the hybrid and repetition.
    lean = [log2(((s.leaves - 1).bit_length() + (1 if s.even_mansour else 2)) * s.tau / s.nu) for s in SETS]
    # The companion paper's columns for A0 with A2*, and for A0 with a PRP at 2^32 and 2^64 signatures.
    reader = run_path(str(POTLUCK.parent / "faest-v3-security" / "python" / "bounds" / "paper.py"))
    theirs = reader["by_set"]("rom.tex", "tab:ours")
    gaps = []
    for lam in LEVELS:
        level = [s for s in SETS if s.lam == lam]
        for ours, other in ((0, 0), (2, 4), (3, 5)):
            if all(theirs[s.name][other] != "void" for s in level):
                gaps.append(abs(min(bits_of_security(s)[ours] for s in level) - min(float(theirs[s.name][other]) for s in level)))
    # thm:tov3(b) with b = 32: a forger of cost T loses the factor T / 2^31, so T^2 / 2^31 = 2^128.
    return {
        "prop:pred: the mean less 2, in log2": f"{log2(mean - 2):.6f}",
        "marked keys: least, most, most at lambda = 128": f"{min(keys)}, {max(keys)}, {small}",
        "blocks under the marked keys, at most": f"{max(encrypted)}",
        "bits left by Adv^pred at 2^32 and 2^64 sessions": ", ".join(f"{128 - n - log2(1.01 * small):.1f}" for n in (32, 64)),
        "bits left by thm:tov3(b) for b = 32": f"{(128 + 31) / 2:.1f}",
        "prop:stem(b): log2 of the calls where it ends, 2^32": ", ".join(f"{x:.2f}" for x in stem),
        "log2 of the cipher calls to find u from a root": f"{log2(max(per_root)):.1f} ({min(per_root)} to {max(per_root)} calls)",
        "bits lost by Lean's PRP bound against prop:prp(a)": f"{min(lean):.2f} to {max(lean):.2f}",
        "largest gap in bits to the companion paper": f"{max(gaps):.2f}",
    }


def hidden_work(s, m, q23=two(32), q=two(54)):
    """The two bounds of thm:hidden-work."""
    first = q23 * (Fraction(m, s.tau) ** s.tau + 2 * s.leaves) / two(s.lam) + (s.tau + 1) * q**2 / two(2 * s.lam)
    return first, first + 9 * s.tau * q**2 / two(128)


def scheme_and_limits():
    """The figures of app:scheme, app:default, app:limits and app:unmodified."""
    # prop:prp. The ratio for 32 distinct blocks is at most exp(496 / (2^128 - 31)).
    assert 496 * two(-128) / (1 - 31 * two(-128)) <= two(-118) and 72.5 - 118 < -45
    near_one = Fraction(1001, 1000)
    assert Fraction(4, 3) * near_one**2 <= Fraction(134, 100) and two(128) / (two(128) - 3) < near_one
    # The last step of prop:mbs. The ratio falls as m grows.
    assert all(2 ** (7 * m) <= m ** (m - 1) * factorial(m) for m in (lam // 2 for lam in LEVELS))
    # thm:hidden-work.
    assert all(blocks((2 if s.even_mansour else 4) * s.lam) <= 8 for s in SETS)
    assert (two(128) / (two(128) - 2**64 - 8)) ** 8 <= 2

    for s in SETS:
        assert 9 * s.tau * two(2 * 61) > two(128)
        if s.name in ("128s", "EM-128s"):
            assert s.tau == 11 and min(hidden_work(s, s.leaves // 4)) > 1
            assert max(hidden_work(s, s.leaves // 9)) < two(-9)
    s = next(s for s in SETS if s.name == "EM-128f")
    m = s.leaves // 4
    first, second = hidden_work(s, m)
    assert blocks(2 * s.lam) == 2 and blocks(s.stream_bits) == 6
    # No admissible counter for some string ch_2 || a.
    no_counter = 10 * max(LEVELS) + 64 - log2(EULER) * 2**32 / 2**20
    # tab:placement, in bytes: a, or seven coefficients per constraint and for the masks, or those per
    # constraint with u (ell bits and 10 field elements) and v (ell + 10 field elements).
    a = 7 * s.lam // 8
    second_challenge = (s.constraints + 1) * a
    first_challenge = s.constraints * a + s.ell // 8 + (s.ell + 20) * s.lam // 8
    return {
        f"thm:hidden-work, m = {m}: log2 of the bounds": f"{log2(first):.1f}, {log2(second):.1f}",
        "blocks in the tree, commitments and strings": f"{s.tree_calls}, for {s.leaves} leaves",
        "app:unmodified: log2 of the bound on eps_bot": f"{no_counter:.0f}",
        "tab:placement: further secrets (bytes)": f"{first_challenge}, {second_challenge}, {a}, {a}",
        "tab:placement: the tree without its root (bytes)": f"{(2 * s.leaves - 2) * s.lam // 8}",
    }


def public_hashes():
    """The hash calls on public values in one run of PreSign (app:threshold, query complexity)."""
    import random
    from collections import Counter

    from protocol_model import F, new_key, presign

    for name in ("128f", "EM-128f"):
        p, calls, full = F.PARAMETER_SETS[name], Counter(), F.shake
        k, pk = new_key(p, random.Random(name))
        label = F.derive_binding(F.PRIME, p, pk, None)
        F.shake = lambda domain, *rest: calls.update([domain]) or full(domain, *rest)
        presign(p, pk, F.extend_witness(p, k, pk[:16]), bytes(16), bytes(16), label)
        F.shake = full
        from_pub = sum(calls[d] for d in (F.H_COMMITMENT, F.H_CHALL_1, F.H_CHALL_2))
        total = from_pub + calls[F.H_IV] + (0 if name.startswith("EM") else calls[F.H_LEAF_KEY])
        assert from_pub == p.tau + 3 and total <= p.tau + 5
        print(f"  {name}: tau + {from_pub - p.tau} for ch2 given pub, tau + {total - p.tau} between the stages")


def mpc_errors():
    """The statistical errors of thm:rep3 and thm:shamir, in units of 2^-128."""
    check = 130 + 2 * 14 + 2 * 5
    return check + 2, check + 32


def check_streams():
    """The constants of app:mpc-e2e and of the error bounds for the MPC."""
    # EM-128f reads fewer than 2^21 blocks of a stream per presignature (rust/crates/tf-cli/tests/costs.rs).
    per_presignature, batch = 2**21, 2**10
    exponent = (2**64 / batch + 1) * (batch * per_presignature) ** 2 / 2**128
    assert expm1(exponent) < 2**-11
    total = 2**54
    assert 2**32 * per_presignature <= total
    # Pairs of blocks, once for inputs and once for outputs.
    sharing = 2 * comb(total, 2) / (2**128 - total)
    assert sharing < 2**-19 and 2 * (1 + sharing) <= 2.01
    assert (batch * per_presignature) ** 2 / batch / 2**128 == 2**-76  # the exponent per presignature
    # The additive term of a simulation bound: one presignature, one batch, per presignature in batches, 2^32 of them.
    additive = [per_presignature**2, (batch * per_presignature) ** 2, batch * per_presignature**2, 2**32 * batch * per_presignature**2]
    assert [log2(x) - 129 for x in additive] == [-87, -67, -77, -45]
    # Larger committees: streams that no corrupt member holds, with t - 1 corrupt members and with none.
    for n, d, seeded, counts, logs_eta, rate in ((5, 2, True, (16, 55), (-6, -38), 2.01), (21, 10, False, (231, 861), (-2, -34), 2.2)):
        hidden = tuple(committee_streams(n, h, seeded) for h in (n - d, n))
        assert hidden == counts
        for e, log_eta in zip((64, 32), logs_eta):
            eta = expm1(hidden[1] * (2**e / batch + 1) * (batch * per_presignature) ** 2 / 2**128)
            assert eta < 2**log_eta
            print(f"  n = {n}, 2^{e} presignatures: eta is 2^{log2(eta):.9f}, below 2^{log_eta}")
        length = hidden[1] * (2**32 + 1) * per_presignature
        print(f"  n = {n}: {length} blocks, and a rate below {rate}")
        # On each side, the largest number of streams with a common block is at most 1 plus the number of pairs.
        assert (1 + 2.0 ** logs_eta[1]) * (2 + 2 * comb(length, 2) / (2**128 - length)) <= rate
    # The listings in Lean, for up to 63 members with dealt double sharings and 21 with seeded ones. On each side, the
    # largest number of streams with a common block is at most 2 plus the number of triples.
    dealt, seeded, most = (committee_streams(n, n, seeded) for n, seeded in ((63, False), (15, True), (21, True)))
    length = most * (2**32 + 1) * max(lean_blocks().values())
    pairs, triples = (Fraction(comb(2**77, k), 2 ** (128 * (k - 1))) for k in (2, 3))
    print(f"  Lean's listings: {dealt} dealt, {seeded} and {most} seeded streams, {length} blocks;",
          f"2^77 blocks give 2^{log2(pairs):.3f} pairs and 2^{log2(triples):.3f} triples")
    assert dealt < most and length < 2**77 and pairs < 2**25 and triples < two(-27)
    assert (1 + two(-11)) * 2 * (2 + triples) <= Fraction(401, 100) and (1 + two(-11)) * 2 * pairs <= 2**27
    assert 231 * (batch * 2**20) ** 2 / 2**129 < 2**-61
    assert mpc_errors() == (170, 200) and 200 < 2**8
    # The collision term of thm:shamir against its statistical error.
    assert sponge_collisions(2**67, 256, 256) < 200 / 2**128 < sponge_collisions(2**68, 256, 256)
    assert [guesses(t, n) for t, n in ((2, 3), (3, 5), (11, 21))] == [4, 16, 2**20]
    print(f"The MPC's streams: eta is 2^{log2(expm1(exponent)):.1f}, and 2^{log2(sharing):.1f} pairs share a block.")


def check_small_figures():
    """Figures in the text, the READMEs and SOUNDNESS.md that follow from the parameters."""
    # prop:mbs at lambda = 128, and the end of the quantum collision bound.
    assert Fraction(128, 2**129) == two(-122) and round(128 / 3) == 43
    # The sponge: the capacity term against bounds of 1/2 and 1, and the quantum estimate at 2^64 signatures.
    for log_calls, bound in ((121.8, 1 / 2), (122.8, 1)):
        assert -log2(1 - 2 ** (2 * log_calls - 257) / bound) < 0.1
    assert round(2 * log2(22 * 2 ** (1.5 * (64 + 15) - 128))) == -10
    # A multiplicative PRP advantage: 1 / (4 eta') for eta' = eta / (nu N).
    assert 1 / (4 * ETA) == 2**8
    # Bits per party and product bit for n = 2d + 1, with dealt masks over GF(2^k) for n = 21 (shamir.md).
    for d, k, narrow, wide in ((2, 0, 2.4, 1.2), (10, 5, 15.0, 6.0)):
        n, mask = 2 * d + 1, k * d / (d + 1)
        assert round(2 * d * (d + 1) / n + mask, 1) == narrow and round(3 * d / n + mask, 1) == wide
    # Seeded masks: streams per party, and 32 bytes for each other holder of a stream.
    for n, streams, kilobytes in ((5, 6, 0), (9, 70, 9), (15, 3432, 769)):
        d = (n - 1) // 2
        assert comb(n - 1, d) == streams and round(streams * (n - d - 1) * 32 / 1000) == kilobytes
    # The hash queries of 2^32 sessions of EM-128f lie between the entries 20 and 40 of app:qrom-tight-numbers.
    assert round(32 + log2(17 + 5), 1) == 36.5
    # Under prop:round2 the searches for their counters, log2(1/p_adm) = 9.33, pass the entry 35.
    assert 32 + 9.33 > 35 + 1


def main():
    for s in SETS:
        check_side_conditions(s)
    # The expected largest number of hidden keys with a common block (prop:tree-icm).
    assert 2 + sum(two(78 - 42 * (m - 1)) / factorial(m) for m in range(3, 40)) < Fraction(2003, 1000)
    print("tab:rom: bits of security")
    for lam in LEVELS:
        worst = map(min, zip(*(bits_of_security(s) for s in SETS if s.lam == lam)))
        row = [f"{floor(10 * bits) / 10:.1f}" if bits else "--" for bits in worst]
        check_row("tab-rom.tex", str(lam), f"lambda = {lam}", row)
    work = [log_signer_calls(s) for s in SETS]
    print(f"  One signature counts as 2^{min(work):.2f} to 2^{max(work):.2f} calls.")
    alone = [max(64 + log_signer_calls(s) + log2(coefficient(s)) - lam for s in SETS if s.lam == lam) for lam in LEVELS]
    print("  For 2^64 signatures alone the bound is", ", ".join(f"2^{x:.2f}" for x in alone))
    print("The example after thm:e2e: log2 of each term")
    for name, value in end_to_end().items():
        print(f"  {name:<52}{log2(value):7.2f}")
    for name, value in extensions_of_the_example().items():
        print(f"  {name:<52}{value:>7}")
    print("app:blackbox, and comparisons with Lean and the companion paper")
    for name, value in black_box_figures().items():
        print(f"  {name:<52}{value}")
    print("The scheme, its comparison with FAEST and the lower bounds")
    for name, value in scheme_and_limits().items():
        print(f"  {name:<52}{value}")
    print("Public hash calls per session")
    public_hashes()
    check_streams()
    check_small_figures()
    print("The side conditions hold, and tab:rom matches the paper.")


if __name__ == "__main__":
    main()
