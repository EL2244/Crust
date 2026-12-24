"""Bytes that each party sends in the runs of majority Moulin and its variants, counted round by round from the message
formats of specs/moulin-majority.md, moulin-packed.md, moulin-helped.md and moulin-majority-ahead.md. No task, opening or framing
is counted. A value modulo P takes 44 bits and a value modulo q takes 23 bits, packed within one field of a message."""
Q = 8380417
P = 240 * Q * 2**13 + 1
TAG, HASH, NONCE, CIPHERTEXT, BITS = 32, 192, 64, 1568, 44
STANDARD, LOPSIDED = 0.580, 0.637  # chance that an attempt signs: FIPS 204's key, and the lopsided key
# Degree of the check's field over F_P (twice that over F_q).
E = 8
SEALED = True
ZEROS = 48  # zero bytes before a sealed message
HASHED = 64  # bytes of the hash of an expected tag
# Values that dealers open in rounds 3 to 10 of an unpacked batch, for each attempt.
OPENED = [62716, 3136, 3168, 629, 75, 30, 15, 244]
SIGNS, MASKS, PRODUCTS = 62716, 3981, 72329


def seal(parties, rounds, last=False):
    """The sealed layer: view tags and zero bytes in each wrapped round, and hashes of tags on a last message.
    The variant whose check has degree 4 and the form for changing committees do not have it."""
    return (rounds * (48 * (parties - 1) + ZEROS) + last * HASHED * (parties - 1)) * (E == 8 and SEALED)


def per(count, width):
    return -(-count // width)


def vp(count):
    return per(BITS * count, 8)


def vq(count):
    return per(23 * count, 8)


def reshare_degree():
    return 16 if E == 8 else 4


def coin(degree):
    return vp(degree) + vq(2 * degree)


def folds(products):
    """The two fold lengths of the check."""
    first = min((2**j + per(products, 2**j), 2**j) for j in range(17))[1]
    return first, per(products, first)


def mac_values(attempts, signers):
    """Output values that helped Moulin adds to a batch, modulo P and modulo q."""
    return 4 + 1284 * attempts, 1536 + (8 + 8 * signers) * attempts


def deposit(attempts, signers):
    return vp(512 + 2788 * attempts) + vq((8 + 8 * signers) * attempts)


def three_round_values(attempts, signers):
    """Output values that the three-round online phase adds to a batch."""
    return 1280 * attempts, 1536 + (16 + 16 * signers) * attempts


def key_entry(f, holders):
    tags = TAG * (holders - 1)
    return [vp(2816) + tags, vp(per(2816, f + 1)) + tags]


def plain_batch(f, m, attempts, dealer=True, more=(0, 0), fresh_keys=0):
    """Rounds of an unpacked batch on m parties, of which 2f + 1 deal. The result lists (kind, bytes) for one party."""
    k1, k2 = folds(PRODUCTS * attempts)
    tags, width, out = TAG * (m - 1), f + 1, []
    work = (SIGNS + MASKS) * attempts + 2 * E * (2 + k1 + k2)
    kept_p, kept_q = 6130 * attempts + 2816 + E + more[0], 5632 * attempts + 2 * E + more[1]
    out += keying(fresh_keys) if fresh_keys else [("other", NONCE), ("other", HASH * (m - 1 if dealer else 2 * f + 1))]
    out += [("other", tags), ("other", vp(40) + vq(40))]
    if dealer:
        signs = SIGNS * attempts / work
        working = (f - 1) * (vp(per(work, width)) + vq(per(2 * E, width)))
        out += [("deal for signs", working * signs), ("deal, rest", working * (1 - signs))]
        out += [("deal, rest", (m - f - 2) * (vp(per(kept_p, width)) + vq(per(kept_q, width))))]
        out += [("rounding", HASH * 2 * attempts + vq(2816 * 2 * attempts) + 64 * attempts)]
        out += [("squares", vp(OPENED[0] * attempts))] + [("products", vp(x * attempts)) for x in OPENED[1:]]
        out += [("check", coin(E) + vp(E * (2 * k1 - 2)) + vp(E) + vp(2 * E * k2) + vp(E))]
    out += [("check", tags + vp(5 * E if dealer else E) + vq(2 * E)), ("other", tags)]
    out += [("other", seal(m, 17) * (not fresh_keys))]
    return out + [("other", x) for x in key_entry(f, m)]


def keying(partners):
    """Fresh pairwise keys for a run: a nonce, a ciphertext and two hashes for each partner, then one byte each."""
    return [("other", NONCE + partners * (CIPHERTEXT + 2 * HASH)), ("other", partners)]


def packing(f, allowed, holders):
    """The packing factor and the size of the set, for this count of available parties (1: unpacked)."""
    most = (allowed - 2 * f + 1) // 2
    if f < 3 or most < 2:
        return 1, holders
    kappa = per(256, per(256, most))
    return kappa, max(holders, 2 * (f + kappa) - 1)


def packed_sizes(kappa, attempts):
    c, groups, audited = per(256, kappa), per(attempts, kappa), max(4, attempts // 4)
    units = 11 * c * attempts
    signs, masks = 22 * units + 764 * groups, 3 * units + 1929 * groups
    return c, groups, audited, units, signs, masks, max(82 * units + 3457 * groups + c + 1, 2816 * attempts)


def packed_batch(f, kappa, m, holders, attempts, role, more=(0, 0), fresh_keys=0):
    """Rounds of a packed batch. role is rounder (one of the 2f + 1 least holders), holder or helper."""
    c, groups, audited, units, signs, masks, products = packed_sizes(kappa, attempts)
    k1, k2 = folds(products)
    width, degree, candidates, holds = m - f, f + kappa - 1, attempts + audited, role != "helper"
    mixing, tied = c * per(11 * attempts, width), per(11 * c * candidates + 242 * groups, width)
    work = per(width * mixing + signs + masks + 3 * E, width)
    kept_p = per(width * kappa * tied + 2816 + 5 * E + 256 * attempts + 2 * E * (k1 + k2) + more[0], width)
    kept_q = per(2816 * candidates + 4 * E + more[1], width)
    wide = per(width * (mixing + tied) + signs + masks + 2 * groups, width)
    told, tags = holders - f - 1 - holds, TAG * (holders - holds)
    out = keying(fresh_keys) if fresh_keys else [("other", NONCE), ("other", HASH * (m - 1))]
    out += [("deal", vp(work * (m - degree - 2)) + vp(kept_p * told) + vq(kept_q * told)), ("wide masks", vp((kappa - 1) * wide))]
    out += [("squares", vp(signs)), ("other", 2 * tags + (TAG * (m - 1) if fresh_keys else tags))]
    out += [("products", vp(x)) for x in (3 * units + 764 * groups, units + 320 * groups, units + 352 * groups,
                                          373 * groups, 75 * groups, 30 * groups, 15 * groups, 244 * groups)]
    out += [("check", vp(E * (2 * k1 - 2)) + vp(2 * E * k2) + tags + (vp(7 * E) + vq(2 * E) if holds else vp(3 * E)))]
    if role == "rounder":
        out += [("rounding", HASH * candidates + vq(2816 * candidates) + 64 * audited)]
        out += [("products", vp(256 * attempts)), ("check", vp(2 * E) + vq(2 * E) + 2 * vp(E))]
    if holds:
        out += [("other", vp(40) + vq(40))] + [("other", x) for x in key_entry(f, holders)]
    return out + [("other", (seal(m, 16, not holds) + holds * seal(holders, 2)) * (not fresh_keys))]


def total(rounds):
    return round(sum(size for _, size in rounds))


def six_rounds(f, signers, attempts):
    """Rounds 1 to 5 on these attempts, and round 6 for one attempt."""
    tags = TAG * (signers - 1)
    return 5 * tags + vq(1536 * attempts) + vq(per(1536 * attempts, f + 1)) + 2 * vp(attempts), vq(1280)


def four_rounds(signers, attempts):
    return vq(1536 * attempts) + vp(attempts) + vq(8 * attempts) + vp(4 * attempts) + vq(8 * signers * attempts) + vp(1280 * attempts)


def three_rounds(signers, attempts):
    return vq(1552 * attempts) + vp(attempts) + vq(16 * signers * attempts) + vp(1280 * attempts)


def later(batch32, online, p):
    """A later signature: 1/(32 p) of a batch, 1/p online phases of one attempt up to round 5, and one round 6. As p counts
    void attempts, on which no phase runs, the middle term is 0.4% high."""
    return batch32 / (32 * p) + online[0] / p + online[1]


def first(batch4, online4, p):
    """A first signature: a batch of 4 and one online phase on its four attempts, again until one signs."""
    return (batch4 + online4[0] + 4 * p * online4[1]) / (1 - (1 - p)**4)


class Run:
    """All roles of one batch, for a committee with threshold t of n, degree f and this count of available parties."""

    def __init__(self, t, n, f, allowed, attempts, pack=True, helped=False, three=False, fresh=False, wide=False):
        holders = allowed if wide else max(t, 2 * f + 1)
        self.kappa, self.m = packing(f, allowed, holders) if pack else (1, holders)
        more = mac_values(attempts, t) if helped else three_round_values(attempts, t) if three else (0, 0)
        keys = n - 1 if fresh else 0
        if self.kappa > 1:
            role = lambda i: "rounder" if i <= 2 * f + 1 else "holder" if i <= holders else "helper"
            rounds = lambda i: packed_batch(f, self.kappa, self.m, holders, attempts, role(i), more, keys)
        else:
            rounds = lambda i: plain_batch(f, self.m, attempts, i <= 2 * f + 1, more, keys)
        self.rounds = rounds
        self.sent = [total(rounds(i)) + deposit(attempts, t) * (helped and t < i <= holders)
                     + seal(holders, 1, True) * (helped and i <= holders)
                     for i in range(1, self.m + 1)]
        self.holders = holders


def key_generation(f, n, standard=True, dealer=True, helped=False, fresh=False):
    signs, masks, kept_p, kept_q, products = (30984, 6151, 10147, 1301, 44305) if standard else (43528, 519, 4515, 1301, 45585)
    opened = [30984, 5764, 5758, 4540, 31] if standard else [43528, 4612, 127, 60, 30]
    opened += [12, 6, 6, 2, 84, 40, 20, 8, 2]
    kept_p, kept_q = kept_p + (2944 + 10 * E) * helped, kept_q + (1280 + 20 * E) * helped
    k1, k2 = folds(products)
    tags, width = TAG * (n - 1), f + 1
    size = total(keying(n - 1)) + HASH if fresh else NONCE + CIPHERTEXT * (n - 1)
    if dealer:
        size += (f - 1) * (vp(per(signs + masks + 2 * E * (2 + k1 + k2), width)) + vq(per(2 * E, width)))
        size += (n - f - 2) * (vp(per(kept_p + E, width)) + vq(per(kept_q + 2 * E, width)))
        size += sum(vp(x) for x in opened) + coin(E) + vp(E * (2 * k1 - 2)) + vp(2 * E * k2) + 2 * vp(E)
    size += 7 * tags + vp(5 * E if dealer else E) + vq(2 * E) + vp(1301 + (2944 + 3 * E) * helped) + vq(1301 + (1280 + 6 * E) * helped)
    size += vp(12) + vp(1536) + vp(per(1536, width)) + vp(23) + vq(21)
    return size + helped * (4 * tags + 5 * coin(E)) + seal(n, 26 + 4 * helped) * (not fresh)


def resharing(f, old, f_new, new):
    """An old and a new party of majority Moulin, with all old parties of the run dealing."""
    width, r = old - f, reshare_degree()
    deal = (old - f - 2) * (vp(per(2 * r, width)) + vq(per(4 * r, width)))
    deal += (new - f_new - 1) * (vp(per(2944 + r, width)) + vq(per(1280 + 2 * r, width)))
    all_tags = TAG * (old + new - 1)
    sent_old = NONCE + CIPHERTEXT * new + deal + 2 * all_tags + cell() + 2 * coin(r) + TAG * new
    sent_new = NONCE + CIPHERTEXT * (old + new - 1) + all_tags + coin(r) + 2 * TAG * (new - 1)
    return sent_old + seal(old + new, 4, True), sent_new + seal(old + new, 4) + seal(new, 1)


def helped_resharing(f, old, f_new, new):
    """An old and a new party of helped Moulin. The old parties mask the whole stored share, and the new ones test its tags."""
    held_p, held_q, width = 2 * 2944 + 3 * E, 2 * 1280 + 6 * E, old - f
    deal = (new - f_new - 1) * (vp(per(held_p + 8 * E, width)) + vq(per(held_q + 16 * E, width)))
    all_tags = TAG * (old + new - 1)
    sent_old = NONCE + CIPHERTEXT * new + deal + all_tags + vp(held_p) + vq(held_q)
    sent_new = NONCE + CIPHERTEXT * (old + new - 1) + all_tags + 8 * coin(E) + 5 * TAG * (new - 1)
    return sent_old + seal(old + new, 4, True), sent_new + seal(old + new, 4) + seal(new, 3)


def cell():
    return vp(2944 + reshare_degree()) + vq(1280 + 2 * reshare_degree())


def row_resharing(f, old, f_new, new):
    """An old party of the form for changing committees."""
    width, r = old - f, reshare_degree()
    dp, dq = per(2944 + r, width), per(1280 + 2 * r, width)
    size = total(keying(old - 1 + new)) + (old - f - 2) * (vp(per(r, width)) + vq(per(2 * r, width))) + HASH
    size += new * (vp((f_new + 1) * dp) + vq((f_new + 1) * dq)) + (old - 1) * (vp(dp) + vq(dq))
    size += 2 * coin(r) + 5 * TAG * (old - 1) + vp(2944) + vq(1280) + vp(per(2944, f + 1)) + vq(per(1280, f + 1))
    return size + TAG * new


def row_resharing_new(old, f_new, new):
    """A new party of that form: keys, two echoes, the hashes of its cells and its combined row."""
    return total(keying(old)) + 2 * TAG * old + 80 * (new - 1) + (f_new + 1) * coin(reshare_degree())


def public_record(f, n):
    """Hashes of cells, coins, listed combinations, offset and key; a few short fields are rounded to 300 bytes."""
    return 80 * n * (n - 1) + coin(reshare_degree()) * (1 + (f + 1)**2) + vp(2944) + vq(1280) + 32 + vq(1536) + n + 300


def stored_row(f, n):
    return CIPHERTEXT * n + 99 + public_record(f, n) + (f + 1) * cell() + 150


def repair_received(f, n):
    return (n - 1) * (HASH + CIPHERTEXT + 128 + cell() + TAG + 12) + public_record(f, n)


def failed_sets(t, n, f, j):
    """The bound on failed sets beside j parties that are corrupt or late."""
    e = n - max(t, 2 * f + 1)
    low, over = min(f, e) // 2, 2 * j - e
    return j if j <= low else low + 1 + (j if over <= 0 else e - j + (over + 2) * (over + 1) // 2 - 1)


def plain_received(f, m, attempts, dealer=True):
    """What one party of an unpacked batch receives."""
    k1, k2 = folds(PRODUCTS * attempts)
    tags, width, dealers = TAG * (m - 1), f + 1, 2 * f + 1
    work = (SIGNS + MASKS) * attempts + 2 * E * (2 + k1 + k2)
    size = NONCE * m + 128 + 3 * tags + vq(1536 * attempts) + sum(vp(x * attempts) for x in OPENED)
    size += (f - 1) * (vp(per(work, width)) + vq(per(2 * E, width))) * dealer
    size += (f - 1 if dealer else dealers) * (vp(per(6130 * attempts + 2816 + E, width)) + vq(per(5632 * attempts + 2 * E, width)))
    size += dealers * (3 * vp(E) + vq(2 * E)) + vp(E * (2 * k1 - 2)) + vp(2 * E * k2)
    size += dealers * (vp(5 * E) + vq(2 * E)) + (m - dealers) * coin(E)
    size += (19 * 64 * m + 17 * 48) * (E == 8 and SEALED)
    return size + (m - 1) * (vp(per(2816, width)) + TAG) + m * vp(per(2816, width)) + tags


def packed_received(f, kappa, m, holders, attempts, holds, in_clear=False):
    """The same in a packed batch, on average over positions. With in_clear set, each party reads every opened value."""
    c, groups, audited, units, signs, masks, products = packed_sizes(kappa, attempts)
    k1, k2 = folds(products)
    width, degree, candidates = m - f, f + kappa - 1, attempts + audited
    mixing, tied = c * per(11 * attempts, width), per(11 * c * candidates + 242 * groups, width)
    kept = width * kappa * tied + 2816 + 5 * E + 256 * attempts + 2 * E * (k1 + k2)
    size = NONCE * m + 128 + 5.5 * (width * mixing + signs + masks + 3 * E) * (m - degree - 1) / m
    size += holds * (5.5 * kept + 2.875 * (2816 * candidates + 4 * E)) * (holders - f - 1) / holders
    if in_clear:
        size += sum(vp(x * attempts) for x in OPENED)
    else:
        size += 5.5 * (2 * signs + masks + units) * (m - f) / m + holds * 5.5 * kappa * units * (holders - f) / holders
        size += vp(256 * attempts) + vp(244 * kappa * groups)
    size += vq(1536 * attempts) + (2 * f + 1) * (vp(2 * E) + vq(2 * E) + 2 * vp(E)) + vp(E * (2 * k1 - 2)) + vp(2 * E * k2)
    size += holders * (vp(7 * E) + vq(2 * E)) + (m - holders) * vp(3 * E) + holds * 4 * TAG * (m - 1)
    size += (17 * 64 * m + 15 * 48 + holds * (64 * m + 2 * 64 * holders + 3 * 48)) * (E == 8 and SEALED)
    symbols = vp(per(2816, f + 1))
    return size + holds * ((holders - 1) * (symbols + 2 * TAG) + holders * symbols)


def six_rounds_received(f, signers, attempts):
    tags, symbols = TAG * (signers - 1), vq(per(1536 * attempts, f + 1))
    return 5 * tags + (2 * signers - 1) * symbols + 2 * signers * vp(attempts)
