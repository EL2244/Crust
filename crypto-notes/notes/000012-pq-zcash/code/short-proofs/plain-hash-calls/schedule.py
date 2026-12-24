"""Hash calls of the recursive design's verifiers, on keyed calls and on plain calls.

A call is one BLAKE3 compression. On plain calls every input starts with a 64-byte prefix, whose
compression is a constant and is not counted. Lengths are in 64-bit words.

A transcript is a list of rounds (parts, bits). The parts are the pieces of the round's message; a
piece written (n,) is a window, which must lie within one step. The bits are those of challenge,
grinding included, that the round draws; 0 means that no challenge follows.
"""

STATE = 4  # words in a digest
STEP = 120  # words after the prefix in one chunk of 16 blocks
ELEMENT = 192  # bits in an element of F


def ceil_div(a, b):
    return -(-a // b)


def plain_hash(words):
    """Calls for one plain input: its blocks after the prefix, and the parents of its chunks."""
    blocks = ceil_div(words, 8)
    return blocks + ceil_div(blocks + 1, 16) - 1


def keyed_hash(words):
    blocks = ceil_div(words, 8)
    return blocks + ceil_div(blocks, 16) - 1


def keyed_step(words):
    """A message of the format page: steps of at most 124 words, each after the state."""
    return sum(ceil_div(STATE + min(124, words - i), 8) for i in range(0, words, 124))


def plain_transcript(rounds, first_state=STATE):
    """The least number of calls over all ways to cut the words into steps, and those steps.

    A step is a family of inputs that extend each other, of at most STEP words with the state.
    It costs one call for each block that is extended, and one for each digest that is read.
    A round of more than 256 bits ends its step and adds challenge inputs, of 256 bits each.
    """
    digest, must_end, inside, extra, pos = set(), set(), set(), 0, 0
    for parts, bits in rounds:
        for p in parts:
            if isinstance(p, tuple):
                inside.update(range(pos + 1, pos + p[0]))
                p = p[0]
            pos += p
        if bits:
            digest.add(pos)
        if bits > 256:
            must_end.add(pos)
            extra += ceil_div(bits - 256, 256)
    total = pos
    best = {total: (0, None)}
    for start in range(total - 1, -1, -1):
        if start in inside:
            continue
        state = first_state if start == 0 else STATE
        reads, choice = 0, None
        for end in range(start + 1, min(total, start + STEP - state) + 1):
            if end in best:
                calls = reads + ceil_div(state + end - start, 8) + best[end][0]
                if choice is None or calls <= choice[0]:
                    choice = (calls, end)
            if end in must_end:
                break
            reads += end in digest
        if choice:
            best[start] = choice
    steps, at = [], 0
    while at < total:
        steps.append((at, best[at][1]))
        at = best[at][1]
    return best[0][0] + extra, steps


def test_bits(grind, points, depth):
    """Grinding bits and point bits, up to a whole word, and then gamma."""
    return 64 * ceil_div(grind + points * depth, 64) + ELEMENT


def parse(text):
    """b, R, 1, hiding, salt words, 1 + 256 (grinding of folds), k, levels / seed pairs, A, log mu ~ strata ! log group."""
    text, _, groups = text.split('^')[0].partition('!')
    text, _, strata = text.partition('~')
    text, _, last = text.partition('/')
    a = list(map(int, text.split(',')))
    s = dict(
        b=a[0],
        R=a[1],
        zk=a[3],
        salt=a[4],
        gf=a[5] >> 8,
        k=a[6],
        levels=[tuple(a[i : i + 4]) for i in range(7, len(a), 4)],
        last=tuple(map(int, last.split(','))) if last else None,
    )
    s['strata'] = list(map(int, strata.split(','))) if strata else [v[2] for v in s['levels']]
    s['groups'] = list(map(int, groups.split(','))) if groups else [0] * len(s['levels'])
    return s


def proof_rounds(s, short=False, cubic=False):
    """The rounds of a proof (Sections 3 and 4 and Appendix A of the format page, Section 1 of the coding page)."""
    b, zk, k, levels, last = s['b'], s['zk'], s['k'], s['levels'], s['last']
    wide, E, nonce = levels[0][0] == 7, ELEMENT, int(s['gf'] > 0)
    fold = lambda n: [([6 + nonce], E + s['gf'])] * n
    r = [([1, (4,), 3], 0), ([(4,)] + [s['R'] + 2 + s['salt']] * zk, 14 * 64 if wide else E)]
    if wide:
        r += [([6], E)] * (b + 5) + [([21], E), ([2295], E)] + [([9], E)] * (b + 4) + [([21], E)]
    elif cubic:
        r += [([3 * 126], E)] + [([9], E)] * (b + 8 + zk) + [([24], E)]
    else:
        r += [([189], E)] + [([6], E)] * (b + 8 + zk) + [([18], E)]
    r += [([6], E)] * 8 + [([3], E)] * zk
    r += [([6], E)] * 6 + [([3], E)] * 6 if short and not wide else [([192], 2 * E)]
    r += fold(levels[0][0]) + [([6], E)] * zk
    m = b + 8 - sum(v[0] for v in levels)
    test = lambda l: test_bits(levels[l][3], levels[l][2], levels[l][1] + s['groups'][l])
    for l in range(len(levels) - 1):
        if last and l + 2 == len(levels):
            r += [([(4,)], 128 * last[0]), ([k + last[0]], test(l))]
        else:
            r += [([(4,)], E), ([4], test(l))]
        r += fold(levels[l + 1][0])
    if last:
        pairs, _, lm = last
        k2 = k + (3 << lm) - 1
        top = max(m, (max(k + pairs - 1, k2) - 1).bit_length())
        r += [([6], E)] * lm + [([3 * (k >> lm)], E), ([k2 + 1], test(len(levels) - 1))]
        r += [([6], E)] * (((3 << levels[-1][0]) - 1).bit_length() + top - lm)
    else:
        r += [([3 * k + 1], test(len(levels) - 1))] + [([6], E)] * m
    return r


def column_words(s, l):
    return s['R'] + (3 + s['salt']) * s['zk'] if l == 0 else 3 << s['levels'][l][0]


def proof_calls_keyed(s):
    """The format page's count: key derivation, steps, further output blocks, leaves with their index, paths, roots."""
    rounds = proof_rounds(s)
    words = lambda parts: sum(p[0] if isinstance(p, tuple) else p for p in parts)
    c = 1 + sum(keyed_step(words(p)) for p, _ in rounds)
    for i, (_, bits) in enumerate(rounds):
        # W0 reads three half blocks
        c += 3 if i == 1 and bits > ELEMENT else ceil_div(max(0, bits - 256), 512)
    for l, (_, d, t, _) in enumerate(s['levels']):
        c += t * (keyed_hash(column_words(s, l) + 1) + d - 1) + keyed_hash(8 * s['strata'][l])
    return c


def proof_calls_plain(s, short=False, cubic=False):
    c = plain_transcript(proof_rounds(s, short, cubic))[0]
    for l, (_, d, t, _) in enumerate(s['levels']):
        c += t * (plain_hash(column_words(s, l)) + d - 1) + plain_hash(8 * s['strata'][l])
    return c


def fold_calls(children, zk, variables):
    """Keyed and plain calls of a fold: its key, first message, sum rounds and the commitment to the pads."""
    pads = zk * (keyed_hash(3 * variables) + keyed_hash(12)), zk * (plain_hash(3 * variables) + plain_hash(12))
    keyed = 1 + keyed_step(11 * children + 19 * zk) + 2 * variables + pads[0]
    plain = (children - 1) * plain_hash(STATE + 11)  # one child in a step
    plain += plain_transcript([([(4,), 7] + [(19,)] * zk, ELEMENT)] + [([6], ELEMENT)] * variables)[0]
    return keyed, plain + pads[1]


def inner_rounds(o, pi, nonce, levels):
    """The rounds of a history or service proof (Sections 3 and 4 of the page on inner proofs), with binary trees."""
    E, g = ELEMENT, 8 * nonce
    tops = lambda t: [(4,)] * (2 * t)
    r = [([56] + tops(levels[0][0]), E)] + [([6], E)] * (o + pi + 6 + 1)
    r += 12 * ([([6], E)] * (o + 4) + [([9], E)] * 7 + [([18], E), ([15], E)])
    r += [([6], E)] * 15 + [([96 + nonce], E + g)] + [([6 + nonce], E + g)] * 7
    for l, (t, d, grind, _) in enumerate(levels):
        if l + 1 < len(levels):
            r += [(tops(levels[l + 1][0]), E), ([4], test_bits(grind, t, d))] + [([6 + nonce], E + g)] * 4
        else:
            r += [([(3 << o - 5) + 1], test_bits(grind, t, d))] + [([6], E)] * (o - 5)
    return r


def inner_calls(o, pi, nonce, levels):
    """Keyed calls, as the page on inner proofs counts them, and plain calls."""
    c = lambda w: ceil_div(w, 8)
    roots = [4 * t << (d % 3 > 0) for t, d, _, _ in levels]
    steps = (
        7
        + c(roots[0])
        + o
        + pi
        + 7
        + 12 * (o + 4 + 14 + 3 + 2)
        + 15
        + c(96 + nonce)
        + 7
        + sum(c(x) + 5 for x in roots[1:])
        + c((3 << o - 5) + 1)
        + o
        - 5
    )
    keyed = steps + sum(ceil_div(t, 32) + t * ((w + 3) // 8 + 2 * (d // 3) + (d % 3 == 2)) for t, d, _, w in levels)
    plain = plain_transcript(inner_rounds(o, pi, nonce, levels), 0)[0]
    return keyed, plain + sum(t * (plain_hash(w) + d - 1) for t, d, _, w in levels)


SHAPES = {
    '81 kB': dict(
        Pool='12,52,1,1,8,1,496,6,13,48,21,5,13,16,16/102,862,4',
        Seal='11,52,1,0,0,1,496,6,14,36,21,4,14,14,20/113,895,4',
        Big='17,106,1,0,0,1,960,7,11,237,16,4,10,91,14,4,9,32,14/98,1252,5',
        Mid='14,106,1,0,0,1,640,7,12,63,17,5,11,21,16/99,935,5',
    ),
    '128 kB': dict(
        Pool='13,52,1,1,8,1,206,6,14,63,21,4,13,44,18,3,13,33,18',
        Seal='12,50,1,0,0,1,204,6,14,55,21,3,12,49,19,3,12,36,18',
        Big='17,106,1,0,0,1,400,7,11,252,20,4,13,64,18,5,11,44,18',
        Mid='14,106,1,0,0,1,640,7,10,128,18,5,10,55,14',
    ),
}
# o, pi, nonce, levels (t, d, grinding, words in a column)
INNER = {
    '81 kB': dict(
        history=(14, 8, 1, ((56, 16, 19, 64), (36, 16, 16, 39), (25, 16, 17, 48))),
        service=(12, 9, 0, ((45, 15, 20, 64), (32, 14, 16, 45), (24, 13, 18, 48))),
    ),
    '128 kB': dict(
        history=(14, 8, 1, ((76, 16, 20, 64), (55, 15, 18, 39), (46, 13, 15, 48))),
        service=(12, 9, 0, ((61, 15, 19, 64), (44, 14, 16, 45), (34, 13, 15, 48))),
    ),
}
