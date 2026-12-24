"""Toy game for Theorem 5 (Section 9, \"Hash formats\") on the history proof's format.

Part 1 plays the extraction game with 6-bit digests. The format has free
fillers, an index mask that chooses columns, and an 8-ary tree node split
into one upper call and three lower calls. The oracle is hostile: a placed
query gets ANY digest that no older entry bars (the bars of the proof of
Theorem 5), preferring values that already appear in older inputs. Breaches:
  '(2)'  -- the prefix of a placed step changed after it was placed
           (fact (2), \"prefixes never change\"),
  '(4)'  -- a verifier chain is not placed, or its prefix disagrees with it
           (fact (4), \"the verifier's chains are placed\"),
  'read' -- a column the verifier opens differs from the prefix's reading.
(2) and (4) are numbered as in format_games.py. The mutations drop one kind
of bar, or make readings look at fillers, to show that each rule is needed.

Part 2 illustrates why a squeeze must repeat its step's fillers (Section 9,
grinding paragraph): with g grinding bits and a bad share e0 of squeezed
challenges, a free squeeze byte lets the prover retry the challenge without
redoing the grinding, whereas a tied squeeze stays near c * eps.
"""

import random

DIGEST_BITS = 6
FORMAT_DIGEST = 0  # FD, the constant first state of the format
# A lower node under upper offset y names these digits (Section 9: {0,1,2},
# {4,5,6} and {3,7}); the node for offset 5 has one unused field, a filler.
LOWER_DIGITS = {0: (0, 1, 2), 1: (4, 5, 6), 5: (3, 7)}
UPPER_OFFSETS = (0, 1, 5)

# Entries (queries) are tuples:
#   step:         ('s', number, state, data, nonce)
#   column block: ('c', digit, block_number, cv_or_data, data, filler)
#   lower node:   ('l', offset, field0, field1, field2)
#   upper node:   ('u', field0, field1, field2)


def lower_offset_for(digit):
    """The upper-node offset whose lower node names this digit."""
    return next(y for y in UPPER_OFFSETS if digit in LOWER_DIGITS[y])


def entry_class(entry):
    """All steps form one class, all column blocks another; each node place is its own."""
    kind = entry[0]
    if kind in ('s', 'c'):
        return kind
    if kind == 'l':
        return entry[:2]
    return ('u',)


def entry_place(entry):
    """A step's place is its number; a column block's is (digit, block number)."""
    kind = entry[0]
    if kind == 's':
        return ('s', entry[1])
    if kind == 'c':
        return ('c', entry[1], entry[2])
    return entry_class(entry)


def run_game(rng, mutation, num_queries):
    """Play one game of num_queries hostile queries; return (openings, breaches)."""
    digest = {}
    order = []
    # True for entries that show their place, the predecessor for placed
    # links, None for links that stay unplaced.
    placed = {}
    prefix_at_placement = {}
    breaches = []

    def windows(entry):
        """Fields of a placed entry meant for the digests of other places."""
        kind = entry[0]
        if kind == 's' and entry[1] == 1 and placed[entry]:
            return {('u',): entry[3]}
        if kind == 'u':
            return {('l', y): entry[1 + i] for i, y in enumerate(UPPER_OFFSETS)}
        if kind == 'l':
            return {('c', d, 1): entry[2 + i] for i, d in enumerate(LOWER_DIGITS[entry[1]])}
        return {}

    def find_placed(place, value):
        """Oldest placed entry at this place whose digest is value."""
        return next((y for y in order if placed[y] and entry_place(y) == place and digest[y] == value), None)

    def read_column(root, digit):
        """Follow windows from a root down to a column; 0 if missing."""
        upper = find_placed(('u',), root)
        if not upper:
            return 0
        offset = lower_offset_for(digit)
        lower = find_placed(('l', offset), windows(upper)['l', offset])
        if not lower or (mutation == 'erase' and offset == 5 and lower[4]):
            return 0
        last_block = find_placed(('c', digit, 1), windows(lower)['c', digit, 1])
        if not last_block or (mutation == 'erase' and last_block[5]):
            return 0
        return placed[last_block][3:5] + (last_block[4],)

    def read_prefix(step):
        """The data of the step's chain, and the 8 columns its index mask chooses."""
        chain = [step]
        while chain[-1][1]:
            chain.append(placed[chain[-1]])
        chain = chain[::-1]
        data = tuple(y[3] for y in chain)
        if len(chain) > 1:
            mask = (chain[0][3] & 1) | 6  # the index mask clears bit 0 or not
            columns = tuple(read_column(chain[1][3], d & mask) for d in range(8))
        else:
            columns = None
        return data, columns

    def query(entry):
        """Record a query, placing it if possible, and answer it adversarially."""
        if entry in digest:
            return
        link_value = entry[2] if entry[0] == 's' else entry[3]
        shows_place = (
            entry[0] in ('u', 'l')
            or (entry[0] == 's' and entry[1] == 0 and link_value == FORMAT_DIGEST)
            or (entry[0] == 'c' and entry[2] == 0)
        )
        if shows_place:
            placed[entry] = True
        elif entry[0] == 's':
            placed[entry] = find_placed(('s', entry[1] - 1), link_value)
        else:
            placed[entry] = find_placed(('c', entry[1], 0), link_value)
        barred = set()
        if placed[entry]:
            for older in order:
                if not placed[older]:
                    # an unplaced link bars its cv or state
                    if mutation != 'nolink':
                        barred.add(older[2] if older[0] == 's' else older[3])
                elif entry_class(older) == entry_class(entry):
                    # a placed entry of the same class bars its own digest
                    if mutation != 'nodig':
                        barred.add(digest[older])
                elif entry_place(entry) in windows(older) and mutation != 'nowin':
                    # any other entry bars its window for this place
                    barred.add(windows(older)[entry_place(entry)])
            if entry[0] == 's':
                prefix_at_placement[entry] = read_prefix(entry)
        # hostile answer: prefer unbarred values seen in inputs so far
        hot = [v for y in order + [entry] for v in y[1:] + (digest.get(y, 0),) if v not in barred]
        if hot and rng.random() < 0.5:
            digest[entry] = rng.choice(hot)
        else:
            digest[entry] = rng.choice([v for v in range(1 << DIGEST_BITS) if v not in barred])
        order.append(entry)

    def random_value():
        return rng.randrange(1 << DIGEST_BITS)

    def prover_digest(matches):
        """Mostly reuse a digest of a matching older entry, else a random value."""
        if rng.random() < 0.85:
            return rng.choice([digest[y] for y in order if matches(y)] or [random_value()])
        return random_value()

    digits_in_play = rng.sample(range(8), 2)
    for _ in range(num_queries):
        kind = rng.choice('ccccllluusssss')
        digit = rng.choice(digits_in_play)
        if kind == 'c':
            block_number = rng.randrange(2)
            if block_number:
                first_field = prover_digest(lambda y: y[:3] == ('c', digit, 0))
            else:
                first_field = random_value()
            data = random_value()
            filler = random_value() * block_number
            query(('c', digit, block_number, first_field, data, filler))
        if kind == 'l':
            offset = lower_offset_for(digit)
            fields = []
            for named in (LOWER_DIGITS[offset] + (digit,))[:3]:
                fields.append(prover_digest(lambda z: z[:3] == ('c', named, 1)))
            query(('l', offset) + tuple(fields))
        if kind == 'u':
            fields = []
            for offset in UPPER_OFFSETS:
                fields.append(prover_digest(lambda z: z[:2] == ('l', offset)))
            query(('u',) + tuple(fields))
        if kind == 's':
            number = rng.randrange(3)
            if number:
                state = prover_digest(lambda y: y[:2] == ('s', number - 1))
            else:
                state = FORMAT_DIGEST
            if number == 1:
                data = prover_digest(lambda y: y[0] == 'u')
            else:
                data = random_value()
            nonce = random_value()
            query(('s', number, state, data, nonce))

    # fact (2): prefixes read at placement are still the same
    breaches += ['(2)' for step in prefix_at_placement if prefix_at_placement[step] != read_prefix(step)]

    def entries_starting(*head):
        return [y for y in order if y[: len(head)] == head]

    # every chain the verifier would accept, and every column it would open
    openings = 0
    for step0 in entries_starting('s', 0, FORMAT_DIGEST):
        for step1 in entries_starting('s', 1, digest[step0]):
            for step2 in entries_starting('s', 2, digest[step1]):
                if not placed[step2] or prefix_at_placement[step2][0] != (step0[3], step1[3], step2[3]):
                    breaches.append('(4)')
                    continue
                for point in range(8):
                    digit = point & ((step0[3] & 1) | 6)
                    offset = lower_offset_for(digit)
                    for upper in entries_starting('u'):
                        for lower in entries_starting('l', offset):
                            for last in entries_starting('c', digit, 1):
                                for first in entries_starting('c', digit, 0):
                                    if (
                                        digest[upper] == step1[3]
                                        and digest[lower] == upper[1 + UPPER_OFFSETS.index(offset)]
                                        and digest[last] == lower[2 + LOWER_DIGITS[offset].index(digit)]
                                        and digest[first] == last[3]
                                    ):
                                        openings += 1
                                        if prefix_at_placement[step2][1][point] != first[3:5] + (last[4],):
                                            breaches.append('read')
    return openings, breaches


def play_format_games():
    for mutation in (None, 'erase', 'nolink', 'nodig', 'nowin'):
        rng = random.Random(7)
        total_openings = runs_with_breach = 0
        kinds = set()
        for _ in range(6000 if mutation is None else 1500):
            openings, breaches = run_game(rng, mutation, 44)
            total_openings += openings
            runs_with_breach += bool(breaches)
            kinds |= set(breaches)
        print(
            mutation or 'unchanged',
            'openings',
            total_openings,
            'runs with a breach',
            runs_with_breach,
            sorted(kinds),
            flush=True,
        )


def simulate_squeezes():
    """Grinding with g bits, bad share e0 of squeezed challenges, c calls in all."""
    rng = random.Random(1)
    grinding_bits, bad_share, calls, trials = 4, 1 / 64, 48, 20000
    for free in (0, 1):
        wins = 0
        for _ in range(trials):
            used = 0
            won = 0
            while used < calls and not won:
                used += 1
                if rng.random() < 2**-grinding_bits:
                    # grinding passed; squeeze, and retry only if the byte is free
                    while used < calls and not won:
                        used += 1
                        won = rng.random() < bad_share
                        if not free:
                            break
            wins += won
        print(
            'free squeeze byte' if free else 'tied squeeze',
            wins / trials,
            'bound c*eps',
            calls * bad_share / 2**grinding_bits,
        )


def main():
    play_format_games()
    simulate_squeezes()


if __name__ == '__main__':
    main()
