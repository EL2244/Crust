#!/usr/bin/env python3
"""layout_facts.py IMAGE : facts about a circuit file that the written formats fix and the test leaves open.

1. In the wallet proofs' verifiers, the constraints force every Keccak-f call to end in 0x9f and 32 zero bytes and
   fix its kind and number, and a column has the stated number of blocks.
2. In the block proof's program, every BLAKE3 call has the stated length, flags and counter.
3. The odd items have empty anchor slots.
4. Each wallet verifier starts from the digest of its format, as hashlib's SHAKE128 computes it.
Each check is repeated on a copy with one planted fault, which it must refuse.
"""
import hashlib
import struct
import sys
from collections import Counter

from circuit_file import CircuitFile, LaneProgram, SlotProgram

ALL = 2**64 - 1
TAG_LANE, OPENED = 20, 25
IV = (0xBB67AE856A09E667, 0xA54FF53A3C6EF372)
BATCH_CALL, ITEM_CALL, BATCH_CONSTANT = 0x1B00000040, 0xA00000040, 0x71700001


def view_equations(program):
    """(lane, bit, value) for each bit of a zero wire that reads a single bit of a single lane."""
    rows = {}
    for z in program.zero_wires:
        wire, constant = program.wires[z], 0
        if wire[0] == "sum" and len(wire[2]) == 1 and wire[2][0][0] == 1 and not wire[3]:
            constant, wire = wire[1], program.wires[wire[2][0][1]]
        if wire[0] != "view":
            continue
        _, m, low, high = wire
        if m not in rows:   # for each output bit, the input bits that it sums
            rows[m] = [[i for i, column in enumerate(program.maps[m]) if column >> o & 1] for o in range(128)]
        for o, inputs in enumerate(rows[m]):
            live = [i for i in inputs if (high if i >= 64 else low)]
            if len(live) == 1 and len(lanes := high if live[0] >= 64 else low) == 1:
                yield lanes[0], live[0] % 64, constant >> o & 1


def forced_bits(program):
    """lane -> (mask of forced bits, their values), by propagation through the lane constraints."""
    known = {}
    for lane, bit, value in view_equations(program):
        mask, bits = known.get(lane, (0, 0))
        known[lane] = (mask | 1 << bit, bits | value << bit)
    changed = True
    while changed:
        changed = False
        for lanes, constant in program.lane_constraints:
            for target in lanes:
                mask, bits = ALL, constant
                for other in lanes:
                    if other != target:
                        m, b = known.get(other, (0, 0))
                        mask, bits = mask & m, bits ^ b
                have, old = known.get(target, (0, 0))
                if mask & ~have:
                    known[target] = (have | mask, old | bits & mask & ~have)
                    changed = True
    return known


def keccak_tags(program):
    """Counts calls by (kind, number); None counts those whose padding, capacity or tag is not forced."""
    known, tags = forced_bits(program), Counter()
    for call in range(program.calls):
        lane = lambda i: known.get(50 * call + 2 * i, (0, 0))
        mask, tag = lane(TAG_LANE)
        ok = mask >> 32 == 2**32 - 1 and tag >> 56 == 0x9F and all(lane(i) == (ALL, 0) for i in range(21, 25))
        tags[(tag >> 32 & 255, tag >> 40 & 0xFFFF) if ok else None] += 1
    return tags


def check_wallet(name, program, blocks):
    tags = keccak_tags(program)
    numbers = lambda kind: sorted(t[1] for t in tags if t and t[0] == kind)
    steps = numbers(1)
    ok = (not tags[None] and steps == list(range(len(steps))) and all(tags[1, j] == 1 for j in steps)
          and numbers(2) == list(range(blocks)) and all(tags[2, j] == OPENED for j in range(blocks))
          and all(t[0] in (1, 2, 3, 4) for t in tags if t))
    kinds = Counter()
    for tag, count in tags.items():
        kinds[tag and tag[0]] += count
    print(f"{name}: {program.calls} calls, {tags[None]} not forced; {kinds[1]} steps, {kinds[2]} column blocks"
          f" ({len(numbers(2))} to a column), {kinds[3]} nodes, {kinds[4]} squeezes: {ok}")
    return ok


def shake_chain(kind, data, state):
    """Absorbs data in blocks of 128 bytes; each call is SHAKE128 of state, block and a 7-byte tag."""
    for j in range((len(data) + 127) // 128):
        block = data[128 * j:128 * j + 128].ljust(128, b"\0")
        state = hashlib.shake_128(state + block + (j | kind << 32).to_bytes(7, "little")).digest(32)
    return state


def format_digest(g, circuit, expanded):
    """The digest of a wallet format with shape numbers g (Lean's cid)."""
    options = 4 + 32 * (g[8] // 2 % 2 * 8 + g[8] // 8 * 2) + 512 * (g[8] // 4 % 2) + 1024 * g[12]
    head = [0x4C4E, *g[:7], max(4, g[13]), len(circuit) // 8, 24, g[7], options, *g[9:12]]
    state = shake_chain(7, struct.pack("<16Q", *head), bytes(32))
    state = shake_chain(10, expanded, shake_chain(8, circuit, state))
    return shake_chain(0, struct.pack("<2Q", len(circuit) // 8, len(expanded) // 8) if g[9] else b"", state)


def check_first_state(name, program, digest):
    known = forced_bits(program)
    first = next(c for c in range(program.calls) if known.get(50 * c + 2 * TAG_LANE, (0, 0))[1] >> 32 == 0x9F000001)
    lanes = [known.get(50 * first + 2 * i, (0, 0)) for i in range(4)]
    ok = all(mask == ALL for mask, _ in lanes) and struct.pack("<4Q", *(bits for _, bits in lanes)) == digest
    print(f"{name}: first state is {digest.hex()}: {ok}")
    return ok


def check_batch_calls(name, program):
    calls = Counter(tuple(map(int, program.call_constants[p // 8])) for p in program.made_calls())
    counters = {c[2] & 0xFFFF: n for c, n in calls.items() if c[3] == BATCH_CALL and c[2] >> 16 == BATCH_CONSTANT}
    items = sum(n for c, n in calls.items() if c[2:] == (0, ITEM_CALL))
    blocks = [counters.get(4 + 256 * j, 0) for j in range(8)]
    ok = (all(c[:2] == IV for c in calls) and sum(counters.values()) + items == sum(calls.values())
          and set(counters) == {1, 0x101, 2, 3, 5, 6} | {4 + 256 * j for j in range(8)}
          and len(set(blocks[:4])) == 1 and len(set(blocks[4:])) == 1
          and counters[0x101] == 1 and counters[6] == 1024 and items == 1024)
    print(f"{name}: {sum(calls.values())} calls, {len(counters)} counters, {items} item hashes;"
          f" {blocks[7]} columns of 8 blocks and {blocks[0] - blocks[7]} of 4: {ok}")
    return ok


def check_odd_items(name, program, items):
    def empty(slot):
        return (program.is_empty(program.a, slot) or program.is_empty(program.b, slot)) and program.is_empty(program.c, slot)
    full = [i for i in range(1, items, 2)
            if not (empty(4 * i + 2) and empty(4 * i + 3) and all(program.is_empty(program.d, 16 * i + j) for j in range(16)))]
    print(f"{name}: {items // 2} odd items, {len(full)} with an anchor or an index: {not full}")
    return not full


def main():
    image = CircuitFile(open(sys.argv[1], "rb").read())
    v, s, top = LaneProgram(image.section(16)), LaneProgram(image.section(15)), SlotProgram(image.section(2))
    items = 1 << image.word(11)
    good = [check_wallet("V", v, 11), check_wallet("S", s, 10),
            check_batch_calls("block proof", top), check_odd_items("block proof", top, items)]
    digests = [format_digest(image.shape(j), image.section(6 + 11 * j), image.section(7 + 11 * j)) for j in (0, 1)]
    good += [check_first_state("V", v, digests[0]), check_first_state("S", s, digests[1])]
    print("Controls, each to be refused")
    bad = [check_first_state("V against the digest of S", v, digests[1])]
    v.zero_wires = v.zero_wires[len(v.zero_wires) // 100:]
    s.lane_constraints = [c for c in s.lane_constraints if c[0] != [2 * 23]]
    top.call_constants = top.call_constants.copy()
    top.call_constants[top.made_calls()[0] // 8, 3] ^= 1 << 32
    top.a, top.b = top.a.copy(), top.b.copy()
    top.a[6], top.b[6] = top.a[2], top.b[2]
    bad += [check_wallet("V without its first zero wires", v, 11), check_wallet("S with a free capacity lane", s, 10),
            check_batch_calls("a flag changed", top), check_odd_items("an anchor at item 1", top, items)]
    sys.exit(0 if all(good) and not any(bad) else 1)


if __name__ == "__main__":
    main()
