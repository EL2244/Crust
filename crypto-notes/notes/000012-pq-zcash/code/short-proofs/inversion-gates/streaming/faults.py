# python3 faults.py > faults.out : misuses and faults of the streamed prover, on the emulated Cortex-M4 firmware (Section F).
# Runs after build.sh. A run "gives x" if the host computes x from the request and the released bytes alone.
import ctypes as ct, collections, multiprocessing, os, random, struct, subprocess
from emulate import mk
from core import LR, SKIP

INPUT, PORT, TAG_BITS, STEPS = 0x60000000, 0x40000000, 14, 10**9


def image(name, *flags):
    """One more firmware image. A second string of flags names the build whose digest it carries."""
    subprocess.check_call(['sh', 'build.sh', 'image', name, *flags])
    return name


def symbols(elf):
    rows = [l.split() for l in subprocess.check_output(['llvm-nm', '-n', elf], text=True).splitlines()]
    rows = [(int(a, 16) & ~1, name) for a, _, name in rows if name[0] != '$']
    return {name: (a, b) for (a, name), (b, _) in zip(rows, rows[1:] + [(0, '')])}


host = ct.CDLL('./recover.so')
WORDS = host.words()
ONE, TWO = 'pass1.elf', 'pass2.elf'
VARIANT = image('variant.elf', '-DPROT=0 -DVARIANT=1')
MISNAMED = image('misnamed.elf', '-DPROT=0 -DVARIANT=1', '-DPROT=0')
LAX = image('lax.elf', '-DPROT=1 -DLAX')
SHORT = image('short-tag.elf', '-DPROT=1 -DTAG0=%d -DTAG1=0' % (2**TAG_BITS - 1))
SYM = {e: symbols(e) for e in (ONE, TWO, SHORT)}


def skip(uc):
    return SKIP


def flip(uc, address, bit):
    uc.write(address, bytes([uc.read(address, 1)[0] ^ 1 << bit]))


def run(elf, seed, request, rnd, before=None, at=(), on_mark=None):
    """The bytes released. The request is k0, id and message, of which the device is given the last two.
    before(uc) acts before the start; at holds (address, occurrence, action), where
    occurrence 0 means every time; on_mark(uc, number, value) is called at the firmware's marks."""
    uc, entry, _ = mk(elf)
    uc.c.lenient = 1
    uc.write(INPUT, seed + request[16:] + rnd)
    out, marks = [], [0]

    def port(address, value):
        if address > PORT + 8: return
        if address & 4:
            out.append(value)
            if len(out) > 2 * WORDS: uc.stop()
            return
        marks[0] += 1
        if value >= 98: uc.stop()
        elif on_mark: on_mark(uc, marks[0], value)

    def trigger(occurrence, action):
        seen = [0]
        def hook(address):
            seen[0] += 1
            if occurrence in (0, seen[0]): return action(uc)
        return hook

    uc.port(PORT, 4096, port)
    for address, occurrence, action in at:
        uc.hook(address, trigger(occurrence, action))
    if before: before(uc)
    uc.run(entry, steps=STEPS)
    return struct.pack('<%dI' % len(out), *out)


def inputs(g):
    seed, k0 = g.randbytes(32), ct.create_string_buffer(16)
    host.key0(seed, k0)
    return seed, k0.raw + g.randbytes(48), g.randbytes(32)


def secret(seed):
    x = ct.create_string_buffer(16)
    host.secret(seed, x)
    return x.raw


def gives_x(seed, request, clean, other):
    x = ct.create_string_buffer(16)
    return len(other) >= 4 * WORDS and host.two_openings(request, clean, other, x) == 1 and x.raw == secret(seed)


def outcome(seed, request, clean, other):
    if other == clean: return 'same proof'
    if len(other) < 4 * WORDS: return 'no proof'
    header = 'other header' if other[:32] != clean[:32] else 'same header'
    return 'other proof (%s) %s' % (header, 'gives x' if gives_x(seed, request, clean, other) else 'without x')


# Misuses without a fault

def two_builds(t):
    """The second build changes a label of the chain, and carries the digest of the first build or its own."""
    seed, request, rnd = inputs(random.Random(t))
    clean = run(ONE, seed, request, rnd)
    return [gives_x(seed, request, clean, run(e, seed, request, rnd)) for e in (MISNAMED, VARIANT)]


def changed_request(t):
    """The host changes the message during a run. The lax firmware reads it twice in each pass, with mark 7 between."""
    g = random.Random(t)
    seed, request, rnd = inputs(g)
    other = g.randbytes(32)
    swap = lambda uc, number, value: value in (1, 7) and uc.write(INPUT + 48, other if value == 7 else request[32:])
    lax = run(LAX, seed, request, rnd, on_mark=swap)
    out = run(TWO, seed, request, rnd, on_mark=lambda uc, number, value: uc.write(INPUT + 48, other))
    return gives_x(seed, request, run(LAX, seed, request, rnd), lax), out == run(TWO, seed, request, rnd)


# One pass: a fault and a replay

def one_pass(t):
    """One bit of RAM flipped at one of the firmware's marks."""
    g = random.Random(t)
    seed, request, rnd = inputs(g)
    when, address, bit = g.randrange(2, 38), g.randrange(SYM[ONE]['TB'][0], SYM[ONE]['IX'][0] + 408), g.randrange(8)
    out = run(ONE, seed, request, rnd, on_mark=lambda uc, number, value: number == when and flip(uc, address, bit))
    return outcome(seed, request, run(ONE, seed, request, rnd), out)


# Two passes, first failure: ineffective faults

def slicing_sites():
    """For each bit of x, an instruction and its occurrence in the routine that slices x into bit planes, such that
    skipping it changes the result exactly when the bit is 1. Found on known inputs."""
    start, end = SYM[TWO]['bs']
    g, scratch = random.Random(0), 0x20008000
    keys = [g.randbytes(16) for _ in range(16)]

    def call(x, site=None):
        uc, _, _ = mk(TWO)
        uc.write(scratch, x)
        uc.r[0], uc.r[1], uc.r[2], uc.r[LR] = scratch + 64, scratch, scratch, end | 1
        seen = collections.Counter()
        def hook(address):
            seen[address] += 1
            if site == (address, seen[address]): return SKIP
        for address in range(start, end, 2): uc.hook(address, hook)
        if uc.run(start, end, 20000) not in ('reached', 'limit'): return None, seen
        return uc.read(scratch + 64, 32), seen

    clean = [call(x)[0] for x in keys]
    bit_with = {tuple(x[b // 8] >> b % 8 & 1 for x in keys): b for b in range(128)}
    effect = lambda site: tuple(int(call(x, site)[0] != c) for x, c in zip(keys, clean))
    more = [(x, call(x)[0]) for x in (g.randbytes(16) for _ in range(64))]
    confirmed = lambda site, b: all((call(x, site)[0] != c) == x[b // 8] >> b % 8 & 1 for x, c in more)
    sites, counts = {}, call(keys[0])[1]
    for address, n in counts.items():
        if effect((address, 1)) in bit_with:
            for k in range(1, n + 1):
                e = effect((address, k))
                if e in bit_with and bit_with[e] not in sites and confirmed((address, k), bit_with[e]): sites[bit_with[e]] = address, k
    return sites, counts


def refusals(job):
    """One skip in the second pass of each run, with a new message and new randomness. Only reply or abort is read."""
    t, sites, counts = job
    g = random.Random(t)
    seed, request, _ = inputs(g)
    calls = 13 + 12  # earlier calls of the routine: 12 for keys and 1 for x in the first pass, 12 for keys in the second
    x = 0
    for b, (address, k) in sites.items():
        out = run(TWO, seed, request[:32] + g.randbytes(32), g.randbytes(32), at=[(address, calls * counts[address] + k, skip)])
        x |= (len(out) < 4 * WORDS) << b
    return x.to_bytes(16, 'little') == secret(seed)


# Second failure: lasting faults

def lasting(job):
    t, low, high = job
    g = random.Random(t)
    seed, request, rnd = inputs(g)
    address, bit = g.randrange(low, high), g.randrange(8)
    out = run(TWO, seed, request, rnd, before=lambda uc: flip(uc, address, bit))
    return outcome(seed, request, run(TWO, seed, request, rnd), out)


# Third failure: a short public tag

def short_tag(t):
    """A bit of the state is flipped before the last round of the second pass. The false header is released if its tag
    matches, and the host chooses messages offline so that it does for one guess of the difference."""
    g = random.Random(t)
    seed, request, rnd = inputs(g)
    header = run(SHORT, seed, request, rnd)[:32]
    guesses = sorted({host.sbox(s) ^ host.sbox(s ^ 1) for s in range(256)})
    found, runs, tries = bytearray(16), 0, 0
    for n in range(16):
        lane = 8 * (n & 3) + 2 * (n >> 2)
        fault = lambda uc: flip(uc, uc.r[1] + lane // 8, lane % 8)
        for d in guesses:
            chosen = ct.create_string_buffer(request, 64)
            tries += host.match_tag(chosen, header, n, d, 2**TAG_BITS - 1)
            out = run(SHORT, seed, chosen.raw, g.randbytes(32), at=[(SYM[SHORT]['inv'][0], 20, fault)])
            runs += 1
            if out:
                found[n] = host.difference(header, out[:32], n)
                break
    x = ct.create_string_buffer(16)
    return host.last_round(request, header, bytes(found), x) == 1 and x.raw == secret(seed), runs, tries


if __name__ == '__main__':
    pool = multiprocessing.Pool(int(os.environ.get('NP', 4)))
    tally = lambda results: ', '.join('%s %d' % kv for kv in sorted(collections.Counter(results).items()))
    show = lambda *a: print(*a, flush=True)
    r = pool.map(two_builds, range(200))
    show('two builds, one digest: x in %d of 200; each its own digest: x in %d of 200' % (sum(a for a, b in r), sum(b for a, b in r)))
    r = pool.map(changed_request, range(200))
    show('two passes, message changed in a run: x in %d of 200 if it is read twice; if it is copied, output unchanged in %d' % (sum(a for a, b in r), sum(b for a, b in r)))
    show('one pass, a bit of RAM flipped, 400 replays:', tally(pool.map(one_pass, range(400))))
    sites, counts = slicing_sites()
    r = pool.map(refusals, [(t, sites, counts) for t in range(20)])
    show('two passes, aborts read after one skip a run: x in %d of 20 trials of %d faults' % (sum(r), len(sites)))
    table = SYM[TWO]['SB'][0]
    show('two passes, a lasting bit of the S-box table, 200 replays:', tally(pool.map(lasting, [(t, table, table + 256) for t in range(200)])))
    show('two passes, a lasting bit of code, 600 replays:', tally(pool.map(lasting, [(t, SYM[TWO]['_start'][0], SYM[TWO]['outw'][1]) for t in range(600)])))
    r = pool.map(short_tag, range(4))
    show('two passes, tag of %d bits: x in %d of 4 trials; mean faults %d, mean messages tried offline %d'
         % (TAG_BITS, sum(a for a, b, c in r), sum(b for a, b, c in r) // 4, sum(c for a, b, c in r) // 4))
