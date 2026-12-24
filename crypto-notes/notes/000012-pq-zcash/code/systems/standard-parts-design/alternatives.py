"""E.9 to E.11: other ways to bind the key, removing the uncommitted layer, and SLH-DSA."""
from math import ceil

WORDS, ROWS = 208, 192          # words and bit constraints that a block of the region holds (G.8)
REGION_WORDS, REGION_ROWS = 44636, 17828    # one check (E.2, E.12)
KEY, SEAT = 784, 8


def region(words, rows):
    return ceil(max(words / WORDS, rows / ROWS))


def blake3_calls(size):
    return ceil(size / 64) + ceil(size / 1024) - 1


base = region(REGION_WORDS, REGION_ROWS)
check = KEY + base + SEAT
print(f"a check: {KEY} + {base} + {SEAT} = {check} blocks")

print("E.9: blocks for the key, and the change in a check")
head, exp = 8 + 32 + 64, 8 * 8 * 4 * 23 * 8
assert blake3_calls(head + exp) == KEY
for name, rounds in (("SHAKE128", 24), ("twelve rounds", 12)):
    # A round commits 25 words and takes 25 constraints. Exp is in the region already.
    perms = (head + exp) // 168 + 1
    extra = perms * rounds * 25
    alone = ceil(extra / ROWS)
    joint = region(REGION_WORDS + extra, REGION_ROWS + extra) - base
    for how, blocks in (("in blocks of their own", alone), ("using the region's spare constraints", joint)):
        print(f"  {name}, {perms} permutations, {how}: {blocks} blocks, {(blocks - KEY) / check:+.0%}")
form_x = 1310 - base + 1        # the region of form X of the lemmas on the check, and one call for the digest
print(f"  expansion in the lanes: {form_x} blocks, {(form_x - KEY) / check:+.1%}")
print(f"  one matrix for all keys: {blake3_calls(head + exp // 8)} blocks")

print("E.10: committing the ten gate values")
# Groups of 64 equations, over F (three words a value) or over K (one word).
# Each of z_0..z_6 and c takes three transform stages over F and four groups over K,
# each v_i four stages over F, and each row of the matrix 4 * 6 groups over K.
over_F, over_K = 8 * 3 + 8 * 4, 8 * 4 + 8 * 4 * 6
assert over_F + over_K == 280
words = 64 * 10 * (3 * over_F + over_K)
blocks = ceil(words / WORDS)
print(f"  {over_F} groups over F, {over_K} over K: {words} words, {blocks} blocks, {(check + blocks) / check:.1f} times the check")

print("E.10: one layer of degree 40, at r = 3")
e, ng = 16, 14
ex = e - ng
two = 5 * e + 10 + 8 * (4 + ex) + 6 * (e - ex) + 9      # X1, X2, X3, merged rounds, slots
one = 40 * ex + 38 * (e - ex) + 10 * 9                  # rounds, and every gate's nine slots
more = one - two
print(f"  elements sent: {two} now, {one} then: {24 * more / 1000:.1f} kB more")
print(f"  verifier: {ceil(3 * more / 8)} more hash calls, {3 * more / 8 / 2082:.1%} of 2,082")
# Products in F for one pair of equations in a round. A gate has four products uv
# and three to join them, at each point where it is evaluated.
now = 5 * 8 + 10 * 8 * 7                # layer 1 at 5 points, layer 2 at 8 points
low = 10 * 9 * 7 + 40 * 8               # gates at 9 points, extended at no cost, joined at 40
high = low + 10 * 4 * 32 // 3           # four additive transforms of size 16 a gate; a constant of K costs a third
lane = 0.14                             # seconds in the product lane (E.8)
for total in (0.46, 0.47):
    print(f"  time at {total} s: {lane * (low / now - 1) / total:+.0%} to {lane * (high / now - 1) / total:+.0%}")

print("E.11: SLH-DSA-SHAKE, one check (FIPS 205, Table 2)")
PER = (23 * 25 + 4 + 4) / ROWS          # four output words, and four for a selector
print(f"  {PER:.2f} blocks a permutation")
n, chains, w = 32, 67, 16


def sponge(size):
    return size // 136 + 1


def layer_steps():
    """Distribution of the steps that the verifier walks in one WOTS+ signature."""
    csum = {0: 1.0}
    for _ in range(64):
        nxt = {}
        for s, pr in csum.items():
            for d in range(w):
                nxt[s + d] = nxt.get(s + d, 0) + pr / w
        csum = nxt
    out = {}
    for s, pr in csum.items():      # s is both the checksum and the steps on the 64 chains
        t = s + sum(w - 1 - (s >> k & 15) for k in (8, 4, 0))
        out[t] = out.get(t, 0) + pr
    return out


one_layer = layer_steps()
for name, d, hp, a, k, budget in (("256f", 17, 4, 9, 35, 9600), ("256s", 8, 8, 14, 22, 4870)):
    fixed = sponge(3 * n + 8 + 32) + k * (1 + a) + sponge(64 + k * n) + d * (sponge(64 + chains * n) + hp)
    full = fixed + d * chains * (w - 1)
    dist = {0: 1.0}
    for _ in range(d):
        nxt = {}
        for s, pr in dist.items():
            for t, qr in one_layer.items():
                nxt[s + t] = nxt.get(s + t, 0) + pr * qr
        dist = {s: pr for s, pr in nxt.items() if pr > 1e-18}
    mean = fixed + sum(s * pr for s, pr in dist.items())
    print(f"  {name}: full chains {full} permutations, {full * PER:.0f} blocks; mean {mean:.0f}")
    for miss in (0.5, 0.01, 0.001):
        acc = 0
        for s in sorted(dist, reverse=True):
            acc += dist[s]
            if acc > miss:
                break
        print(f"    budget exceeded by at most {miss:.1%} of signatures: {fixed + s}, {(fixed + s) * PER:.0f} blocks")
    over = sum(pr for s, pr in dist.items() if fixed + s > budget)
    print(f"    a budget of {budget} ({budget * PER:.0f} blocks) is exceeded by {over:.1%}")
    if name == "256s":
        sha2_steps = next(s for s in sorted(dist) if sum(pr for t, pr in dist.items() if t > s) <= 0.01)
    leaf = chains * w + sponge(64 + chains * n)
    keygen = 2**hp * leaf + 2**hp - 1
    sign = d * keygen + k * (2 * 2**a + 2**a - 1) + sponge(64 + k * n)
    print(f"    KeyGen {keygen}, Sign {sign} permutations; twice, at 13,700 cycles: {2 * (keygen + sign) * 13700 / 1e9:.0f} billion")

print("E.11: SLH-DSA-SHA2-256s, one check, an estimate")
# One constraint on 64 bits for each addition or AND (one AND each for Ch and Maj); 32-bit words go two to a constraint.
sha256 = (7 * 64 + 3 * 48 + 8 + 2 * 64) / 2 / ROWS
sha512 = (7 * 80 + 3 * 64 + 8 + 2 * 80) / ROWS


def md(size):       # compressions of SHA-512 on an input of this size
    return ceil((size + 17) / 128)


d, hp, a, k = 8, 8, 14, 22
calls256 = sha2_steps + k + 1       # chain steps, FORS leaves and the block that holds PK.seed
calls512 = k * a + d * hp + md(22 + k * n) + d * md(22 + chains * n) + md(3 * n + 34) + md(2 * n + 64 + 4) + 1
size = calls256 * sha256 + calls512 * sha512
print(f"  blocks a compression: SHA-256 {sha256:.1f}, SHA-512 {sha512:.1f}")
print(f"  {calls256} and {calls512} compressions at the 99% budget: {size:.0f} blocks; three take {3 * size:.0f} of {2**15}")
