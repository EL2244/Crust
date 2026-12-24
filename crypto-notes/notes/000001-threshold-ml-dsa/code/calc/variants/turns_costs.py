"""Graupel with tokens and by turns: the rows of the token, bytes, rounds and work, beside the other forms of Graupel.

Run: python3 turns_costs.py
Rates of fit come from turns_attempts.out. Controls: the formulas return the printed bytes of Graupel and of its form with
two shared keys, and a token that is one place shorter misses its level. Requests are not counted.
In parts 2 and 3 a later signature finds the next block ready, so rounds and bytes after the message leave out the steps of a block.
Work counts the evaluation of blocks alone, at the benchmark's row for a block on eight threads.
"""
import json
from math import ceil, comb, erfc, log2, sqrt
from pathlib import Path

from _token import LEVEL, MISS, ZERO, counted, refused, search, test, token

ACCEPT, SIGMA_F = 0.504802, 2.00172  # graupel/attempts.out
FIT = {2: (9, 0.9951), 3: (9, 0.9912), 4: (10, 0.9967), 5: (10, 0.9960), 7: (10, 0.9941), 9: (10, 0.9917), 13: (10, 0.9843),
       17: (11, 0.9942), 34: (12, 0.9921), 50: (12, 0.9834), 67: (12, 0.9672), 128: (14, 0.8632)}  # size of the crew: bits for w, chance to fit
OLD = {2: 1.984, 3: 1.984, 4: 1.984, 5: 1.984, 7: 1.984, 9: 1.985, 13: 1.986, 17: 1.987, 34: 1.995, 50: 2.007, 67: 2.028, 128: 2.297}
kb = lambda x: f"{x / 1e3:.1f}"
lock = lambda t: ceil(7 * (token(t)[0] * t + ZERO) / 8)
symbol = lambda t: 4 if t <= 8 else 3 if t <= 32 else 2
old_lock = lambda t: ceil(11 * ceil(256 / symbol(t)) * t / 8)
guard = lambda t: next(g for g in range(4, 10) if 1280 * erfc((2 ** (g - 1) - 0.5) / sqrt(2 * t) / SIGMA_F) < 2.0**-12)

print("1. Rows: size of the crew, bits for w, guard on z, places of a token, bound, log2 of a guess, bytes of the lock with tokens and of the lock of the main form")
for t in FIT:
    places, bound, level = token(t)
    print(f"   {t}: {FIT[t][0]}, {guard(t)}, {places}, {bound}, {level:.1f}, {lock(t)}, {old_lock(t)}")
worst = max(token(t)[2] for t in range(2, 129))
print(f"   over all counts from 2 to 128: a guess passes with 2^{worst:.2f} at most; at most {max(token(t)[0] * t + ZERO for t in range(2, 129))} places;",
      f"the {ZERO} empty places need the bound {max(test(t, ZERO)[0] for t in range(2, 129))} and mislead with 2^{test(128, ZERO)[1]:.0f} at 128")
print("   largest crew for each guard:", {g: max(t for t in range(2, 129) if guard(t) == g) for g in (5, 6, 7, 8)})
print("   lock for a crew of 9 by bits a place:", {b: ceil(b * (token(9, b)[0] * 9 + ZERO) / 8) for b in (6, 7, 8, 9)})
assert worst <= -LEVEL and test(9, token(9)[0] - 1)[1] > -LEVEL
assert all(counted(t, *token(t)[:2]) << LEVEL <= 128 ** token(t)[0] for t in range(2, 129)) and counted(9, 45, 1632) << LEVEL > 128**45
print(f"   counted in integers, each row keeps 2^-{LEVEL}; with each draw rounded to an integer a true pass is refused with 2^{max(refused(t, *token(t)[:2]) for t in range(2, 129)):.2f} at most")
assert all(search(t)[:2] == token(t)[:2] for t in (2, 3, 9, 17, 67))  # the search for the least number of places returns the rows
sets_of = lambda k: [k] * (7 // k) + [7 % k] * (7 % k > 0)


def main_form(t, k=1, asked=False):
    """Graupel as specified, or with the response on request: sent, received, rounds, blocks."""
    sets, miss = sets_of(k), 1 - 1 / OLD[t]
    signed = sum(1 - miss**s for s in sets)
    responses = signed * OLD[t] * ACCEPT if asked else 7
    sent = 176 + 7 * (2752 + 54 + old_lock(t)) + 32 * (t - 1) * len(sets) + responses * 4960
    return sent / signed, (112 * t + 7 * (112 * t + 2688 + 5) + asked * responses) / signed, (3 * len(sets) + asked * responses) / signed, 1 / signed


def crew(t, exact=False, k=1, gate_key=False):
    """With tokens. A set of k attempts takes three rounds, and one more for each passed attempt until one signs."""
    bits, fit = FIT[t]
    fit *= 1 - t * MISS
    sets = sets_of(k)
    signed = sum(1 - (1 - ACCEPT * fit) ** s for s in sets)
    passes = signed / fit
    opening, back = (7 * 95, 7 * 53) if gate_key else (7 * 112 + 32 * (t - 1) * len(sets), 7 * 112 * t)
    sent = 176 + opening + 7 * (192 * bits + 6 + lock(t)) + passes * (3680 if exact else 160 * (23 + guard(t)))
    back += 112 * t + 7 * (192 * bits + 5) + passes * (1 + ceil(7 * token(t)[0] / 8))
    return sent / signed, back / signed, (3 * len(sets) + passes) / signed, 1 / signed


def opened_lock(t, exact=False):
    """The lock has no token. Its shares are committed, summed and then opened to all, in one more round."""
    bits, fit = FIT[t]
    attempts, body = 1 / (ACCEPT * fit), ceil(7 * token(t)[0] / 8)
    sent = attempts * (176 / 7 + 112 + 192 * bits + 32 * (t - 1) + 6 + 112 + body) + (3680 if exact else 160 * (23 + guard(t))) / fit
    return sent, attempts * (112 * t / 7 + 112 * t + 192 * bits + 5 + 64 + body) + (1 + 112 * t) / fit, 4 * attempts + 1 / fit, attempts / 7


def two_keys(t, levers=False):
    """The form with a shared gate key and one unlock key, as printed, or with the response on request and fewer bits for w."""
    bits, attempts = (FIT[t][0], 1 / (ACCEPT * FIT[t][1])) if levers else (14, OLD[t])
    responses = attempts * ACCEPT if levers else attempts
    return (attempts * (176 / 7 + 192 * bits + 95 + 6 + ceil(11 * ceil(2816 / symbol(t)) / 8)) + responses * 4960,
            attempts * (112 * t / 7 + 192 * bits + 53 + 5), 3 * attempts + levers * responses, attempts / 7)


def checked(t, levers=False):
    """The checked form, from its printed row. The levers take the same bits off w and z."""
    sent, back, rounds = {3: (11.9e3, 8.2e3, 8.9), 17: (12.8e3, 18.0e3, 8.9), 67: (16.4e3, 54.1e3, 9.1), 128: (23.0e3, 110.6e3, 10.3)}[t]
    if levers:
        more, cut = 1 / (ACCEPT * FIT[t][1] * OLD[t]), OLD[t] * 192 * (14 - FIT[t][0])
        return more * (sent - cut - OLD[t] * ACCEPT * 160 * (8 - guard(t))), more * (back - cut), more * rounds, 0
    return sent, back, rounds, 0


assert [kb(main_form(t)[0]) for t in (3, 17, 67, 128)] == ["16.1", "20.5", "44.0", "79.0"] and kb(main_form(17)[1]) == "9.7" and kb(main_form(17, 2)[0]) == "25.6"
assert [kb(two_keys(t)[0]) for t in (3, 17)] == ["17.3", "18.0"]
print("\n2. All but one signer corrupt, at 3 of 5, 17 of 25, 67 of 100 and 128 of 128: kB sent; kB received; rounds")
for name, form in (("main form", main_form), ("main form, two attempts at once", lambda t: main_form(t, 2)), ("response on request", lambda t: main_form(t, 1, True)),
                   ("tokens", crew), ("tokens, two attempts at once", lambda t: crew(t, k=2)), ("tokens, three at once", lambda t: crew(t, k=3)),
                   ("tokens, exact response", lambda t: crew(t, True)), ("tokens and the shared gate key", lambda t: crew(t, gate_key=True)),
                   ("the lock opened to all", opened_lock), ("two shared keys", two_keys), ("two shared keys, on request and fewer bits", lambda t: two_keys(t, True)),
                   ("checked form", checked), ("checked form, fewer bits", lambda t: checked(t, True))):
    print(f"   {name}: " + " | ".join(f"{kb(x[0])}; {kb(x[1])}; {x[2]:.1f}" for x in map(form, (3, 17, 67, 128))))
print(f"   2 of 3 and 7 of 10: main form {kb(main_form(2)[0])}, {kb(main_form(7)[0])}; tokens {kb(crew(2)[0])}, {kb(crew(7)[0])}")
asked = main_form(17, 1, True)[0]
print(f"   step by step at 17 of 25: {kb(main_form(17)[0])}; on request {kb(asked)}; tokens {kb(asked - OLD[17] * (old_lock(17) - lock(17)))};",
      f"fewer bits {kb(crew(17)[0])}; exact {kb(crew(17, True)[0])}; blocks {main_form(17)[3]:.3f} and {crew(17)[3]:.3f}, two at once {crew(17, k=2)[3]:.3f}")
def first(t):
    """A batch of seven for one signature: four attempts at once, then three."""
    miss, online = 1 - ACCEPT * FIT[t][1], lambda k: 32 * (t - 1) + k * (54 + lock(t))
    return (176 + 7 * (64 + 192 * FIT[t][0]) + online(4) + miss**4 * online(3)) / (1 - miss**7) + 160 * (23 + guard(t)) / FIT[t][1]


after = lambda t: crew(t)[0] - crew(t)[3] * (176 + 7 * (64 + 192 * FIT[t][0]))
print(f"   a first signature, four attempts at once: {kb(first(17))} kB in a crew of 17, {kb(first(9))} at 9; after the message {kb(after(17))} and {kb(after(9))} kB")


rows = map(json.loads, (Path(__file__).resolve().parents[3] / "benchmarks/rows/graupel-fhe.jsonl").open())
BLOCK = next(r["value"] / 1e3 for r in rows if r["what"] == "cpu-block" and r["setting"]["threads"] == 8)


def turns(f, online, c):
    """Means over a rotation of crews of f + 1 among the holders that are online. A signer outside the crew sends approvals,
    and sends them again when a batch ends on a failed attempt and the message meets a new crew."""
    share, asked = (f + 1) / online, 1 + (1 - ACCEPT * FIT[f + 1][1]) * c[3]
    return f"{kb(c[0])}; {32 * (f + 1)}; {kb(share * c[0] + (1 - share) * 32 * (f + 1) * asked)}; {kb(share * c[1])}; {c[2]:.1f}; {share * c[3] * BLOCK:.1f}"


print("\n3. By turns: a member of the crew kB; an approver B; mean kB sent; mean kB received; rounds; mean core-seconds in blocks")
for t, n, f, online in ((3, 5, 1, 3), (5, 7, 2, 5), (7, 10, 3, 7), (9, 13, 4, 9), (17, 25, 4, 17), (17, 25, 8, 17), (17, 25, 8, 25), (67, 100, 33, 67),
                        (2, 3, 1, 3), (3, 5, 2, 5), (7, 13, 6, 13), (13, 25, 12, 25), (50, 99, 49, 99)):
    print(f"   {t} of {n}, f = {f}, {online} online: strings {turns(f, online, main_form(f + 1))} | tokens {turns(f, online, crew(f + 1))}"
          f" | exact {turns(f, online, crew(f + 1, True))} | two at once {turns(f, online, crew(f + 1, k=2))}")
c = crew(13)
print(f"   an approver answers {1 + (1 - ACCEPT * FIT[9][1]) * crew(9)[3]:.2f} times per signature; in a resharing at 17 of 25 an old party sends {17 * 323400 / 1e6:.1f} MB of points with f = 8, against {9 * 323400 / 1e6:.1f} MB in the main form")
print("   a member receives, in kB:", ", ".join(f"{kb(crew(t)[1])} in a crew of {t}" for t in (5, 9, 13)))
print(f"   13 of 25, twelve helpers in every crew: a signer {kb(c[0] / 13 + 12 / 13 * 416 * (1 + (1 - ACCEPT * FIT[13][1]) * c[3]))} kB and {c[3] * BLOCK / 13:.1f} core-seconds, a helper {kb(c[0])} kB and {c[3] * BLOCK:.1f}")
print(f"   the lock opened to all, in a crew of nine: {kb(opened_lock(9)[0])} kB, exact {kb(opened_lock(9, True)[0])}; means {turns(8, 17, opened_lock(9))} | exact {turns(8, 17, opened_lock(9, True))}")
print(f"   main form: {main_form(17)[3] * BLOCK:.1f} core-seconds; at 13 signers {kb(main_form(13)[0])} kB")
print(f"   a block takes {BLOCK:.1f} core-seconds, so a member works", ", ".join(f"{crew(t)[3] * BLOCK:.1f} in a crew of {t}" for t in (9, 13, 34)))
print(f"   clean sets beside eight cheaters: a crew of nine, one in {comb(25, 9) / comb(17, 9):.0f}; 17 signers, one in {comb(25, 17):,}; a crew among 17 signers that hold the eight, one in {comb(17, 9):,}")
inside = lambda x: (2 ** (2**-5.42 / 0.693147) * x) ** (4095 / 4096)
small = 2.0**-136.7 + 2.0 ** (128 - 316) + 2.0 ** (256 - 513)
for name, outside, more in (("main form", 0, 2.0**-128), ("tokens", 0, 2.0 ** (60 - LEVEL)), ("tokens, by turns", 2.0**-128, 2.0 ** (60 - LEVEL)), ("strings, by turns", 2.0**-128, 2.0**-128)):
    bound = 2.0**-130.9 + outside + inside(small + more)
    print(f"   all advantages zero, 2^128 queries, {name}: 2^{log2(bound):.2f}; with the seeded key 2^{log2(bound + 2.0**-128 / 0.9926):.2f}")
