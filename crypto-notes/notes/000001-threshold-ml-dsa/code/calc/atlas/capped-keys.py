"""Numbers for proofs/atlas-estimates.md: signers with no test, read at settings that their own notes do not print.

Run:  python3 capped-keys.py              prints the figures and checks them
      python3 capped-keys.py --controls   changes one input of each figure, and in the toy swaps the two rules and spoils
                                          the honest tag; each check must then fail

A dealt stock key in uniform shares: the loss in bits of proofs/sums.md, section 4, at nonce widths 110,000 and 12,000. A
noise helper with half of the variance leaves T - 1 signers the share 1/2 + 1/(2T) of it while it is honest, and 1/(2T)
while it is broken (ideas/test-skipped/flood-budget.md).
Nilas under a root: a session, and a new key for each 1,440 messages (code/calc/short-keys/root_costs.py), with helped
Moulin's later and first signature at 13 of 25 (code/calc/moulin/majority-costs.out). The session is that of the row up to T = 17.
Flurry: life() of short-keys/lives.py at the budget 164,900 of 25 makers, times h^2 / h_D for h = m - f honest signers and
h_D = N - f honest makers (ideas/test-skipped/flurry.md).
Nilas with others in charge of the commitment: n parties commit, and each shares a seed with every signer. One of them is
honest, so each part of a piece keeps Nilas's deviation of 9,233 (short-keys/rows.out, T = 17), and a piece is sqrt(n)
times as wide. A response takes the fewest bits that hold it by the rule of that table (z_sup of short-keys/_rows.py). A
signer sends its response and a tag of 32 bytes to each party that commits, and a party that commits sends 2,224 bytes and
a tag to each signer. A toy on 2^20 challenges plays the search on a commitment that has opened, against tags that name
the commitments alone and against tags that name the whole request.
"""
import hashlib
import importlib
import sys
from math import e, erfc, exp, log2, sqrt
from pathlib import Path

import numpy  # noqa: F401 (the modules of ../short-keys need it)

from _plain_cut import CONTROLS, check, close

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short-keys"))
flurry_life = importlib.import_module("lives").life
rows = importlib.import_module("_rows")

flurry = lambda m, f: flurry_life(((104200 if CONTROLS else 164900) * (m - f) ** 2 / (25 - f), 640, 640))[0]
printed, majority = (flurry(25, 16), flurry(17, 16)), flurry(17, 8)
print(f"Flurry: all 25 sign {printed[0]:,.0f}; 17 of 25 with 16 corrupt {printed[1]:,.0f}, with 8 corrupt {majority:,.0f}")
check("the rows of ideas/test-skipped/flurry.md return: 29,800 and 314", (round(printed[0], -2), round(printed[1])) == (29800, 314))
check("about 15,700 signatures with 8 corrupt", 15500 < majority < 15900)

LEVEL = 128 if CONTROLS else 192
per_signature = lambda share: log2(e) * 10 / 3 * 49 * (1280 / 110000**2 + 1536 / 12000**2) / share
bits_lost = lambda information: 2 * sqrt(LEVEL * information) - information
signatures = lambda bits, share: int((sqrt(LEVEL) - sqrt(LEVEL - bits)) ** 2 / per_signature(share))
life = signatures(64, 1 / 17)
helped, broken = bits_lost(149 * per_signature(1 / 2 + 1 / 34)), bits_lost(149 * per_signature(1 / 34))
print(f"stock key, signatures at 64 bits lost: T = 17 {life}, T = 13 {signatures(64, 1 / 13)}; "
      f"bits lost for 149 signatures at T = 17 with a noise helper: {helped:.1f}, broken {broken:.1f}")
check("149 signatures at T = 17", life == 149)
check("195 signatures at T = 13", signatures(64, 1 / 13) == 195)
check("23 bits with an honest helper, and 87 with a broken one", (round(helped), round(broken)) == (23, 87))

SESSION, NEW_KEY, DAY = 5144, 7837, 720 if CONTROLS else 1440
calm, served = SESSION + (NEW_KEY + 1_370_000) / DAY, 1 / (1 - exp(-(0.02 if CONTROLS else 0.01) * 13))
outages = SESSION + (NEW_KEY + 3_457_000) / served
print(f"Nilas under helped Moulin at 13 of 25: {calm / 1e3:.2f} kB in calm, {outages / 1e3:.0f} kB under outages "
      f"({served:.1f} messages per key)")
check("6.1 kB per message in calm", round(calm / 1e3, 1) == 6.1)
check("0.43 MB under outages, where a key serves 8 messages", round(outages / 1e6, 2) == 0.43 and round(served) == 8)
made = 694_000 / signatures(64, 1 / 13)
print(f"a stock key by helped Moulin's key generation at 13 of 25 (moulin/majority-costs.out), 0.69 MB over {signatures(64, 1 / 13)} signatures: {made / 1e3:.1f} kB each")
check("3.6 kB per signature for a stock key", round(made / 1e3, 1) == 3.6)

NILAS = rows.nilas(17)
PART, COMMITMENT, TAG, PASSES = rows.width(NILAS["y1"]) * (2 if CONTROLS else 1), 2224, 32, 0.991
taken = {}
for name, signers, commit, inside in (("two outsiders, 17 sign", 17, 2, 0), ("twelve helpers and one signer in turn, 13 sign", 13, 13, 1)):
    piece = PART * sqrt(commit)
    largest = rows.z_sup(piece ** 2 + 49 * rows.width(NILAS["s1"]) ** 2, rows.P65)
    bits, total = largest.bit_length() + 1, piece * sqrt(signers)
    passes = PASSES * (1 - erfc(524092 / total / sqrt(2))) ** 1280
    sent = (160 * bits + TAG * commit + inside / signers * (COMMITMENT + TAG * signers)) / passes
    taken[name] = (bits, round(sent / 1e3, 1), round((COMMITMENT + TAG * signers) / passes / 1e3, 1))
    print(f"{name}: pieces of {piece:,.0f} in {bits} bits, sum {total:,.0f}; a signer sends {sent / 1e3:.2f} kB, "
          f"a party that commits {taken[name][2]} kB")
check("3.1 kB at 19 bits beside two outsiders, who send 2.8 kB", list(taken.values())[0] == (19, 3.1, 2.8))
check("3.9 kB at 20 bits beside twelve helpers, who send 2.7 kB", list(taken.values())[1] == (20, 3.9, 2.7))


def signed(whole_request, attack=True, space=2 ** 20, calls=2 ** 12, modulus=2 ** 61 - 1, base=3 ** 30):
    """One honest outsider and one honest signer. The image of y is base * y, and the attacker never inverts it. It has w opened
    under one message and finds a request and a target with one challenge. It asks the outsider for a tag on that request, and
    shows the signer the first tag if it gets none. With no attack the signer answers the first message."""
    digest = lambda *x: int.from_bytes(hashlib.sha256(repr(x).encode()).digest(), "big")
    image = lambda y: base * y % modulus
    seed, share, index, own, opened, answered = digest("seed"), digest("share") % modulus, 1, 12345, set(), set()
    nonce = digest(seed, index) % modulus
    commitments = (digest("commit", image(nonce)), digest("commit", image(own)))
    named = lambda message: (index, commitments, message if whole_request else None)
    approval = lambda message: digest(seed, "approve", index, commitments, message)

    def outsider(message, tag):
        if index in opened or tag != approval(message):
            return None
        opened.add(index)
        return image(nonce), digest(seed, "saw", named(message))

    def signer(message, w, tag):
        if index in answered or tag != digest(seed, "saw", named(message)) or digest("commit", w) != commitments[0]:
            return None
        answered.add(index)
        return (nonce + digest(message, (w + image(own)) % modulus) % space * share) % modulus

    first, tag = outsider("first", approval("first"))
    w = (first + image(own)) % modulus
    request = target = "first"
    if attack:
        listed = {digest(("request", k), w) % space: ("request", k) for k in range(calls)}
        target = next(("target", k) for k in range(calls) if digest(("target", k), w) % space in listed)
        request = listed[digest(target, w) % space]
        tag = (outsider(request, approval(request)) or (first, tag))[1]
    elif CONTROLS:
        tag += 1
    z = signer(request, first, tag)
    return z is not None and image(z + own) == (w + digest(target, w) % space * image(share)) % modulus


print(f"toy: a signature on a message that nobody approved, with tags on the commitments alone: {signed(False)}; "
      f"on the whole request: {signed(True)}")
check("an honest session signs on tags that name the whole request", signed(True, attack=False))
check("tags on the commitments alone let the search forge", signed(CONTROLS))
check("tags on the whole request refuse it", not signed(not CONTROLS))
close()
