"""The timing rules of Sections A.4, A.9.3, A.9.5 and A.10, at every tip.

The defaults repeat every 64 blocks, so 64 tips cover all heights.
"Left" is the number of blocks from the tip to the expiry x.
"""
E = 4096
START = 64 * 1000       # any multiple of 64
TIPS = range(START, START + 64)
PROVING = range(8)      # blocks between the draw and the release


def anchor(tip):
    return 8 * ((tip - 10) // 8)


def expiry(h, G):
    return (h + G + 1) // 64 * 64 - 1


def admitted(h, x, tip, G):
    """Rule K3 at the next height, and the relay's tests on h and x."""
    return (x - G < tip + 1 <= x and h % 8 == 0 and x == expiry(h, G)
            and tip - h >= 10 and x - tip >= 24)


def minable(h, x):
    """Every stamp up to height x has an anchor that is h or holds h in its ring."""
    return 8 * ((x - 11) // 8) - h <= 256


def check(G):
    """Cases that fail, by kind, and the longest lift in a bump."""
    first = bump = no_bump = renewal = lift = 0
    for tip in TIPS:
        h = anchor(tip)
        x = expiry(h, G)
        for p in PROVING:
            first += not (admitted(h, x, tip + p, G) and minable(h, x))
            no_bump += x - (tip + p) < 32
            for later in range(tip + p, x - 31):
                new = max(k for k in range(h, anchor(later) + 1, 8) if expiry(k, G) == x)
                lift = max(lift, new - h)
                bump += any(not admitted(new, x, later + q, G) for q in PROVING)
    x = START - 1
    for release in range(x - 11, x - 6):
        for p in PROVING:
            h = anchor(release - p)
            renewal += not (expiry(h, G) == x + 64 and x - release < 12
                            and admitted(h, x + 64, release, G))
    return first, no_bump, bump, renewal, lift


print("G    first releases refused, with no room for a bump (of 512); bumps refused;"
      " renewals refused (of 40); longest lift")
for G in range(88, 161, 8):
    print(f"{G:<4} {', '.join(str(n) for n in check(G))}")

print("Blocks left at the draw of a first release")
for G in (112, 128, 144):
    left = [expiry(anchor(t), G) - t for t in TIPS]
    print(f"  G = {G}: {min(left)} to {max(left)}")

print("After G falls to G', a wait of G - G' blocks keeps the default expiry from falling:",
      all(expiry(anchor(t + G - g), g) >= expiry(anchor(t), G)
          for G in range(112, 145, 8) for g in range(112, G, 8) for t in TIPS),
      "\n  and 8 blocks less does not:",
      all(any(expiry(anchor(t + G - g - 8), g) < expiry(anchor(t), G) for t in TIPS)
          for G in range(112, 145, 8) for g in range(112, G, 8)))

G = 128
print("Tips, of 64, at which the default expiry moves within d blocks of Build")
for d in (1, 2, 4, 16, 64):
    print(f"  d = {d}: {sum(expiry(anchor(t + d), G) != expiry(anchor(t), G) for t in TIPS)}")

ages = [next(t for t in range(b, b + 64) if 8 * ((t - 11) // 8) >= b) - b for b in TIPS]
print(f"A new note can first be spent {min(ages)} to {max(ages)} blocks after its own")
close = 10 * E - 1
need = next(t for t in range(close, close + 2 * E) if expiry(anchor(t), G) // E >= 11)
print(f"A default Build needs an epoch {need - close:,} blocks after it closes")
h = anchor(1000)
print(f"At tip 1,000: h = {h}, x = {expiry(h, G)}, deadline {expiry(h, G) + 64}")
