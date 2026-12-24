"""Holes under three rules for substitutes (Appendix G): a directed miner, and random releases at a small depth."""
import random
from tree import Block, Node

RULES = ("headers", "count-then-adopt", "atomic")


def show(node, top, lo, hi, bare=()):
    for h in range(lo, hi + 1):
        b = top.anc(h)
        node.body(b, proof=b not in bare)
    node.update()


def directed(rule, share, rng, fin=128, span=64, horizon=8000):
    """All honest miners are one node. The attacker keeps a heavier header chain A in view and builds a lead. It picks
    a range of A, and mines in private a chain B that forks at the range's first block. Then it shows the range by a
    substitute alone, with as much of A as the rule asks for, and after that B."""
    root = Block()
    node, a, b = Node(root, fin, substitutes=rule), root, None
    for _ in range(horizon):
        if rng.random() >= share:
            node.body(Block(node.tip))
        elif b is None:
            a = Block(a, honest=False)
            node.header(a)
        else:
            b = Block(b, honest=False)
        node.update()
        if not a.above(node.final):
            return False
        tip = node.tip.height
        if b is None and tip >= fin + 2 * span and a.height - tip >= (3 * fin if share < 0.5 else
                                                                      fin + 2 * span + 2 * (fin + 2 * span) * (1 - share) / (2 * share - 1)):
            # under the first rule the range ends above the node's tip; under the others all that is shown is lighter
            end = (tip // span + 2 if rule == "headers" else (tip - fin) // span) * span
            first = b = a.anc(end - span + 1)
        elif b is not None and b.height > max(tip, end):
            node.offered.append((first, a.anc(end)))
            show(node, a, 1, end + fin * (rule != "headers"), bare=set(a.line[first.height:end + 1]))
            show(node, b, first.height + 1, b.height)
            return node.hole()
    return False


def fuzz(rule, rng, fin=4, steps=120):
    """An attacker with most of the work mines anywhere and shows headers, bodies and substitutes at random."""
    root = Block()
    node, mine, bare = Node(root, fin, substitutes=rule), [root], set()
    for _ in range(steps):
        r = rng.random()
        if r < 0.12:
            node.body(Block(node.tip))
        elif r < 0.62:
            p = rng.choice(mine[-3:]) if rng.random() < 0.8 else rng.choice(mine)
            if rng.random() < 0.1:
                p = p.anc(rng.randint(max(0, p.height - 2 * fin), p.height))
            mine.append(Block(p, honest=False))
            if rng.random() < 0.25:
                bare.add(mine[-1])
        else:
            t = rng.choice(mine[-6:])
            if r < 0.72:
                node.header(t)
            elif r < 0.88:
                for h in range(1, rng.randint(0, t.height) + 1):
                    node.body(t.anc(h), proof=t.anc(h) not in bare)
            elif t.height >= 2:
                h = rng.randint(1, t.height - 1)
                node.offered.append((t.anc(h), t.anc(min(t.height, h + rng.randint(1, 3)))))
        node.update()
        if node.hole():
            return True, len(node.counted)
    return False, len(node.counted)


if __name__ == "__main__":
    shares, runs = (0.4, 0.55, 0.6, 2 / 3, 0.75), 100
    print(f"Directed miner, fin = 128, ranges of 64, at most 8,000 blocks: runs of {runs} with a hole")
    print("  share           " + "".join(f"{s:7.2f}" for s in shares))
    for rule in RULES:
        rng = random.Random(1)
        print(f"  {rule:16}" + "".join(f"{sum(directed(rule, s, rng) for _ in range(runs)):7}" for s in shares))
    runs = 5000
    print(f"Random releases, fin = 4: runs of {runs} with a hole; substitutes counted")
    for rule in RULES:
        rng = random.Random(2)
        out = [fuzz(rule, rng) for _ in range(runs)]
        print(f"  {rule:16}{sum(h for h, _ in out):7}{sum(c for _, c in out):7}")
