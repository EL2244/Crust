"""Finality by depth alone (the sealed-cell rule) against finality on the heaviest known header chain (Appendix D)."""
import random
from statistics import median

from tree import Block, Node

RULES = ("depth", "heaviest")


def grow(b, n, **kind):
    for _ in range(n):
        b = Block(b, **kind)
    return b


def catch_up(rule, speed, late, rng, fin=128, behind=2000, share=0.2):
    """A node is 2,000 blocks behind. A fork from its start holds a fifth of the work. Each block that it checks
    comes from the fork with probability speed. The main chain's headers reach it after late such steps."""
    root = Block()
    main, fork = grow(root, behind), grow(root, int(behind * share / (1 - share)), honest=False)
    node, at = Node(root, fin, finality=rule), {main: 0, fork: 0}
    node.header(fork)
    for step in range(behind + fork.height):
        if step == late:
            node.header(main)
        top = fork if at[main] == behind or (at[fork] < fork.height and rng.random() < speed) else main
        at[top] += 1
        node.body(top.anc(at[top]))
        node.update()
        if node.final.height:
            return not node.final.honest
    return False


def withhold(rule, share, rng, fin, horizon=1000, skip=None):
    """An online node follows the honest miners. The attacker mines in private, shows its headers, and releases its
    blocks at the horizon, or under the depth rule at the last moment. Its first block is invalid if skip is set."""
    root = Block()
    node, private = Node(root, fin, finality=rule, skip=skip), root
    for step in range(horizon):
        if rng.random() < share:
            private = Block(private, honest=False, valid=skip is None or private is not root)
            node.header(private)
        else:
            node.body(Block(node.tip))
        node.update()
        if rule == "depth" and node.tip.height == fin:
            break
    for h in range(1, private.height + 1):
        node.body(private.anc(h))
    node.update()
    return node.deepest, node.tip.above(private.anc(min(1, private.height))) and not private.anc(min(1, private.height)).valid


if __name__ == "__main__":
    runs = 200
    print(f"Catching up, fin = 128: runs of {runs} captured by the lighter fork")
    speeds = (0.25, 0.5, 0.55, 0.75, 0.9)
    print("  share of the node's checking   " + "".join(f"{s:6}" for s in speeds))
    for rule, late in (("depth", 0), ("heaviest", 0), ("heaviest", 100), ("heaviest", 300)):
        rng = random.Random(1)
        print(f"  {rule:9} headers after {late:3} steps" + "".join(
            f"{sum(catch_up(rule, s, late, rng) for _ in range(runs)):6}" for s in speeds))
    print(f"Withholding for 1,000 blocks: runs of {runs} that undo a block more than fin deep; median and largest depth undone")
    for fin in (16, 128):
        for rule in RULES:
            row = ""
            for share in (0.4, 0.5, 0.6):
                rng = random.Random(2)
                d = [withhold(rule, share, rng, fin)[0] for _ in range(runs)]
                row += f" | {share}: {sum(x > fin for x in d):3} {median(d):5.0f} {max(d):4}"
            print(f"  fin = {fin:3}, {rule:9}{row}")
    print(f"A node that skips evidence under 128 headers: runs of {runs} that accept an invalid block, fin = 128")
    for rule in RULES:
        row = ""
        for share in (0.4, 0.5, 0.6):
            rng = random.Random(3)
            row += f" | {share}: {sum(withhold(rule, share, rng, 128, skip=128)[1] for _ in range(runs)):3}"
        print(f"  {rule:9}{row}")
