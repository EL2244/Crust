"""Fork choice at a pruned node (A.5, E.7 and E.8 of the sealed-cell design).

Blocks arrive as a Poisson process. Each is the attacker's with probability a and otherwise
honest. All blocks have equal work, and headers, bodies and witnesses travel with no delay.
Honest miners are holders: they extend the longest chain whose bodies they have, the first
seen in a tie. The attacker shows every header at once and decides when, if ever, to serve
the body and the witness. The node is paused while its tip is not that of the chain it
follows. Each figure is over RUNS runs of BLOCKS blocks.

Rules of the node
  naive   while a chain that finality allows is heavier than the tip and has no verdict,
          adopt no block off that chain
  follow  A.5: let K be the heaviest header chain that finality allows, in a tie one with a
          verdict and next the node's own chain; move to the checked prefix of K if it has
          more work than the tip
  base    E.3: a block counts as received once its witness is; take the heaviest such chain

Attackers
  single   mines on the honest tip and never serves
  growing  extends its own fork while that is ahead, else starts at the honest tip; never serves
  selfish  the strategy of Eyal and Sirer, with headers shown at once; a share gamma of the
           honest miners extends the attacker's block in a race
  eclipse  N3: the node's serving peers are the attacker's. They serve the attacker's fork,
           which starts at block 0, and are silent about honest blocks
"""
import random
from math import comb
from statistics import mean, median

FINAL = 128
RUNS, BLOCKS = 40, 20_000


class Block:
    __slots__ = ("parent", "height", "served", "mine")

    def __init__(self, parent, served, mine):
        self.parent, self.served, self.mine = parent, served, mine
        self.height = parent.height + 1 if parent else 0


def ancestor(b, height):
    while b.height > height:
        b = b.parent
    return b


def fork_point(x, y):
    x, y = ancestor(x, y.height), ancestor(y, x.height)
    while x is not y:
        x, y = x.parent, y.parent
    return x


class Node:
    """A pruned node. It sees all headers and can check exactly the served blocks."""

    def __init__(self, rule, genesis):
        self.rule, self.tip, self.best, self.heads = rule, genesis, 0, [genesis]

    def allowed(self, head):
        return self.best - fork_point(head, self.tip).height <= FINAL

    def checked_prefix(self, head):
        last, b, stop = head, head, fork_point(head, self.tip)
        while b is not stop:
            if not b.served:
                last = b.parent
            b = b.parent
        return last

    def see(self, block):
        self.heads = [h for h in self.heads if h is not block.parent] + [block]

    def step(self):
        """Apply the rule. Returns the head of the chain that the node is waiting for, or its tip."""
        # a head below the tip can never be adopted as it stands, and is seen again if it grows
        self.heads = [h for h in self.heads if h.height >= self.tip.height]
        heads = [h for h in self.heads if self.allowed(h)]
        if self.rule == "follow":
            top = max(h.height for h in heads)
            tied = [h for h in heads if h.height == top]
            k = max(tied, key=lambda h: (self.checked_prefix(h) is h, fork_point(h, self.tip) is self.tip))
            self.move(self.checked_prefix(k))
            return k
        if self.rule == "naive":
            waiting = [h for h in heads if h.height > self.tip.height and self.checked_prefix(h) is not h]
            if waiting:
                return waiting[0]
        k = max((self.checked_prefix(h) for h in heads), key=lambda b: b.height)
        self.move(k)
        return self.tip

    def move(self, b):
        if b.height > self.tip.height:
            self.tip = b
            self.best = max(self.best, b.height)


def serve(b, height):
    """Serve every block of the chain that ends at b, up to the given height."""
    b = ancestor(b, height)
    head = b
    while not b.served:
        b.served = True
        b = b.parent
    return head


def run(rule, attack, a, seed, gamma=0.0, blocks=BLOCKS):
    rnd = random.Random(seed)
    genesis = Block(None, True, False)
    node, honest, fork, race = Node(rule, genesis), genesis, genesis, None
    paused = total = 0.0
    longest, waiting, first_off = 0, genesis, None
    for n in range(blocks):
        dt = rnd.expovariate(1.0)
        total += dt
        if waiting is not node.tip:
            paused += dt
            if rule == "naive":  # stuck for good once the withheld block is heavier than a tip that cannot move
                rest = sum(rnd.expovariate(1.0) for _ in range(blocks - n - 1))
                if attack == "single":
                    check_stuck(node, honest, waiting)
                    return (paused + rest) / (total + rest), blocks - n, None, None
        if rnd.random() < a:
            if attack == "single" or (attack == "growing" and fork.height <= honest.height):
                fork = honest
            fork = b = Block(fork, attack == "eclipse", True)
            if attack == "selfish" and race:
                honest, race = serve(fork, fork.height), None
        else:
            parent = race if race and rnd.random() < gamma else honest
            lead = fork.height - honest.height
            honest = b = Block(parent, attack != "eclipse", False)
            if attack == "selfish":
                if race or lead == 0:
                    fork, race = honest, None
                elif lead == 1:
                    race = serve(fork, fork.height)
                elif lead == 2:
                    honest = serve(fork, fork.height)
                else:
                    serve(fork, honest.height)
        node.see(b)
        waiting = node.step()
        longest = max(longest, waiting.height - node.tip.height)
        if first_off is None and attack == "eclipse" and node.tip.mine:
            first_off = n
    won = None
    if attack == "selfish":
        chain, b = [], honest
        while b.parent:
            chain.append(b.mine)
            b = b.parent
        won = mean(chain)
    return paused / total, longest, won, (first_off, node.tip.height)


def check_stuck(node, honest, waiting):
    """Under the naive rule, 300 further honest blocks do not move the node."""
    tip = node.tip
    for _ in range(300):
        honest = Block(honest, True, False)
        node.see(honest)
        assert node.step() is waiting and node.tip is tip


def pause_at_least(a, n):
    """Probability that a pause under the growing fork reaches a lag of n blocks."""
    catalan = lambda j: comb(2 * j, j) // (j + 1)
    return 1 - sum(catalan(j - 1) * a ** (j - 1) * (1 - a) ** j for j in range(1, n))


def expected_median_longest(a, blocks):
    """Median of the longest lag, from the number of pauses and the law of one pause."""
    pauses, n = blocks * a * (1 - a / (1 - a)), 1
    while (1 - pause_at_least(a, n + 1)) ** pauses < 0.5:
        n += 1
    return n


def main():
    shares = [0.001, 0.01, 0.03, 0.10, 0.25, 0.33]
    row = lambda name, v: print(f"{name:52}" + "".join(f"{x:>9}" for x in v))
    pct = lambda x: f"{100 * x:.1f}%"
    print(f"share of time paused, mean of {RUNS} runs of {BLOCKS} blocks")
    row("attacker's share a", [pct(a) for a in shares])
    naive = [[run("naive", "single", a, s)[0] for s in range(10 * RUNS)] for a in shares]
    row("naive rule, single blocks withheld (400 runs)", [pct(mean(v)) for v in naive])
    row("  formula 1 - 1/(a BLOCKS)", [pct(1 - 1 / (a * BLOCKS)) for a in shares])
    single = [[run("follow", "single", a, s) for s in range(RUNS)] for a in shares]
    row("following K, single blocks withheld", [pct(mean(x[0] for x in v)) for v in single])
    row("  formula a", [pct(a) for a in shares])
    grow = [[run("follow", "growing", a, s) for s in range(RUNS)] for a in shares]
    row("following K, a growing fork withheld", [pct(mean(x[0] for x in v)) for v in grow])
    row("  formula a/(1-a)", [pct(a / (1 - a)) for a in shares])
    row("  longest lag in a run, median", [round(median(x[1] for x in v)) for v in grow])
    row("  the same, computed", [expected_median_longest(a, BLOCKS) for a in shares])
    row("  longest lag over all runs", [max(x[1] for x in v) for v in grow])
    row("  longest lag in a year (420,480 blocks), computed", [expected_median_longest(a, 420_480) for a in shares])
    row("  pauses that reach a lag of 8, per day, computed",
        [f"{1152 * a * (1 - a / (1 - a)) * pause_at_least(a, 8):.2g}" for a in shares])
    for gamma in (0.0, 0.5):
        selfish = [[run("follow", "selfish", a, s, gamma) for s in range(RUNS // 4)] for a in shares]
        row(f"following K, selfish miner, gamma {gamma} (10 runs)", [pct(mean(x[0] for x in v)) for v in selfish])
        row("  its share of the blocks on chain", [pct(mean(x[2] for x in v)) for v in selfish])
    print("\nN3: only the attacker's peers serve, 2,000 blocks, 20 runs")
    for rule in ("base", "follow"):
        for a in (0.1, 0.33):
            r = [run(rule, "eclipse", a, s, blocks=2000)[3] for s in range(20)]
            on, final = sum(x[0] is not None for x in r), sum(x[1] > FINAL for x in r)
            print(f"{rule:7} a = {a}: adopts a block of the attacker's fork in {on} runs, and is held there by finality in {final}")


if __name__ == "__main__":
    main()
