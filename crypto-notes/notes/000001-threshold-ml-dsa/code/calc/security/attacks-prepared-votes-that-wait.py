"""Why no vote waits for the data of a session (ideas/seeds/varve.md, specs/simplex-prepared.md section 4).

Run:  python3 attacks-prepared-votes-that-wait.py   (seconds)

The stage of posts of one round, on a chain whose leaders go in turn, the f cheaters first. Signatures, digests and
consensus are ideal: a view adds a block if T members vote for it, and no block otherwise. All honest posts and their
heads have reached all members. The rule is that a voter tests each entry from the chain alone. Without it a voter
also waits for the head of each post. A head comes from its maker alone. A cheater serves the head that it signs for
a leader to that leader alone, and its short head to all voters within the view. A second variant lets voters fetch
a head from the leader, which proposes only posts whose heads it holds. There the play assumes that this fetch
outlasts the view and has ended by the leader's next turn. The board closes the stage as Advance says, and the judge counts the honest
members whose post is not on the board then.
"""
import sys


def stage(n, w, votes_wait, versions, from_leader=False):
    """Gives the honest posts that are missing at the close."""
    f = (n - 1) // 3
    t, cheaters, honest = n - f, range(f), range(f, n)
    posts = {j: (j, "head") for j in honest}
    pool = {i: dict(posts) for i in honest}  # one entry for each place
    held = {i: set(posts.values()) for i in honest}
    board, height, view = {}, 0, 0
    while True:
        leader, view = view % n, view + 1
        if leader in cheaters:
            # Blocks of cheaters are empty until the last, which holds their short posts and f + 1 honest ones.
            block = {}
            if height + 1 >= w:
                block = {c: (c, "short") for c in cheaters} | {j: posts[j] for j in honest[: f + 1]}
                for i in honest:
                    held[i] |= set(block.values())
        else:
            # A cheater whose place in this leader's pool is empty signs a head for it alone.
            free = [c for c in cheaters if c not in pool[leader] and c not in board]
            if versions and free:
                pool[leader][free[0]] = (free[0], "for %d" % leader)
                held[leader].add(pool[leader][free[0]])
            block = dict(pool[leader])
        block = {j: post for j, post in block.items() if j not in board}
        voters = [i for i in honest if not votes_wait or set(block.values()) <= held[i]]
        for i in honest if from_leader else ():
            held[i] |= set(block.values())  # the fetch ends after the view
        if len(voters) + (f if leader in cheaters else 0) >= t:
            board, height = board | block, height + 1
            if len(board) >= t and (len(board) == n or height >= w):
                return sum(j not in board for j in honest)


good = True
print("Honest posts dropped at windows of f, f + 1, f (f + 1), f (f + 1) + 1 and N^2 heights")
for n in (4, 7, 25, 100):
    f = (n - 1) // 3
    row = lambda *how: [stage(n, w, *how) for w in (f, f + 1, f * (f + 1), f * (f + 1) + 1, n * n)]
    got = [row(True, True), row(True, True, True), row(False, True), row(True, False)]
    good &= got == [[f] * 5, [f, f, f, 0, 0], [f, 0, 0, 0, 0], [f, 0, 0, 0, 0]]
    print("N = %d: votes wait %s, with the fetch from the leader %s; controls: under the rule %s, no such heads %s" % (n, *got))
print("Honest posts dropped at the least windows of section 8 of the specification")
for n, w in ((25, 30), (25, 38), (100, 98), (100, 124)):
    got = [stage(n, w, True, True), stage(n, w, False, True)]
    good &= got == [(n - 1) // 3, 0]
    print("N = %d, w = %d: %d if votes wait for data, %d under the rule" % (n, w, *got))
print("all checks pass" if good else "a check failed")
sys.exit(0 if good else 1)
