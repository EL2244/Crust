#!/usr/bin/env python3
# Command: python3 calc/security/second-committees.py   (from code/)
# A symbolic toy for proofs/second-committees.md. A search visits every schedule of a small signer beside
# committees that the adversary holds. With all conditions it finds no win, and each control drops one.
from itertools import combinations

bad = 0
def report(name, win, control=False):
    global bad
    good = (win is not None) if control else (win is None)
    bad += 0 if good else 1
    if control: word = "a win, as there must be: " + ", ".join(win) if win else "NO WIN, WHICH IS WRONG"
    else: word = "no win" if win is None else "A WIN, WHICH IS WRONG: " + ", ".join(win)
    print(f"  {'control: ' if control else ''}{name}: {word}")

# The key lies on the list K of machines 1..N, with threshold T and bound f, and deg + 1 shares give it.
# Each machine also sits in a stranger X, which shows the same public key. Y and Z are foreign targets of moves.
# The share of i was sent under a pad H(e_i, name of K's run), for a public ciphertext e_i to the key of i.
ALL = dict(name=True, scope=True, raw=False, test=True, record=True, gate=None, level0=False,
           erase=False, lasting_kem=True, lasting_voice=True, count_voices=True, count_opened=True,
           budget_alone=False)

def search(N, T, f, deg, **change):
    o = dict(ALL, **change); g = T if o["gate"] is None else o["gate"]
    M = range(1, N + 1)
    moves = [(t, S) for t in "YZ" for S in combinations(M, g)]
    voice = lambda s, i: ("voice", i) in s
    def counted(s):
        return {i for i in M if ("counts", i) in s}
    def protected(s):
        C = counted(s)
        if len(C | {i for i in M if ("budget", i) in s}) > f: return False
        for mv in moves:
            A = {i for i in M if ("move", i, mv) in s}
            if (o["level0"] and A) or (A and len(A | C) >= T): return False
        return True
    def win(s):
        if not protected(s): return False
        if sum(("share", i) in s for i in M) > deg: return True
        took = {i for i in M if ("part", i) in s or ("share", i) in s}
        excused = {i for i in M if ("sign", i, "K") in s} | counted(s)
        return len(took) >= T and len(excused) < T
    def steps(s):
        for i in M:
            if ("fell", i) in s: continue
            live = ("erased", i) not in s
            add = {("fell", i)}
            if live: add |= {("share", i), ("voice", i), ("counts", i)}
            else:
                if o["lasting_voice"]: add.add(("voice", i))
                if o["lasting_kem"]:
                    add.add(("share", i))                              # the recorded ciphertext opens
                    if o["count_opened"]: add.add(("counts", i))
            yield f"{i} falls", add
            if o["erase"] and live: yield f"{i} erases", {("erased", i)}
            # outer runs, in the stranger X
            if live or o["lasting_kem"]:
                if o["raw"]: yield f"{i} discloses the secret of the copied ciphertext in X", {("share", i)}
                if not o["scope"]: yield f"{i} shows a pad with no name in X", {("share", i)}
                if not o["name"]: yield f"{i} shows a pad in X under the name that X sent", {("share", i)}
            if live or o["lasting_voice"]:
                yield f"{i} confirms a move of X", {("conf", i, "X" if o["test"] else "*")}
            yield f"{i} approves m in X", {("sign", i, "X")}
            if not live: continue
            # inner runs; a step beside voices counts them from now on
            kind = "budget" if o["budget_alone"] else "counts"
            late = {(kind, j) for j in M if voice(s, j)} if o["count_voices"] else set()
            yield f"{i} approves m in K", {("sign", i, "K")}
            if ("sign", i, "K") in s or (not o["record"] and ("sign", i, "X") in s):
                yield f"{i} signs on its share", {("part", i)} | late
            if deg + 1 < T and sum(voice(s, j) for j in M) > f:
                yield f"{i} loads its share beside more than f voices", {("share", i)} | late
            for mv in moves:
                if i not in mv[1]: continue
                tag = mv if o["test"] else "*"
                yield f"{i} approves the move to {mv[0]} by {mv[1]}", {("move", i, mv), ("conf", i, tag)}
                if ("move", i, mv) in s and all(("conf", j, tag) in s or voice(s, j) for j in mv[1]):
                    yield f"{i} deals to {mv[0]}", {("share", i)} | late
    COST = ("fell", "erased", "move", "counts", "budget")
    def close(s, path):                                                # steps that never endanger protection are taken at once
        again = True
        while again:
            again = False
            for word, add in steps(s):
                new = add - s
                if new and not any(x[0] in COST or x == ("sign", x[1], "K") for x in new):
                    s = s | new; again = True
                    if any(x[0] in ("share", "part") for x in new): path = path + [word]
                    break
        return s, path
    s, path = close(frozenset(), [])
    if win(s): return path
    seen = {s}; todo = [(s, path)]
    while todo:
        nxt = []
        for s, path in todo:
            for word, add in steps(s):
                if add <= s or not protected(s | add): continue        # protection, once lost, stays lost
                t, more = close(s | add, path + [word])
                if t in seen: continue
                if win(t): return more
                seen.add(t); nxt.append((t, more))
        todo = nxt
    return None

for title, par in (("all but one: 2 of 3, f = 1", (3, 2, 1, 1)), ("honest majority: 3 of 3, f = 1", (3, 3, 1, 1))):
    print(title)
    report("all conditions", search(*par))
    report("(N) dropped", search(*par, name=False), True)
    report("(S) dropped, no name in the pad", search(*par, scope=False), True)
    report("(S) dropped, a raw secret is disclosed", search(*par, raw=True), True)
    report("(T) dropped", search(*par, test=False), True)
    report("(R) dropped", search(*par, record=False), True)
    report("(G) dropped, agreement as at level 0", search(*par, gate=1, level0=True))
    report("(G) dropped, agreement at T", search(*par, gate=1), True)
    if par[1] == 3: report("a gate of T - 1 dealers", search(*par, gate=2), True)
    report("erasure, all keys of the place erased", search(*par, erase=True, lasting_kem=False, lasting_voice=False))
    report("erasure, a lasting key that opens, counted", search(*par, erase=True))
    report("the same, not counted", search(*par, erase=True, count_opened=False, lasting_voice=False), True)
    report("erasure, a lasting key that signs, counted at the next inner step", search(*par, erase=True, lasting_kem=False))
    report("the same, not counted", search(*par, erase=True, lasting_kem=False, count_voices=False), True)
    report("the same, counted in the budget and not in agreement or excuses", search(*par, erase=True, lasting_kem=False, budget_alone=True), True)
print("all checks hold" if not bad else f"{bad} CHECKS FAIL")
raise SystemExit(1 if bad else 0)
