"""Majority Moulin: can a local rule keep a second key from opening, and still finish the first? A search over all schedules.

Four parties, one corrupt. All three honest parties have stored run 1 and signed for it, so the adversary holds a
certificate. One honest share beside the corrupt one shows the key. Finishing without the cheater takes all three.
Run: python3 majority-restart-search.py
"""
# A party is (old, new). old: s stored, o opened, x erased. new: 0 outside run 2, 1 committed, 2 passed, 3 opened.


def takes(old, new, rule):
    return old == "s" and (new == 0 or (new == 1 and rule == "take a late certificate"))


def moves(state, rule):
    for i, (old, new) in enumerate(state):
        put = lambda x: state[:i] + (x,) + state[i + 1:]
        if takes(old, new, rule):
            yield f"{i} opens run 1", put(("o", new))
        if old == "s" and new == 0 and rule != "never join":
            yield f"{i} joins run 2", put(("x" if rule == "erase on joining" else "s", 1))
        if new == 1 and old != "o" and all(b >= 1 for _, b in state):
            yield f"{i} passes run 2", put(("x", 2))
        if new == 2 and sum(b >= 2 for _, b in state) >= 2:
            yield f"{i} opens run 2", put((old, 3))


def finishes(state, rule):
    state = [("o", b) if takes(a, b, rule) else (a, b) for a, b in state]  # the certificate is forwarded
    return all(a == "o" for a, _ in state) or all(b >= 2 for _, b in state)


for rule in ("erase on joining", "refuse a late certificate", "take a late certificate", "never join"):
    start = (("s", 0),) * 3
    path, todo, two, stuck = {start: []}, [start], None, None
    while todo:
        s = todo.pop(0)
        first, second = any(a == "o" for a, _ in s), any(b == 3 for _, b in s)
        if first and second and two is None:
            two = path[s]
        if first and not second and not finishes(s, rule) and stuck is None:
            stuck = path[s]
        for name, t in moves(s, rule):
            if t not in path:
                path[t] = path[s] + [name]
                todo.append(t)
    print(f"{rule} ({len(path)} states)\n  two keys seen: {two}\n  a key seen that cannot finish: {stuck}")
