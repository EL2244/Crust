#!/usr/bin/env python3
# The setup of Section 2, searched over two attempts to join, or sittings (at most 60 request tuples per compared word). Hash, MAC and signatures are ideal.
# Each variant changes one rule. Output: ((honest members, corrupt members, t), states visited, losses found).
import itertools as it


def run(mut, H, ncor, t, sit=2):
    n = len(H) + ncor
    name = "N"
    ent = lambda m: (("k", m), ("p", m))
    pool = (
        [ent(m) for m in H]
        + [(("k", "X%d" % i), ("p", "X%d" % i)) for i in (1, 2, 3)]
        + [(("k", H[0]), ("p", "Z"))]
        + [(("k", H[1]), ("p", "Z"))]
    )
    # every roster the host can make any device draw
    ros = set()
    for nn in (n, n + 1):
        for es in it.combinations(sorted(pool), nn):
            for tt in sorted({1, 2, 3, n + 2}):
                ros.add((name, tt, es))
    if mut == "nodistinct":
        for es in it.combinations_with_replacement(sorted(pool), n):
            ros.add((name, t, es))
    ros = sorted(ros)

    def word(R):
        if mut == "word_no_part":
            return (R[0], R[1], tuple(e[0] for e in R[2]))
        if mut == "word_short":
            return (R[0], R[1], len(R[2]))
        return R

    def fmt(R):
        ks = [e[0] for e in R[2]]
        return (2 <= R[1] <= len(ks) or mut == "no_t_test") and (len(set(ks)) == len(ks) or mut == "nodistinct")

    def draws(m, R):  # device puts in its own entry: only rosters holding it can be drawn
        return (ent(m) in R[2]) or mut == "image"

    def user(R):
        return (R[1] == t or mut == "user_skip_t") and (len(R[2]) == n or mut == "user_skip_n")

    bad = set()

    def judge(store, tags):
        for m in H:
            shows = [R for R in ros if fmt(R) and ent(m) in R[2]] if mut == "show_no_tag" else tags[m]
            for R in shows:  # a note is paid to an address shown for R
                own = [h for h in H if ent(h) in R[2]]
                f = len(R[2]) - sum(("k", h) in [e[0] for e in R[2]] for h in H)
                if R[1] - f < t - ncor or f >= R[1]:
                    bad.add("theft")
                if len(own) < len(H) or R[1] != t or len(R[2]) != n:
                    bad.add("policy")
                for Q in it.combinations(H, t):
                    has = any(R in store[h] for h in Q)
                    can = (
                        all(ent(h) in R[2] and fmt(R) and (mut != "sign_tag" or R in tags[h]) for h in Q) and R[1] <= t
                    )
                    if not (has and can):
                        bad.add("strand")

    cnt = [0]
    byw = {}
    for R in ros:
        byw.setdefault(word(R), []).append(R)

    def sitting(store, tags, cmpd, k):
        cnt[0] += 1
        judge(store, tags)
        if k == 0 or len(bad) == 3:
            return
        # (a) sittings whose words agree, any subset hears equal; (b) one device alone on any roster (compare fails)
        mv = []
        for w, l in byw.items():
            opts = [[R for R in l if draws(m, R) and user(R)] for m in H]
            if all(opts):
                combos = list(it.islice(it.product(*opts), 60))
                for c in combos:
                    for r in range(len(H) + 1):
                        for hear in it.combinations(H, r):
                            mv.append((dict(zip(H, c)), set(hear)))
        lone = [R for R in ros if user(R)]
        for m in H:
            for R in lone:
                if draws(m, R):
                    mv.append(({m: R}, set()))
        for req, hear in mv:
            st = {m: set(store[m]) for m in H}
            tg = {m: set(tags[m]) for m in H}
            cp = set(cmpd)
            for m, R in req.items():
                ok = fmt(R) and ent(m) in R[2]  # tests; a refusal is silent
                press = m in hear or mut == "tag_first" or (mut == "cmp_once" and m in cp)
                if mut == "overwrite":
                    st[m] = {R}
                elif mut == "store_after":
                    if press:
                        st[m].add(R)
                elif mut == "no_store":
                    pass
                else:
                    st[m].add(R)
                if mut == "drop_on_no" and not press:
                    st[m].discard(R)
                if mut == "write_once" and store[m]:
                    st[m] = set(store[m])
                if press and ok:
                    tg[m].add(R)
                if m in hear:
                    cp.add(m)
            key = (
                tuple(frozenset(st[m] & set().union(*tg.values())) if k == 1 else frozenset(st[m]) for m in H),
                tuple(frozenset(tg[m]) for m in H),
                frozenset(cp),
                k,
            )
            if key in seen:
                continue
            seen.add(key)
            sitting(st, tg, cp, k - 1)

    seen = set()
    sitting({m: set() for m in H}, {m: set() for m in H}, set(), sit)
    return cnt[0], sorted(bad)


M = [
    "none",
    "tag_first",
    "cmp_once",
    "image",
    "store_after",
    "no_store",
    "overwrite",
    "write_once",
    "drop_on_no",
    "sign_tag",
    "show_no_tag",
    "word_no_part",
    "word_short",
    "user_skip_t",
    "user_skip_n",
    "no_t_test",
    "nodistinct",
]
for m in M:
    print(m, [(cfg,) + run(m, *cfg) for cfg in (("AB", 1, 2), ("ABD", 0, 2), ("ABD", 1, 2), ("ABD", 2, 3))], flush=True)
