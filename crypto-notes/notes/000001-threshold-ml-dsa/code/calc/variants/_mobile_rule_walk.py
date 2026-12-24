"""Parts for mobile_rule_inputs.py: honest runs, and random walks of a lying coordinator."""
from _mobile_rule_words import *


def signs(K):
    S = [j for j in K.all if not K.m(j).corrupt][:K.T]
    [K.say(j, "to sign", name=K.name, text=M) for j in S]
    return bool(K.sign(K.name, S))


def chain(w, design, T, N, f, cheats, again, dealt=False):
    """A first key and three moves on shared and new machines, with the tests of operators, receipts and deadlines. Machines and operators restart after each part if again is set."""
    ms = hosts(w, N, corrupt=range(N - cheats + 1, N + 1))
    both = lambda x: [(m.start(), m.op.reboot()) for m in x if again and not m.corrupt]
    more = dict(f=f, g2=cheats, deadline=10 ** 6)
    if dealt:
        key = w.key(design)
        D, A = Dealer(w, key), Com(w, ms, T, 0, design, **more)
        A.told("dealt", key, dealer=D.vk)
        r = Run(A)
        r.dealt(D.deal(desc=A.desc, ops=A.ops(), words=A.confirms(key, D))), r.hear(), r.store()
        A.key, A.name = key, r.name
        A.trigger = r.trigger(key)
        A.named(key)
    else:
        A = first(w, ms, T, design, **more)
    ok = all(m.op.order(key=None, number=0) for m in ms) and (design == "S" or Outsider(w, "user").accept(key=A.key, told=A.key, trigger=A.trigger))
    for n in (1, 2, 3):
        B = Com(w, ms if n != 2 else hosts(w, N, "n", range(N - cheats + 1, N + 1)), T, n, design, **more)
        both(B.ms)
        ok = ok and duties(A, B)
        r = begun(A, B)
        r.store(), both(B.ms)
        handed(B, r.trigger(A.key, A), A), both(A.ms)
        ok = ok and closed(B, A) and all(A.m(j).corrupt for j in A.alive()) and signs(B)
        w.end(A)
        A = B
    reads(A, f - cheats)
    return ok and w.fit() and not w.fixes() and not w.lost(A.key)


def retry(w, design):
    """A first run stores at one place only. A retry on the same places ends under a second name. An abandoned list goes on the later trigger, or is given up."""
    A = born(w, design)
    K, L, B = target(w, A, 1, tag="k"), target(w, A, 2, tag="l"), target(w, A, 3)
    ok = duties(A, K) and begun(A, K).store([1, 2]) and not K.say(1, "give up" if K.echoes(K.name, 2, [1]) else "none") and duties(A, L) and begun(A, L) and all([L.say(j, "give up") for j in L.all]) and duties(A, B)
    begun(A, B).store([1])
    handed(B, move(A, B), A)
    return ok and len(B.m(1).places[B.at[0]]["shares"]) == 2 and not A.alive() + K.alive() + L.alive() and signs(B)


def backup(w, design):
    """A cold committee takes the key. An outage passes each deadline, and the key comes back from the cold places."""
    A = born(w, design, deadline=200)
    C = target(w, A, COLD, tag="c")
    ok = duties(A, C) and all(handed(C, move(A, C), A)) and len(A.alive()) == 3
    w.now = 300
    [m.tick() for m in A.ms], [m.start() for m in C.ms]
    B = target(w, A, 5, deadline=900)
    ok = ok and not A.alive() and duties(C, B) and move(C, B) and all(hand(A.key, B.trigger, *C.ms))
    return ok and len(C.alive()) == 3 and signs(B) and signs(C)


def far(w, design):
    """A machine that was cut off for two moves takes what a peer shows."""
    A, B = moved(w, design)
    C = target(w, B, 2, tag="c")
    hand(A.key, B.trigger, *A.ms[:2]), hand(A.key, move(B, C), *A.ms[:2], *B.ms)
    [hand(A.key, t, A.m(3)) for t in A.m(1).show(key=A.key)]
    return not A.alive() + B.alive() and A.m(3).trig[A.key]["order"] == 2 and signs(C)


def hidden(w, design):
    """3 of 4. The first trigger is hidden, place 1 is read after it and played in a retry, and machine 4 loses its disk. The key moves on the first name."""
    A = born(w, design, 3, 4)
    K = target(w, A)
    duties(A, K)
    one = begun(A, K)
    one.store(), one.trigger(A.key, A)
    true = K.m(1)
    K.play(1)
    two = begun(A, K)
    two.store()
    t = two.trigger(A.key, A)
    K.ms[0], K.name = true, one.name
    handed(K, t, A), K.m(4).lose()
    L = target(w, K, 2, tag="l")
    return bool(duties(K, L) and move(K, L, [1, 2, 3])) and not A.alive() and signs(L)


HONEST = [lambda w, a=a: chain(w, *a) for a in (("F", 2, 3, 1, 0, False), ("F", 3, 5, 2, 1, True), ("E", 2, 4, 1, 1, True), ("E", 3, 5, 2, 0, False), ("S", 3, 4, 1, 1, True), ("S", 2, 3, 1, 0, False), ("F", 2, 3, 1, 0, True, True), ("E", 3, 5, 2, 1, False, True))]
HONEST += [lambda w, g=g, d=d: g(w, d) for g in (retry, backup, far, hidden) for d in "FES"]


def walk(seed, drop, acts):
    """Two keys of random designs and one key of the adversary on six machines, in lists of three with T = 2. Gives a breach or None, and counts."""
    w = World(seed, drop)
    R, ms = w.rng, hosts(w, 6)
    pick, some = lambda x: x[R.integers(len(x))], lambda x: [y for y in x if R.random() < .8]
    three = lambda: [ms[i] for i in R.choice(6, 3, replace=False)]
    coms = [first(w, three(), 2, pick("FES")) for _ in range(2)]
    Z = foreign(w, ms, pick("FE"))
    keys_, runs, junk, faulty, n = [K.key for K in coms], [], [], set(), dict(triggers=0, takes=0, reads=0)
    made = {K.key: [(K, K.trigger or dict(order=0, name=K.name))] for K in coms}
    for K in coms:
        K.true = list(K.ms)
    room = lambda K, more: sum(l in faulty or l in more for l in K.desc["lines"]) <= 1
    for _ in range(acts):
        act, K = R.integers(13), pick(coms if R.random() < .5 else coms[-3:])
        key = pick(keys_)
        held = [(D, name) for D in coms for name in sorted({x for m, a in zip(D.true, D.at) if a in m.places and m.places[a]["desc"] == D.desc for x, v in m.places[a]["shares"].items() if v["key"] == key})]
        if act == 0 and len(coms) < 16:
            K = Com(w, three(), 2, COLD if R.random() < .1 else max(t["order"] for _, t in made[key] if t["order"] != COLD) + int(R.integers(0, 3)), key[0])
            K.true = list(K.ms)
            coms.append(K)
        elif act in (1, 2) and held and K.design == key[0]:
            D, name = pick(held)
            S = sorted(int(x) for x in R.choice(D.all, 2, replace=False))
            K.told("move", key, D, who=some(K.all) or K.all, name=name), give(D, K, S, name)
            r = Run(K)
            if r.deal(D, name, S) and r.hear(some(list(r.hello)) or None):
                r.A, r.key = D, key
                runs.append(r)
        elif act == 3 and runs:
            r = pick(runs[-3:])
            r.store(some(list(r.seen)) or None)
        elif act in (4, 12) and runs:
            r = pick(runs[-3:])
            act == 12 and r.store()
            if r.key[0] == "S":
                t = r.K.acks(r.name, r.A, r.sigs)
                junk.append(t)
                t = len(t["acks"]) == 3 and t
            else:
                r.K.mark(r.name, some(r.K.all) or None)
                t = r.K.file(r.name, r.key, sorted(int(x) for x in R.choice(r.K.all, 2, replace=False)))
            if t:
                n["triggers"] += not any(E is r.K and u["name"] == r.name for E, u in made[r.key])      # a trigger that is built again counts once
                made[r.key].append((r.K, t))
        elif act in (5, 6):
            t = pick([t for v in made.values() for _, t in v if "form" in t] + junk[-2:] + [forged(w, Z.key, K.hash, int(R.integers(0, 30)))])
            for m in some(ms):
                m.cut = R.random() < .1
                n["takes"] += bool(m.take(key=pick(keys_ + [key, Z.key]), trigger=dict(t, claimed=TOP)))
                m.cut and m.start()
        elif act == 7:
            j = pick(K.all)
            m, a = K.true[j - 1], K.at[j - 1]
            m.timer(at=a) if R.random() < .5 else m.op.book["born"][a] == K.desc["lines"][j - 1] and m.op.say("give up", a)
        elif act == 8:
            pick(ms).start()
        elif act == 9 and K.design == Z.design:      # the dealer of the adversary deals to a list of the walk
            D = Dealer(w, Z.key, True)
            K.told("dealt", Z.key, dealer=D.vk, who=some(K.all) or None)
            r = Run(K)
            r.dealt(D.deal(desc=K.desc, ops=K.ops(), words=[])), r.hear(), r.store()
        elif act in (10, 11):      # a read, after which the adversary may act for the place, or a lost disk
            j = pick(K.all)
            m = K.true[j - 1]
            live = {p["line"] for p in m.places.values()}
            early = {l for D in coms for l in D.desc["lines"] if l in live and (act == 11 or not any(D is E for v in made.values() for E, _ in v))}
            if all(room(D, early) and (act == 11 or sum(l in w.exposed | live for l in D.desc["lines"]) <= 1) for D in coms) and (act == 10 or R.random() < .2):
                faulty |= early
                if act == 11:
                    m.lose()
                else:
                    x = m.read()
                    Operator(w, x).book = m.op.book
                    n["reads"] += 1
                    for D in coms:
                        D.ms = [x if y is m and l in live and R.random() < .7 else z for y, z, l in zip(D.true, D.ms, D.desc["lines"])]
        for k in keys_:
            top = max(t["order"] for _, t in made[k] if t["order"] != COLD)
            for D in {id(E): E for E, t in made[k] if t["order"] == top}.values():
                name = next(t["name"] for E, t in made[k] if E is D)
                if any(l not in faulty and name not in m.places.get(a, dict(shares={}))["shares"] for m, a, l in zip(D.true, D.at, D.desc["lines"])) or w.lost(k, False):
                    return "lost", n
    return ("shown" if w.fixes() else None), n


def walks(check, count=60, acts=400):
    out = [walk(s, (), acts) for s in range(count)]
    total = lambda k: sum(n[k] for _, n in out)
    check("%d walks of %d acts, with %d triggers of moves in %d walks, %d takes and %d reads: no breach" % (count, acts, total("triggers"), sum(n["triggers"] > 0 for _, n in out), total("takes"), total("reads")), not any(b for b, _ in out))
    for rule in ("no note", "this key", "below", "all echoes", "stored at the echo", "the mark", "signed order", "overwrite", "fresh slot key", "binding, stored key", "valid file", "all acknowledge"):
        found = sum(bool(walk(s, rule.split(", "), acts)[0]) for s in range(20))
        check("walks without %s: a breach in %d of 20" % (rule, found), found > 0)
