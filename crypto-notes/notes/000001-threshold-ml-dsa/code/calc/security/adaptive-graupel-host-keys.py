"""Graupel over time: ML-KEM keys that outlive their committee open recorded dealings.

Run: python3 adaptive-graupel-host-keys.py   (some seconds)
Parties: those of _graupel_reshare.py at full size, all honest. The network records all messages. Later the adversary
reads the ML-KEM keys that the play names, and no share, pair key or coin key.
Rule: each place draws a fresh key, and no key stands twice in the two committees of a run. Without it a host keeps one
key. Two such keys and the recorded capsules give a pair key, which gives the point of that dealer at that party.
Key generation is a model of round 24, step 2 alone: the engine is ideal and opens ok less the uploaders' masks, and
the pair keys come from ML-KEM capsules in both directions, as in a resharing.
"""
from itertools import combinations

from _graupel_reshare import *

deal = Deal(2, 3, "hosts")
R, n = deal.ring, deal.ring.n
gives = lambda x: forges(deal.pk, s1_from_ok(deal.loaded, centred(x[0, :n], QS[0]).reshape(R.c, 256)))


def move(records, old, hosts, new, new_hosts, S, label, drop, end=True):
    """An honest run. Gives the record of the traffic and the new records."""
    group = records[S[0]]["group"]
    relay = Relay(group, old, new, S, n)
    olds = [Old(records[j], hosts[j - 1], n, old, new, relay.request, seed(label, 48, j), {relay.request}, drop) for j in S]
    news = [New(h, seed(label + " hk", 32, i), i, group, deal.loaded, old, new, relay.request, seed(label, 48, NEW + i), {relay.request}, drop)
            for i, h in enumerate(new_hosts, 1)]
    replies = greet(relay, olds, news)
    return relay, end and {r["i"]: r for r in store(relay, news, to_lists(relay, news, replies)[1])}


def key_of(relay, j, i, at_dealer, at_new):
    """The pair key of dealer j and new party i, from the traffic and one ML-KEM seed for each end."""
    a, b = relay.S.index(j), relay.m + i - 1
    to, back = relay.capsule(relay.seen[1], a, b), relay.capsule(relay.seen[1], b, a)
    return pair_key(j, NEW + i, relay.tid, to, back, decapsulate(at_new, to), decapsulate(at_dealer, back))


def dealt(relay, j, at_dealer, at_new):
    """What dealer j dealt at 0, from the seeds at_new = {i: seed} of T' new parties."""
    points = {}
    for i, host in at_new.items():
        get = lambda name: stream(key_of(relay, j, i, at_dealer, host), relay.rid, j, NEW + i, name, n + BLINDS)
        far = lambda: read_q(relay.point(relay.seen[3][relay.S.index(j)], i), n + BLINDS) - get("pad")
        points[i] = get("point") if i < relay.T else far() % M6
    return through(points, 0)


def line(lasting, end=True):
    """Committees of orders 0, 1 and 2 on the same three hosts. Gives the seeds by order and the traffic of the moves."""
    hosts = [[seed("host", 64, k + (0 if lasting else 3 * order)) for k in range(3)] for order in range(3)]
    K, drop = [Committee(2, order, map(kem_key, hosts[order])) for order in range(3)], ["keys apart"] if lasting else []
    register(deal, K[0])
    first, records = move(deal.records, K[0], hosts[0], K[1], hosts[1], [1, 2], "one", drop, end)
    second = end and move(records, K[1], hosts[1], K[2], hosts[2], [1, 2], "two", drop)[0]
    return hosts, [first, second] if end else [first]


def opens(traffic, one, two):
    return any(gives(sum(dealt(relay, j, (one, two)[j - 1], {1: one, 2: two}) for j in (1, 2)) % M6) for relay in traffic)


print("1. Two refreshes on the same hosts, 2 of 3. Host 1 is read under the first committee and host 2 under the third.")
hosts, traffic = line(True)
report("play", "one key for each host: two keys give a forgery", opens(traffic, hosts[0][0], hosts[2][1]))
report("control", "the key of host 1 alone, with another seed for host 2", opens(traffic, hosts[0][0], bytes(64)))
hosts, traffic = line(True, end=False)
report("play", "the same on a run that stalls after step 3", opens(traffic, hosts[0][0], hosts[2][1]))
hosts, traffic = line(False)
report("control", "a fresh key for each place", opens(traffic, hosts[0][0], hosts[2][1]))
report("control", "a fresh key for each place, both hosts read under the second committee", opens(traffic, hosts[1][0], hosts[1][1]))
try:
    move(deal.records, Committee(2, 0, map(kem_key, hosts[0])), hosts[0], Committee(2, 1, map(kem_key, hosts[0])), hosts[0], [1, 2], "again", [])
    report("control", "all rules, a committee that lists the old keys", True)
except Refuse as stop:
    report("control", f"all rules, a committee that lists the old keys: stopped at {stop}", False)

print("2. All rules. Two runs toward other hosts stall after step 3, the first with dealers 1 and 3, the second with 2 and 3.")
print("   Nobody gives them up, so no key is erased.")
old, new = [seed("old", 64, k) for k in range(3)], [seed("new", 64, k) for k in range(3)]
K = [Committee(2, 0, map(kem_key, old)), Committee(2, 1, map(kem_key, new))]
register(deal, K[0])
runs = {j: move(deal.records, K[0], old, K[1], new, [j, 3], f"run {j}", [], False)[0] for j in (1, 2)}
share = lambda j, at: dealt(runs[j], j, old[j - 1], at)[:, :n] * scalar(pow(weight_at([j, 3], 0, j), -1, Q)) % M6
both = {1: new[0], 3: new[2]}
formed = lambda host: tag(key_of(runs[1], 1, 1, old[0], host), runs[1].rid, 1, NEW + 1, "dealt", 1, runs[1].rid) == runs[1].seen[3][0][:32]
report("play", "the keys of dealer 1 and of new party 1 give their pair key, which forms the recorded tag", formed(new[0]))
report("control", "the key of dealer 1 alone", formed(bytes(64)))
report("play", "the keys of dealer 1 and of two new parties give the share of dealer 1", (share(1, both) == read_q(deal.records[1]["share"], n)).all())
report("control", "with one new party", (share(1, {1: new[0], 3: bytes(64)}) == read_q(deal.records[1]["share"], n)).all())
report("play", "the key of dealer 2 adds its share from the other run, and both give a forgery", gives(through({j: share(j, both) for j in (1, 2)}, 0)))
both = {1: bytes(64), 3: bytes(64)}
report("control", "the keys of both dealers, after the new places were given up and erased", gives(through({j: share(j, both) for j in (1, 2)}, 0)))


def generation(T, N, read):
    """Uploader j deals its mask at degree below T. The T - 1 parties after it take streams, and the others get padded points."""
    hosts, sid, rng = {i: seed("place", 64, i) for i in range(1, N + 1)}, seed("sid", 64), np.random.default_rng(1)
    sent = {(a, b): encapsulate(kem_key(hosts[b]), seed(f"capsule {a}", 32, b)) for a in hosts for b in hosts if a != b}
    key = lambda a, b, x, y: pair_key(a, b, sid, sent[a, b][0], sent[b, a][0], x, y)
    masks = {j: np.rint(rng.normal(0, 2.0**36, n)).astype(np.int64) for j in range(1, T + 1)}
    public, wire = rns(deal.secret["ok"].ravel() - sum(masks.values())), {}
    near = lambda j: [(j + d - 1) % N + 1 for d in range(1, T)]
    for j, mask in masks.items():
        get = lambda i, name: stream(key(j, i, sent[j, i][1], sent[i, j][1]), sid, j, i, name, n)
        points = {0: rns(mask), **{i: get(i, "point") for i in near(j)}}
        wire |= {(j, i): (through(points, i) + get(i, "pad")) % M6 for i in hosts if i != j and i not in points}
    total = public
    for j in masks:  # the adversary, on the traffic and the seeds in read
        held = lambda i: hosts[i] if i in read else bytes(64)
        get = lambda i, name: stream(key(j, i, decapsulate(held(i), sent[j, i][0]), decapsulate(held(j), sent[i, j][0])), sid, j, i, name, n)
        others = sorted((i for i in hosts if i != j), key=lambda i: i not in read)[:T]
        total = (total + through({i: get(i, "point") if i in near(j) else (wire[j, i] - get(i, "pad")) % M6 for i in others}, 0)) % M6
    return gives(total)


print("3. The dealing of key generation at 3 of 5.")
report("play", "the keys of the three uploaders and of party 5 give a forgery", generation(3, 5, {1, 2, 3, 5}))
report("control", "the keys of the three uploaders", generation(3, 5, {1, 2, 3}))
report("control", "the keys of two uploaders and of parties 4 and 5", generation(3, 5, {1, 2, 4, 5}))
