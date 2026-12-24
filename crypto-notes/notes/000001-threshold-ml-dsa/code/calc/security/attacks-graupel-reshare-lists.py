"""Graupel's resharing: lists on one set of blinds under two linear maps show exact equations on the opening key.

Run: python3 attacks-graupel-reshare-lists.py   (about two minutes)
Parties: those of _graupel_reshare.py. Two honest old parties of 2 of 3 deal.
In plays 1 to 3 the new committee is 2 of 3, and party 3 is corrupt, so T' - 1 parties are. Its point removes the slope,
so each honest list gives (<wt, ct1 ok> + bl) times a public factor, on one blind bl. Two such values under other
weights or other halves ct1 differ by a linear form in ok, modulo each prime.
  1. The test of the table's hash is dropped, and party 2 is handed a table with another seed.
  2. The tags of step 5 are not tested, and party 3 shows other bytes to each honest party.
  3. All rules stand, and the build of party 2 reads the weights place after place.
In plays 4 and 5 the new committee is 3 of 4. Party 4 is corrupt and only changes its 64 bytes. The three honest lists
give the value at 0, which is <wt, ct0 + ct1 ok> + bl. The coordinator keeps the lists back, so that nobody stores.
  4. All rules stand, and the honest parties are copied before the reply to step 4. One resharing serves all lists.
  5. All rules stand, and their strings repeat in further runs, each told again. The old parties' messages are replayed.
Each play runs once at degree 15,360, where a judge tests the 40 equations on the true key, and to the end on two
smaller rings, where n / 40 pairs of lists give the key.
  6. Nobody is corrupt, and an old party loads a share with a page of zeros, as a host does that skips the checksum. The
five sound primes fix the small value at 0, and the sixth shows 40 equations on the lost residues.
"""
from _graupel_reshare import *
from _graupel_ring import _intt, _mix

S = [1, 2]


class World:
    def __init__(self, components):
        self.deal = Deal(2, 3, "lists", components)
        self.move, self.loaded, self.n = Move(self.deal, 2, 3, "lists"), self.deal.loaded, self.deal.ring.n
        self.wide = Move(self.deal, 3, 4, "lists", first=6)
        self.false = loaded_from(self.deal, seed("another seed", 32) + self.deal.table[32:])
        assert loaded_from(self.deal, self.deal.table).hash == self.loaded.hash

    def bare(self, i, shown, cheater, loaded, wt):
        """<wt, ct1 ok> + bl at the first prime, from the list of party i and the point of the corrupt party."""
        part = cheater.point * scalar(weight_at([0, 3], i, 3)) % M6
        rest = read_q(shown, BLINDS) - weighed(loaded, wt, part[:, :self.n]) - part[:, self.n:]
        return (rest % M6 * scalar(pow(weight_at([0, 3], i, 0), -1, Q)) % M6)[0]

    def equations(self, one, two):
        """Each argument is (i, list, corrupt party, table, weights)."""
        return (rows_on(one[3], one[4]) - rows_on(two[3], two[4])) % QS[0], (self.bare(*one) - self.bare(*two)) % QS[0]

    def pair(self, run, drop=(), second={}, split=False):
        """One run. Gives the equations from the lists of parties 1 and 2, and the check at which party 1 stops."""
        relay, olds, news = self.move.start(S, run, drop, new2=second)
        sent = [p.step4(r) for p, r in zip(news, greet(relay, olds, news))]
        fresh = [b"".join(sent), b"".join(sent[:2]) + (seed("other bytes", 64, run) if split else sent[2])]
        tags = [news[0].step5(fresh[0]), news[1].step5(fresh[1])]
        view = [Hash("reshare-view", relay.rid, x) for x in fresh]
        lists = [p.step6(tags[1 - k][:32] + news[2].tag(2 + k, "weights", view[k])) for k, p in enumerate(news[:2])]
        news[2].step5(fresh[0])
        try:
            news[0].step7(b"".join(lists) + news[2].step6(tags[0][32:] + news[2].tag(3, "weights", view[0], 3)))
            stop = None
        except Refuse as refused:
            stop = str(refused)
        read = second.get("read", weights_of)
        return *self.equations((1, lists[0], news[2], self.loaded, weights_of(relay.rid, fresh[0], self.n)),
                               (2, lists[1], news[2], second.get("loaded", self.loaded), read(relay.rid, fresh[1], self.n))), stop

    def at_zero(self, news, fresh, tags):
        """Step 6 at parties 1 to 3. Gives the rows of <wt, ct1 ok> and the value <wt, ct1 ok> + bl at the first prime."""
        view, wt = Hash("reshare-view", self.relay.rid, fresh), weights_of(self.relay.rid, fresh, self.n)
        sent = tags + [b"".join(self.cheater.tag(2 + k, "weights", view) for k in range(3))]
        lists = {p.index: read_q(p.step6(reply), BLINDS) for p, reply in zip(news[:3], self.relay.after5(sent))}
        return rows_on(self.loaded, wt), (through(lists, 0) - weighed(self.loaded, wt, np.zeros((6, self.n), dtype=np.int64)))[0]

    def first_run(self):
        self.relay, olds, news = self.wide.start(S)
        self.replies, self.cheater = greet(self.relay, olds, news), news[3]
        self.before = [p.clone() for p in news]
        self.greetings, self.fresh = self.relay.seen[1], b"".join(p.step4(r) for p, r in zip(news, self.replies))
        self.tags = [p.step5(self.fresh) for p in news[:3]]
        self.first = self.at_zero(news, self.fresh, self.tags)

    def again(self, run, hit, repeat):
        """The parties in hit run steps 4 to 6 again, as copies or as new processes on their old strings."""
        if repeat:
            news = self.wide.start(S, olds=[])[2]
            greeting = self.relay.after1([news[k - 2].step1() if k > 1 and k - 1 in hit else x for k, x in enumerate(self.greetings)])
            [news[i - 1].step2(greeting[i + 1]) for i in hit]
        else:
            news = [p.clone() for p in self.before]
        fresh, tags = self.fresh[:192] + seed("other bytes", 64, run), list(self.tags)
        for i in hit:
            news[i - 1].step4(self.replies[i - 1])
            tags[i - 1] = news[i - 1].step5(fresh)
        rows, value = self.at_zero(news, fresh, tags)
        return (self.first[0] - rows) % QS[0], (self.first[1] - value) % QS[0], "lists kept back"

    def true(self, rows, values):
        ok = self.deal.ring.ev1(self.deal.secret["ok"], 0).ravel()
        return int(((rows * ok % QS[0]).sum(axis=1) % QS[0] == values).sum()) if rows.any() else 0


by_place = lambda rid, fresh, n: weights_of(rid, fresh, n).reshape(3 * n, BLINDS).T
PLAYS = {
    "1, another table, no test of its hash": lambda w, k: w.pair(k, ["table"], dict(loaded=w.false)),
    "2, split bytes, no test of the tags": lambda w, k: w.pair(k, ["weights"], split=True),
    "3, weights read in another order": lambda w, k: w.pair(k, second=dict(read=by_place)),
    "4, all honest parties copied": lambda w, k: w.again(k, [1, 2, 3], False),
    "5, all their strings repeat, told again": lambda w, k: w.again(k, [1, 2, 3], True),
}
CONTROLS = {
    "1, all rules": lambda w: w.pair(0, second=dict(loaded=w.false)),
    "2, all rules": lambda w: w.pair(0, split=True),
    "3, equal builds": lambda w: w.pair(0),
    "4, party 3 is not copied": lambda w: w.again(0, [1, 2], False),
    "5, the string of party 3 serves one run": lambda w: w.again(0, [1, 2], True),
}
worlds = {c: World(c) for c in (60, 6, 10)}
for w in worlds.values():
    w.first_run()
for (name, play), (other, control) in zip(PLAYS.items(), CONTROLS.items()):
    w = worlds[60]
    try:
        rows, values, stop = control(w)
        report("control", f"{other}: the run stores: {not stop}; equations on ok", w.true(rows, values))
    except Refuse as stop:
        report("control", f"{other}: stopped at {stop}; equations on ok", False)
    rows, values, stop = play(w, 0)
    report("play", f"{name}, degree 15360: {w.true(rows, values)} of 40 true equations of rank {solve(rows[:, :64], values, QS[0])[0]}, "
           f"end: {stop}", w.true(rows, values) == 40)
    for w in (worlds[6], worlds[10]):
        got = [play(w, k) for k in range(-(-w.n // BLINDS))]
        ok = key_from_rows(w.loaded, np.vstack([g[0] for g in got]), np.concatenate([g[1] for g in got]))
        report("play", f"{name}, degree {w.n}: {len(got)} pairs of lists give ok and a forgery",
               ok is not None and (ok == w.deal.secret["ok"]).all() and forges(w.deal.pk, s1_from_ok(w.loaded, ok)))
print("by the rule n / 40,", 15360 // BLINDS, "pairs of lists suffice at degree 15360; attacks-graupel-reshare-dealers.py solves a system of this size")

w = worlds[60]
relay, olds, news = w.move.start(S, new2=dict(read=by_place))
fresh, lists = to_lists(relay, news, greet(relay, olds, news))
value = (through({i: read_q(lists[i - 1], BLINDS) for i in (1, 3)}, 2) - read_q(lists[1], BLINDS)) % M6
gap = weights_of(relay.rid, fresh, w.n) - by_place(relay.rid, fresh, w.n)
on = lambda x: int((weighed(w.loaded, gap, x)[0] == value[0]).sum())
assert on(news[1].point[:, :w.n]) == 40
try:
    store(relay, news, lists)
    sys.exit("unexpected results: the run stores")
except Refuse as stop:
    report("control", f"3, nobody corrupt: 40 equations on the new share of party 2, which the run drops at {stop}; equations on ok",
           on(rns(w.deal.secret["ok"])))

w, PAGE, AT = worlds[60], 4096, 7 * 1024
R, whole = w.deal.ring, w.deal.records[1]["share"]
ends, lost = set(), range(AT * 8 // 28, (AT + PAGE) * 8 // 28 + 1)


def hole(run, damaged):
    """Equations on the residues that the page held, at the first prime."""
    w.deal.records[1]["share"] = whole[:AT] + bytes(PAGE) + whole[AT + PAGE:] if damaged else whole
    relay, olds, news = w.move.start(S, run)
    w.deal.records[1]["share"] = whole
    fresh, lists = to_lists(relay, news, greet(relay, olds, news))
    try:
        store(relay, news, lists)
        ends.add("stored")
    except Refuse as stop:
        ends.add(str(stop))
    value, rest = through({1: read_q(lists[0], BLINDS), 2: read_q(lists[1], BLINDS)}, 0), Q // QS[0]
    small = centred(sum(value[k].astype(object) * (rest // QS[k]) * pow(rest // QS[k], -1, QS[k]) for k in range(1, 6)), rest)
    p, zetas, _, m7, _, m11, _ = R.at[0]
    x = rows_on(w.loaded, weights_of(relay.rid, fresh, w.n)).reshape(-1, 256)
    _mix(x, m11, BLINDS * 6, 1, p)
    for k in range(BLINDS):
        _mix(x[60 * k:60 * k + 60], m7, 1, 10, p)
    _intt(x, p, zetas, 1)
    rows = np.hstack([x[:, :1], -x[:, :0:-1]]).reshape(BLINDS, -1)[:, lost] % p
    return rows, ((small - value[0]) * pow(weight_at(S, 0, 1), -1, p) % p).astype(np.int64)


damaged = read_q(whole[:AT] + bytes(PAGE) + whole[AT + PAGE:], w.n)[0]
missing = (read_q(whole, w.n)[0] - damaged)[lost] % QS[0]
holds = lambda rows, values: int(((rows * missing % QS[0]).sum(axis=1) % QS[0] == values).sum())
report("control", "6, a whole share: equations on these residues", holds(*hole(0, False)))
report("play", f"6, a page of zeros: {holds(*hole(0, True))} of 40 true equations in one run", holds(*hole(0, True)) == 40)
ends.clear()
got = [hole(k, True) for k in range(-(-len(lost) // BLINDS))]
found = solve_large(np.vstack([np.hstack([r, v[:, None]]) for r, v in got]).astype(np.int32), QS[0])
report("play", f"6, a page of zeros: {len(got)} runs, each stopped at {ends}, give the {len(lost)} residues that it touched", ends == {"R5"} and found and (found[0] == missing).all())
