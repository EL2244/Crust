"""check.py [FILE...]  forms the values of the files in ../vectors again and compares them: all, or the files named.
All take about three minutes. It needs the packages of ../../rime/reference/requirements.txt."""
import pathlib
import sys

import keys
from coordinator import Coordinator
from group import FORMS, ROWS, Group, Pool, fips, grid, image, le, members, np, num, row, split, sums
from party import Keeper, read_list
from pools import Making, Own, PoolRelay, alias_table
from core import Abort, times, xor


def digest(data): return fips.shake256(data).read(32)


class Lines:
    def __init__(v, path):
        v.left = [x.split(" =") for x in path.read_text().splitlines() if x and x[0] != "#"]
        assert v.left, "the file holds no value"

    def take(v, name):
        got, value = v.left.pop(0)
        assert got == name, f"{got} stands where {name} is due"
        return value.strip()

    def same(v, name, value):
        if v.take(name) != (value if isinstance(value, str) else value.hex()):
            sys.exit(f"the value {name} differs, {len(v.left)} lines before the end")


def approved(k, request):
    """An application that approves what it is asked."""
    x = read_list(request)
    return k.g.did, k.g.gid, k.i, x.S, x.ctx, x.msg


def steps(v):
    """Runs after the pools, on dealt keys and ideal kits."""
    while v.left:
        form, number, T, N, team, S, *plan = map(int, v.take("run").split())
        names = bytes.fromhex(v.take("rho gid sid pid toss"))
        gid, sid, pid, toss = split(names[32:], 64)
        g = Group(form, number, T, N, team, names[:32], gid, sid)
        held = [(split(bytes.fromhex(v.take("seeds")), 32), split(bytes.fromhex(v.take("keys")), 32)) for _ in range(N)]
        shares = [keys.signer(g, i, dict(zip(g.held(i), x)), dict(enumerate(y, 1))) for i, (x, y) in enumerate(held, 1)]
        kits = [[(x[0], num(x[1:])) for x in split(bytes.fromhex(v.take("kits")), 17)] for _ in g.places(S)]
        g.publish(sum(image(g.P, g.rho, x) for x in {U: x for a in shares for U, x in a.pieces.items()}.values()))
        ks, o = [Keeper(shares[i - 1]) for i in g.places(S)], Pool(g, S, 64, 64 * g.three, pid, toss)
        for k in ks:
            own = Own(k.a, S, o.J, o.K, pid, toss)
            own.kits = {G: kits[G] for G in own.own}
            k.keep(own)

        def net(step, asks):
            if step == "close":
                return [k.close(x) for k, x in zip(ks, asks)]
            call = lambda k, x: k.list(x, approved(k, x)) if step == "list" else getattr(k, "call" if step == "free" else step)(x)
            replies = [call(k, x) for k, x in zip(ks, asks)]
            name = {"score": "test", "flags": "test", "release": "call", "reclaim": "free"}.get(step, step)
            v.same(name + " asks", digest(b"".join(asks)))
            v.same(name + " replies", digest(b"".join(replies)))
            return replies
        c, signed = Coordinator(g, net), 0
        while signed < 2:
            if len(c.free) < plan[0]:
                c.stock(o, 6)
            if (sig := c.list(o, sum(1 << i - 1 for i in members(S)[:T]), plan, b"ctx", bytes([signed]))) is not None:
                v.same("signature", digest(sig))
                signed += bool(sig)


class World:
    """The runs of ../tests/common, with the seeds and the transcript of ../../common/harness."""

    def __init__(w, label): w.label, w.log, w.phase, w.step = label, [], 0, 0
    def seed(w, use, i, count, size=32): return fips.shake256(b"harness/seed" + le(count, 8) + f"{w.label}/{use}/{i - 1}".encode()).read(size)
    def begin(w, phase): w.phase, w.step = phase, 0
    def transcript(w): return digest(b"".join(w.log))
    def note(w, up, i, x): w.log.append(bytes([w.phase, up]) + le(w.step, 8) + le(i - 1, 8) + le(len(x), 8) + x)

    def carry(w, ids, asks, call, replies=True):
        """One round or delivery. A party that refuses gives its Abort in the place of a reply."""
        out = []
        for i, x in zip(ids, asks):
            w.note(0, i, x)
        for at, (i, x) in enumerate(zip(ids, asks)):
            try:
                out.append(call(at, x))
                if replies:
                    w.note(1, i, out[-1])
            except Abort as e:
                out.append(e)
        w.step += 1
        return out

    def passed(w, *how):
        out = w.carry(*how)
        for x in out:
            if isinstance(x, Abort):
                raise x
        return out

    def key(w, form, number, T, N, team):
        ids = range(1, N + 1)
        w.seeds = [w.seed("seed", i, 0) for i in ids]
        w.description = keys.describe(form, number, T, team, b"demo", [keys.identity(x)[0] for x in w.seeds])
        for count in range(64):
            relay, runs = keys.Relay(w.description), [keys.KeyGen(w.seeds[i - 1], w.description, w.seed("run", i, count)) for i in ids]
            out = w.passed(ids, [b""] * N, lambda at, _: runs[at].message())
            for _ in range(4):
                out = w.carry(ids, relay.round(out), lambda at, x: runs[at].step(x))
            if refused := [x for x in out if isinstance(x, Abort)]:
                assert str(refused[0]) == "V9", refused[0]
                continue
            w.data = relay.finish(out)
            w.ks = [Keeper(a) for a in w.passed(ids, [w.data] * N, lambda at, x: keys.recover(w.seeds[at], w.description, x), False)]
            w.g = keys.check(w.description, w.data)
            w.c, w.S, w.approvers = Coordinator(w.g, w.net), 2**N - 1, 2**T - 1
            return

    def made(w, J, K, number):
        """The pools of the places of S, and the coordinator's record."""
        w.begin(1)
        relay, ids = PoolRelay(w.g, w.S, J, K), w.g.places(w.S)
        runs = [Making(w.ks[i - 1].a, relay.request, w.seed("pool", i, number, 96)) for i in ids]
        out = w.passed(ids, [relay.request] * len(ids), lambda at, _: runs[at].toss())
        while not relay.pool:
            asks = relay.round(out)
            out = w.passed(ids, asks, lambda at, x: runs[at].step(x), not relay.pool)
        return out, relay.pool

    def pool(w, J, K):
        out, o = w.made(J, K * w.g.three, 0)
        for own in out:
            w.ks[own.i - 1].keep(own)
        return o

    def net(w, step, asks):
        ids = w.g.places(w.S)

        def call(at, x):
            k = w.ks[ids[at] - 1]
            if step == "list":
                return k.list(x, approved(k, x) if w.approvers >> k.i - 1 & 1 else None)
            return getattr(k, "call" if step == "free" else step)(x)
        return asks and w.passed(ids, asks, call, step not in ("take", "close", "reclaim", "free"))


def key_generation(v):
    for form, number, T, N, team in (0, 1, 2, 3, 0), (0, 12, 3, 5, 0), (1, 13, 3, 4, 3), (2, 16, 4, 5, 13):
        w = World("vectors")
        w.key(form, number, T, N, team)
        v.same(f"case {number}", f"{FORMS[form].decode().title()} row {number} t {T} n {N} team {team}")
        for name, x in ("seeds", b"".join(w.seeds)), ("description", digest(w.description)), ("messages", w.transcript()), \
                       ("data", digest(w.data)), ("gid", w.g.gid), ("key", digest(w.g.pk)):
            v.same(f"{name} {number}", x)


def whole_runs(v):
    for form, number in [(0, 1), (0, 4), (0, 7), (0, 10)] + [(form, number) for number in range(13, 17) for form in (1, 2)]:
        w, sig = World("vectors 1"), None
        w.key(form, number, *[(2, 3, 0), (3, 4, 3), (3, 4, 5)][form])
        o = w.pool(16, 32)
        w.begin(1)
        w.c.stock(o, 12)
        w.begin(2)
        while not sig and w.c.free and (form or o.counter < o.K):
            sig = w.c.list(o, w.approvers, (12, 5, 4, 3 * (form == 2)), b"ctx", b"a message")
        v.same(f"transcript {FORMS[form].decode().title()} {number}", w.transcript())
        v.same(f"signature {FORMS[form].decode().title()} {number}", digest(sig))


def late_claim(v):
    """The coordinator claims a pass at place 64 of a stage, and no seal opens."""
    w = World("vectors late")
    w.key(0, 1, 2, 3, 0)
    o = w.pool(64, 64)
    w.c.stock(o, 64)

    def net(step, asks):
        if step != "release":
            return w.net(step, asks)
        r = w.net(step, [x[:16] + bytes([64]) + x[17:] for x in asks])
        v.same("replies", digest(b"".join(r)))
        seals = [xor(*[split(r[l][1600:], 32)[w.g.partners(l).index(p)] for l in w.g.partners(p)]) for p in range(3)]
        assert all(refused(k.reclaim, x[:16] + seal) for k, x, seal in zip(w.ks, asks, seals))
        raise Stop
    w.c.net = net
    assert refused(w.c.list, o, w.approvers, (64, 64, 1, 0), b"", b"m")


class Stop(Abort):
    """A run stops before a step."""

    def __init__(e): super().__init__("stop")


def refused(call, *x):
    try:
        call(*x)
    except Abort:
        return True


class Script(World):
    """The lines of refusals.txt. Each method gives the value of the line that bears its name."""

    def key(w, *terms):
        super().key(*terms)
        w.sets, w.lists = {}, 0
        return w.g.gid[:16]

    def on(w, S):
        w.S, w.ids, w.approvers = S, w.g.places(S), sum(1 << i - 1 for i in members(S)[:w.g.T])
        return w.sets.setdefault(S, (Coordinator(w.g, w.net), []))

    def counts(w, *places): return " ".join(f"{len(k.free)}/{len(k.lists)}" for k in (w.ks[w.ids[at] - 1] for at in places or range(len(w.ids))))

    def pool(w, S, J, K, number, turn):
        _, pools = w.on(S)
        out, o = w.made(J, K, number)
        kept = [not refused(w.ks[w.ids[(at + turn) % len(out)] - 1].keep, own) for at, own in enumerate(out)]
        pools += [o] * all(kept)
        return str(kept).lower()

    def forget(w, S, at):
        c, pools = w.on(S)
        o = pools.pop(at)
        c.forget(o)
        for i in w.ids:
            w.ks[i - 1].forget(o.name)
        return w.counts()

    def stop(w, asks):
        w.asks, w.replies = asks, [b""] * len(asks)
        return digest(b"".join(asks))[:8]

    def net(w, step, asks):
        w.left -= step == w.wanted
        if step == w.wanted and not w.left:
            w.asks = asks
            raise Stop
        return super().net(step, asks)

    def block(w, K, step=None, nth=1):
        (c, pools), w.wanted, w.left = w.on(w.S), step, nth
        c.stock(pools[-1], K)

    def stock(w, S, K):
        w.on(S)
        return w.block(K) or w.counts()

    def reach(w, S, step, nth, places):
        c, pools = w.on(S)
        try:
            if step in ("commit", "open", "take"):
                w.block(places, step, nth)
            while True:
                while len(c.free) < places:
                    w.block(6)
                w.lists, w.wanted, w.left = w.lists + 1, step, nth
                c.list(pools[-1], w.approvers, (places, 2, 2, 2 * (w.g.form == b"slots")), b"c", bytes([w.lists]))
        except Stop:
            return w.stop(w.asks)

    def end(w):
        for k in (w.ks[i - 1] for i in w.ids):
            for name in list(k.lists):
                k.close(name)
            k.drop_blocks()
        return w.counts()

    def started(w, runs, relay, ask, first):
        value, w.runs, w.relay = w.stop([ask] * len(runs)), runs, relay
        w.replies = [first(x) for x in runs]
        return value

    def making(w, S, number):
        w.on(S)
        relay = PoolRelay(w.g, S, 16, 16 * w.g.three)
        return w.started([Making(w.ks[i - 1].a, relay.request, w.seed("pool", i, number, 96)) for i in w.ids], relay, relay.request, Making.toss)

    def keying(w, number):
        w.ids = w.g.all
        runs = [keys.KeyGen(w.seeds[i - 1], w.description, w.seed("run", i, number)) for i in w.ids]
        return w.started(runs, keys.Relay(w.description), w.description, keys.KeyGen.message)

    def go(w, rounds):
        asks = w.relay.round(w.replies)
        for _ in range(1, rounds):
            asks = w.relay.round([run.step(x) for run, x in zip(w.runs, asks)])
        return w.stop(asks)

    def stored(w):
        w.ids = w.g.all
        return w.stop([w.data] * w.g.N)

    def call(w, at, call, x):
        i = w.ids[at]
        k, seed, gid = w.ks[i - 1], w.seeds[i - 1], xor(w.g.gid, le(call == "list-other-key", 64))
        if call.startswith("toss"):
            fresh = {"toss-zero": bytes(48) + b"\1" * 48, "toss-zero-later": b"\1" * 48 + bytes(48), "toss-equal": b"\1" * 96}
            return Making(k.a, x, fresh.get(call, w.seed("pool", i, 99, 96))).toss()
        if call.startswith("start"):
            return keys.KeyGen(bytes(32) if "seed" in call else seed, x, {"start-zero": bytes(32), "start-own": seed}.get(call, w.seed("run", i, 99))).message()
        if call.startswith("recover"):
            return bytes([keys.recover(b"\7" * 32 if "stranger" in call else seed, w.description, x).i])
        if call.startswith("list"):
            return k.list(x, (xor(w.g.did, le(call == "list-other-description", 64)), gid, i + (call == "list-other-party"), w.S ^ 12 * (call == "list-other-set"), b"c", bytes([w.lists])))
        if call == "step":
            return out if isinstance(out := w.runs[at].step(x), bytes) else b""
        return keys.check(w.description, x).gid if call == "check" else getattr(k, {"help": "list", "free": "call"}.get(call, call))(x)

    def tried(w, at, call, start, size, new):
        x = w.asks[at]
        try:
            w.replies[at] = w.call(at, call, x[:start] + bytes.fromhex(new[1:]) + x[start + size:])
            return f"{digest(w.replies[at])[:8].hex()} {w.counts(at)}"
        except Abort:
            return f"refused {w.counts(at)}"


def refusals(v):
    w, count = Script("refusals"), 0
    while len(v.left) > 1:
        name = v.left[0][0]
        what, *terms = name.split()
        value = getattr(w, "tried" if what == "try" else what)(*[int(x) if x.isdigit() else x for x in terms])
        count += what == "try" and value.startswith("refused")
        v.same(name, value)
    v.same("refused", str(count))


def tables(v):
    """The lines of rows.txt, kits.txt and round.txt."""
    for name, _ in list(v.left):
        what, number, *centre = name.split()
        if centre:
            v.same(name, digest(b"".join(le(x, 14) for x in sums(grid(row(int(number))), int(centre[1]))[1])))
        elif what == "row":
            v.same(name, " | ".join(map(str, ROWS[int(number)])).replace("(0, 0)", "stock").replace("(", "").replace(")", ""))
        else:
            v.same(name, " ".join(f"{x:020x}" if what == "thr" else str(x) for x in alias_table(int(number))[what == "alias"]))


def scores(v):
    """The lines of score.txt, on the inputs of ../../calc/variants/ogive_integers.py."""
    stream = lambda label, size: fips.shake256(label.encode()).read(size)
    vector = lambda a, *m: np.array([(a * p * p + p) % m[p >= 1280] - m[p >= 1280] // 2 for p in range(2816)])
    challenge = np.array([(p % 5 == 0 and p < 245) * (1 - 2 * (p // 5 % 2)) for p in range(256)])
    for name, _ in list(v.left):
        what, number, *x = (int(y) if y[-1].isdigit() else y for y in name.split())
        g = Group(0, number, 2, 3, 0, None, None, None)
        if what == "tie":
            b = split(stream("tie", 5320), 8)
            for at, count, value in (0, 8, x[1]), (36, 36, x[2]):
                for p in range(x[0]):
                    b[at + p:at + 4 * count:4] = [bytes([255 * (value >> r & 1)]) * 8 for r in range(count)]
            out = (g.noise(b"".join(b), bytes(8)) or ["fails"])[:2]
        elif what in ("count", "shifted"):
            W = vector(x[0] + 2, 201, 151) if what == "count" else times(challenge, vector(x[0], 13, 13))
            out = [g.count(vector(x[0], 200001, 40001), W, *x[1:])]
        else:
            out = g.constants() if what == "constants" else [g.total(*x)] if what == "total" else g.noise(stream(name, 5320), stream("dither", 8))
        v.same(name, " ".join(map(str, out)))


PLAYS = {"score.txt": scores, "rows.txt": tables, "kits.txt": tables, "round.txt": tables, "steps.txt": steps, "keys.txt": key_generation, "runs.txt": whole_runs, "late.txt": late_claim, "refusals.txt": refusals}
if __name__ == "__main__":
    for path in map(pathlib.Path, sys.argv[1:] or [pathlib.Path(__file__).resolve().parents[1] / "vectors" / name for name in PLAYS]):
        lines = Lines(path)
        PLAYS[path.name](lines)
        assert not lines.left, f"{path.name} holds lines that no run forms"
        print(f"{path.name}: all values agree", flush=True)
