"""The parties of packed_responses_inputs.py: each step takes one message and makes the tests of Tables A to C of proofs/packed-responses.md."""
from functools import lru_cache
from math import gcd

from _packed_rings import *


class Lister(Party):
    """Whoever fixes the list of rows for a deployment."""

    @step("r")
    def admit(s, r):
        f, T, N, n, size, g = r["f"], r["T"], r["N"], r["n"], r["N"] if r["universe"] == "all" else r["T"], r["N"] - r["n"] + 1
        D, teams, sigma = lcm(*range(1, g + 1)) * (1024 if r["base"] == "ramp" else 1), r["teams"], sqrt(32 * r["V"])
        must(all(r["p1"] % x for x in range(2, 256)) and r["p1"] < 2**16 and gcd(r["p1"], r["p2"]) == 1 and r["p1"] * r["p2"] >= 1048183 and gcd(r["p1"] * r["p2"], D) == 1 and sigma >= 1.37 * r["p1"])
        must(len(set(r["lanes"]) | set(range(1, N + 1))) == N + r["TO"] - f and f < r["TO"] <= size and n <= r["TO"] and f < T <= N and r["gates"] in ("gates", "tags"))
        must((r["universe"] == "all" or r["TO"] == T) and (r["base"] == "turns" or 2 * f < T) and (not teams or n < N) and (r["base"] != "ramp" or r["universe"] != "all" or r["seeds"] == "set-up"))
        must((r["base"] != "pingo" or r["universe"] != "all") and (r["T0"] == T or r["lists"] or teams) and r["seeds"] in ("set-up", dict(pingo="roots").get(r["base"], "pieces")))
        must((not r["grid"] or (r["grid"] >= 22 and (Q - 1) // 16 % r["grid"] == 0 and r["base"] != "pingo")) and (not r["lists"] or r["rounds"] == 3 and r["base"] != "pingo"))
        s.need(size_of_the_universe=size >= f + 2, majority_in_the_set_up=r["seeds"] != "set-up" or 2 * f + 1 <= N,
               universe_in_turns=r["base"] != "turns" or r["universe"] == "all", set_up_in_turns=r["base"] != "turns" or r["seeds"] == "set-up",
               no_family=r["base"] != "ramp" or r["seeds"] == "set-up" or len(r["blocks"]) == len(sets(range(N), T - 1)),
               source_fits_the_universe=r["base"] != "ramp" or r["universe"] == "all" or r["seeds"] != "set-up",
               groups_fit=r["seeds"] == "set-up" or T - f <= g,
               all_sign_on_a_set_up=r["base"] != "pingo" or r["seeds"] != "set-up" or T == N, teams_on_a_set_up=r["base"] != "pingo" or r["seeds"] != "set-up" or bool(teams),
               majority_under_lists=not r["lists"] or 2 * f + 1 <= T,
               count_of_approvers=f < r["T0"] <= (N if teams else T),
               cap_on_listings=not r["lists"] or r["J"] * r["p"]**(n - f) <= 1,
               partition=not teams or (len(teams) == n > f and sorted(sum(teams, ())) == list(range(1, N + 1))))
        return True


def must(holds):
    """A test for which no play is written."""
    if not holds:
        raise Refused("other")


@lru_cache(None)
def weights(lanes, u, at, m): return np.array([basis(lanes, s, at, m) * basis((x, *u), 0, at, m) % m for s, x in enumerate(lanes)])


class Holder(Party):
    def __init__(s, net, i, rows):
        super().__init__(net, i, i in net.C)
        s.i, s.rows, s.setups, s.admitted, s.store, s.ok = i, rows, {}, set(), {}, set()
        s.keys, s.states, s.stocks, s.lists = {}, {}, {}, {}

    def uses(s, rule):
        """For a rule on how a value is formed, which all parties read alike."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def approved(s, gid, S, msg):
        """ok holds the words of the application as (key, signer set, message), where None stands for all sets. Approve, and Reveal on a ramp, read no set."""
        key, among = s.keeps("approval names the key"), s.keeps("approval names S") and S is not None
        return any(m == msg and (g == gid or not key) and (X in (None, S) or not among) for g, X, m in s.ok)

    # Table A
    @step("origin", "name", "N")
    def admit(s, origin, name, N):
        """The caller finds each of the N parties of the description at its number. By (S1) an own set-up also lists no stranger and no holder at a second number."""
        must(name in s.setups)
        held, named, own = s.setups[name]["holders"], tuple(range(1, N + 1)), origin == "own run"
        s.need(only_holders_at_admission=not own or set(held) <= set(named), numbers_at_admission=held[:N] == named and not (own and set(held[N:]) & set(named)))
        s.admitted.add((origin, name))
        return True

    def fits(s, desc):
        r, up = s.rows.get(desc["number"]), s.setups.get(desc["setup"])
        s.need(row_in_the_list=r is not None)
        r = r or desc["row"]
        must(desc["digest"] == H(r) and desc["version"] == 3 and (desc["setup"] is None) == (r["seeds"] != "set-up"))
        if r["seeds"] == "set-up":
            must(up)
            s.need(admitted=(up["origin"], desc["setup"]) in s.admitted, f_of_the_set_up=up["f"] == r["f"],
                   count_of_holders=len(up["holders"]) == r["N"], own_place_in_the_set_up=up["holders"].index(s.i) + 1 == s.i)
        return r, up

    @step("desc")
    def take(s, desc): return bool(s.fits(desc))

    @step("gid", "seeds?")
    def load(s, gid, seeds=None):
        must(gid in s.store)
        st = s.store[gid]
        if seeds and not s.keeps("seeds from the store"):
            s.setups[st["desc"]["setup"]] = seeds
        r, up = s.fits(st["desc"])
        s.keys[gid] = dict(st, gid=gid, row=r, up=up)
        return True

    def restart(s):
        s.store = {gid: st for gid, st in s.store.items() if st["desc"]["row"]["base"] != "ramp"}      # a ramp keeps its key in memory
        if s.keeps("a restart drops stocks"):
            s.stocks.clear()
        for x in s.stocks.values():
            x.update(mark=["free"] * len(x["mark"]), count=[0] * len(x["mark"]))
        s.keys, s.states, s.lists = {}, {}, {}

    def key(s, gid, form):
        must(gid in s.keys)
        k = s.keys[gid]
        s.need(steps_of_the_form=form is None or (k["row"]["lists"], k["row"]["base"] == "pingo") == form)
        return k, k["row"]

    def seeds(s, k, S):
        """The seeds of the sets that miss this party: from the set-up, or hashed from pieces or roots for the signer set."""
        r, out = k["row"], {}
        if r["seeds"] == "set-up":
            return {u: x for u, x in k["up"]["seeds"].items() if r["universe"] == "all" or set(u) <= set(S)}
        S = range(1, r["N"] + 1) if r["universe"] == "all" else S      # no listed row hashes seeds for all holders
        must(s.i in S)
        for u in sets(set(S) - {s.i}, r["f"]):
            group = set(S) - set(u)
            common = [x for v, x in k["seeds"] if not group & set(v)]
            s.need(size_of_a_group=len(group) <= r["N"] - r["n"] + 1, no_empty_list=bool(common))
            out[u] = flow(32, "set", k["gid"], group, common)
            s.net.rule(common, out[u])
            if all(x in s.net.known for x in common):
                s.net.tell(out[u])
        return out

    def works(s, k, W):
        """W is a worker set: f + 1 parties in no block, T parties on a ramp, one member of each team."""
        r = k["row"]
        return rising(W) and set(W) <= set(k["pair"]) | {s.i} and len(W) == r["n"] and not any(set(W) <= set(u) for u in r["blocks"])

    def members(s, k, X, size): return rising(X) and len(X) == size and set(X) <= set(k["pair"]) | {s.i}
    def share(s, k, W): return k["ring"].share([(x, len(set(W) - set(u))) for u, x in k["pieces"] if x is not None and set(W) - set(u)])
    def masks(s, k, among, m, *label): return sum((1 if l > s.i else -1) * k["ring"].stream(k["pair"][l], m, k["ring"].d, label) for l in among if l != s.i)
    def named(s, k, S, pool=None): return pool or (k["gid"] if s.uses("labels name the key") else 0, S if k["row"]["base"] == "ramp" else 0)

    def mask(s, k, W, S, name):
        ring = k["ring"]
        out = s.share(k, W)[0] + s.masks(k, W, ring.p1, "open", name, W if s.uses("masks name the worker set") else 0)
        return (out + sum(ring.stream(x, ring.p1, ring.d, "lasting", u, name) for u, x in s.seeds(k, S).items() if s.i == min(set(W) - set(u), default=0))) % ring.p1

    @step("gid", "W", "S?")
    def open(s, gid, W, S=None):
        k, r = s.key(gid, None)
        must(r["base"] != "pingo")
        s.need(worker_set_at_Open=s.works(k, W), own_place_at_Open=s.i in W)
        return s.mask(k, W, S if (r["base"], r["universe"]) == ("turns", "signers") else W, s.named(k, W))      # no listed row reads S

    # Classes, points and responses
    def piece(s, k, seed, u, i, name, j, e):
        if k["row"]["base"] != "pingo":
            name = k["gid"], name if s.uses("class names cm") else 0
        return k["ring"].stream(seed, k["ring"].p1, k["ring"].d, "class", u, name, i if s.uses("class names its owner") else 0, j if s.uses("class names the attempt") else 0, e)

    def owned(s, k, u, i): return i not in u and (s.uses("class over all sets") or u == sets(set(range(1, k["row"]["N"] + 1)) - {i}, k["row"]["f"])[-1])

    def draw(s, k, S, name, j, token):
        ring, seeds = k["ring"], s.seeds(k, S)
        for e in range(1, 1025):
            cls = sum((s.piece(k, x, u, s.i, name, j, e) for u, x in seeds.items() if s.owned(k, u, s.i)), ring.zero())
            got = ring.nonce(k["pub"], k["own"], cls, token, j, e)
            if got:
                return got[0], got[1], e
        raise Refused("draws")

    def sends(s, x):
        """The game counts a nonce from the step that sends sd."""
        s.net.nonces.update({} if s.corrupt else {(x["tk"], j): np.concatenate(y[:2]) for j, y in enumerate(x["y"])})
        return x["sd"]

    def point(s, k, S, W, names, j, draws, c, lasting):
        ring, lanes = k["ring"], k["row"]["lanes"]
        out = ring.zero()
        for u, x in s.seeds(k, S).items():
            a = sum(s.piece(k, x, u, i, name, j, e) for i, name, e in zip(W, names, draws) if s.owned(k, u, i)) - ring.times(c, ring.stream(x, ring.p1, ring.d, "lasting", u, lasting))
            out = out + a % ring.p1 * np.resize(weights(lanes, u, s.i, ring.p1), ring.d) % ring.p1
        return np.add.reduceat(out, np.arange(0, ring.d, len(lanes))) % ring.p1

    def lock(s, k, l, g, call):
        """The lock seed of the point of l toward g."""
        ends = (l, g) if s.uses("lock names its ends in order") else sorted((l, g))
        return s.net.F(k["pair"][g if l == s.i else l], "point-lock", call[0] if s.uses("lock names lb") else 0, call[1] if s.uses("lock names the attempt") else 0, ends)

    def locked(s, k, point, among, call):
        ring = k["ring"]
        return (point + sum(ring.stream(s.lock(k, s.i, g, call), ring.p1, len(point), "cover", s.i, g) for g in among if g != s.i and s.uses("locks"))) % ring.p1

    def log(s, call, W, flag, nonce, c, share, ring, **more):
        if not s.corrupt and isinstance(ring, Forms):
            s.net.sent.setdefault(call, dict(W=W, by={}, true=True, **more))["by"][s.i] = flag, nonce, np.concatenate([ring.times(c, x) for x in share[:2]])

    def test(s, k, x, j, share, pick, lb, a):
        s.net.tests += [] if s.corrupt else [(x["tk"], j)]
        return bool(pick) and (s.corrupt or k["ring"].accept(x["y"][j], share, pick[1], H("coin", x["tk"], lb, a)))

    def response(s, k, x, j, call, pick, flag, O, **more):
        """The three parts for attempt j of the state or stock x."""
        ring, W, share = k["ring"], x["W"], s.share(k, x["W"])
        high = x["y"][j][1] + ring.times(pick[1], share[1]) + s.masks(k, W, ring.p2, "high-mask", call[0], call[1] if s.uses("mask names the attempt") else 0)
        own = s.point(k, x["S"], W, x["cms"], j, [e[j] for e in x["draws"]], pick[1], s.named(k, x["S"]))
        s.log(call, W, flag, (x["tk"], j), pick[1], share, ring, under=(k["gid"], x["S"]), **more)
        return dict(high=high % ring.p2, seeds={l: s.lock(k, l, s.i, call) for l in O if l != s.i and l in k["pair"]}, point=s.locked(k, own, W, call))

    # Table B
    def state(s, hd, at):
        must((hd, at) in s.states)
        return s.states.pop((hd, at)) if s.keeps("a step uses up its state") else dict(s.states[hd, at])

    def signers(s, k, S, W):
        r = k["row"]
        return s.members(k, S, r["T"]), r["helpers"] and not r["lists"] or set(W) <= set(S)

    @step("gid", "K", "S?", "W?")
    def commit(s, gid, K, S=None, W=None):
        k, r = s.key(gid, None)
        must(r["base"] != "pingo" and 1 <= K <= r["K"] and (S is not None) == (r["lists"] or r["universe"] != "all" or W is not None))
        s.need(steps_of_the_form=bool(W) == r["lists"])
        if W:
            size, holds = s.signers(k, S, W)
            s.need(worker_set_at_Commit=s.works(k, W) and s.i in W, size_of_S_at_Commit=size, S_holds_W=holds)
        elif S:
            s.need(size_of_S_at_Commit=s.members(k, S, r["T"]) and s.i in S)
        tk = s.fresh()
        sd = s.net.F(k["own"], "sd", tk, size=48)
        cm = H("commit", gid, s.i, sd)
        made = [s.draw(k, S, cm, j, tk) for j in range(K)]
        x = s.states[tk, "reveal"] = dict(gid=gid, tk=tk, sd=sd, cm=cm, K=K, S=S, W=W, y=[m[0] for m in made], e=tuple(m[2] for m in made))
        return dict(hd=tk, cm=cm, draws=x["e"], sw=(np.array([m[1] for m in made]) + pad(k, s.i, sd, K)) % k["ring"].mod)

    def ak(s, k, p, i, mu): return s.net.F(k["pair"][p if i == s.i else i], "approve", p, k["gid"], mu)

    @step("gid", "W", "msg")
    def approve(s, gid, W, msg):
        k, r = s.key(gid, (False, False))
        must(r["base"] == "turns" and s.works(k, W) and s.i not in W)
        s.need(approval=s.approved(gid, None, msg))
        return {i: s.ak(k, s.i, i, k["ring"].mu(k["pub"], msg)) for i in W}

    def lists_fit(s, k, x, W, cms, draws, total):
        must(len(cms) == len(draws) == len(W) and all(len(e) == x["K"] and all(1 <= v <= 1024 for v in e) for e in draws) and total.shape == (x["K"], k["ring"].cells))
        s.need(own_cm=cms[W.index(s.i)] == x["cm"], own_numbers=draws[W.index(s.i)] == x["e"])

    def senders(s, k, S, W, O): return s.members(k, O, k["row"]["TO"]) and set(W) <= set(O) and (k["row"]["universe"] == "all" or set(O) <= set(S))
    def ssid(s, k, mu, S, W, O, cms, draws, digest, file):
        return H("session", k["gid"], mu, S if s.uses("ssid names S") else 0, W, O if s.uses("ssid names O") else 0, cms, draws if s.uses("ssid names the numbers") else 0, digest, file)

    @step("hd", "S", "W", "O", "cms", "draws", "total", "msg", "file", "digest?")
    def reveal(s, hd, S, W, O, cms, draws, total, msg, file, digest=None):
        x = s.state(hd, "reveal")
        k, r = s.key(x["gid"], (False, False))
        size, holds = s.signers(k, S, W)
        must(s.i in W and (r["base"] == "turns" or W == S) and (len(file) == 8 if r["file"] else file == b""))
        s.need(worker_set_at_Reveal=s.works(k, W), size_of_S=size, S_holds_W=holds, kept_S=x["S"] in (None, S), senders=s.senders(k, S, W, O))
        s.lists_fit(k, x, W, cms, draws, total)
        s.need(approval=s.i not in S or s.approved(k["gid"], S if r["base"] == "turns" else None, msg))      # the approval of a ramp names no set
        mu = k["ring"].mu(k["pub"], msg)
        ssid = s.ssid(k, mu, S, W, O, cms, draws, H(total) if s.keeps("digest of the sum") or not digest else digest, H(file) if s.uses("ssid names the file") else 0)
        s.states[hd, "sign"] = x | dict(mu=mu, msg=msg, S=S, W=W, O=O, cms=cms, draws=draws, total=total, ssid=ssid, file=file)
        aks = [s.ak(k, p, s.i, mu) for p in S if p not in W]
        return xor(s.sends(x), flow(48, "gate", ssid, s.i, S, aks)) if r["gates"] == "gates" and r["base"] == "turns" else s.sends(x)

    def opens(s, k, x, sds, rule):
        must(len(sds) == len(x["W"]))
        s.need(**{rule: all(H("commit", k["gid"], l, sd) == cm for l, sd, cm in zip(x["W"], sds, x["cms"]))})
        return x["total"] - sum(pad(k, l, sd, x["K"]) for l, sd in zip(x["W"], sds))

    @step("hd", "sds", "tags", "file?")
    def sign(s, hd, sds, tags, file=None):
        x = s.state(hd, "sign")
        k, r = s.key(x["gid"], (False, False))
        sums, ring = s.opens(k, x, sds, "openings"), k["ring"]
        s.need(tags_of_approvers=r["gates"] == "gates" or tags == {p: s.ak(k, p, s.i, x["mu"]) for p in x["S"] if p not in x["W"]})
        file = x["file"] if s.keeps("kept file") or file is None else file
        picks = [ring.pick(k["pub"], x["mu"], w, len(x["W"]), None, file) for w in sums]
        lb, share = H("challenges", x["ssid"], [p[0] if p else NONE for p in picks]), s.share(k, x["W"])
        flags = [s.test(k, x, j, share, p, lb, j) for j, p in enumerate(picks)]
        if r["rounds"] == 2:
            return dict(flags=flags, parts={j: s.response(k, x, j, (lb, j), picks[j], True, x["O"], msg=x["msg"], tilde=picks[j][0]) for j, b in enumerate(flags) if b})
        s.states[hd, "respond"] = x | dict(picks=picks, lb=lb, flags=flags)
        return dict(flags=flags, parts={})

    @step("hd", "want")
    def respond(s, hd, want):
        x = s.state(hd, "respond")
        k, r = s.key(x["gid"], (False, False))
        must(rising(want) and all(0 <= j < x["K"] and x["picks"][j] for j in want))
        s.need(four_at_most=len(want) <= (2 if r["base"] == "ramp" else 4), flag_is_set=all(x["flags"][j] for j in want))
        return {j: s.response(k, x, j, (x["lb"], j), x["picks"][j], x["flags"][j], x["O"], msg=x["msg"], tilde=x["picks"][j][0]) for j in want}

    def carrier(s, k, S, W, O):
        size, holds = s.signers(k, S, W)
        s.need(worker_set_at_Carry=s.works(k, W), no_worker_carries=s.i not in W,
               sets_at_a_carrier=size and holds and s.senders(k, S, W, O) and s.i in O)

    @step("gid", "mu", "S", "W", "O", "cms", "draws", "digest", "file", "tildes", "want", "ssid?", "lb?")
    def carry(s, gid, mu, S, W, O, cms, draws, digest, file, tildes, want, ssid=None, lb=None):
        k, r = s.key(gid, (False, False))
        s.carrier(k, S, W, O)
        must(len(cms) == len(draws) == len(W) and len(tildes) <= r["K"] and all(len(e) == len(tildes) for e in draws) and rising(want) and all(0 <= j < len(tildes) for j in want))
        s.need(wanted_has_a_pick=all(tildes[j] != NONE for j in want))
        ssid = s.ssid(k, mu, S, W, O, cms, draws, digest, file if s.uses("ssid names the file") else 0) if s.keeps("carrier forms ssid") or not ssid else ssid
        lb = H("challenges", ssid, tildes) if s.keeps("carrier forms lb") or not lb else lb
        return {j: s.locked(k, s.point(k, S, W, cms, j, [e[j] for e in draws], k["ring"].challenge(tildes[j]), s.named(k, S)), W, (lb, j)) for j in want}

    # Table C
    @step("hd", "cms", "draws", "total", "file")
    def bind(s, hd, cms, draws, total, file):
        x = s.state(hd, "reveal")
        k, r = s.key(x["gid"], (True, False))
        must(x["W"] and (len(file) == 8 if r["file"] else file == b""))
        s.lists_fit(k, x, x["W"], cms, draws, total)
        sk = stock_name(k["gid"], x["S"], x["W"], cms, draws, H(total), H(file))
        s.stocks[sk] = x | dict(cms=cms, draws=draws, total=total, file=file, sums=None, mark=["free"] * x["K"], count=[0] * x["K"])
        return s.sends(x)

    def d1(s, k, S, W, V, mu, label, attempts): return H("list", k["gid"], S if s.uses("list names S") else 0, W if s.uses("list names W") else 0, V if s.uses("list names the approvers") else 0, mu if s.uses("list names mu") else 0, label, attempts)
    def own(s, k, S, d1): return sum(basis((0, *u), 0, s.i, P) * number(P, "coin", x, u, d1) for u, x in s.seeds(k, S).items()) % P

    def meets(s, k, S, d1, coin):
        s.need(count_of_coefficients=len(coin) == k["row"]["f"] + 1, one_encoding=all(0 <= a < P for a in coin))
        return sum(a * s.i**e for e, a in enumerate(coin)) % P == s.own(k, S, d1)

    def idle(s, k, S, W):
        size, holds = s.signers(k, S, W)
        s.need(sets_at_an_idle_signer=size and set(W) <= set(S) and s.works(k, W) and s.i in S, no_worker_is_idle=s.i not in W)

    @step("gid", "msg", "label", "attempts", "V", "sds", "S", "W", "idle?", "d1?")
    def list(s, gid, msg, label, attempts, V, sds, S, W, idle=False, d1=None):
        k, r = s.key(gid, (True, False))
        must(1 <= len(attempts) <= 64)
        works = s.i in W and not (idle and not s.keeps("no worker is idle"))
        if works:
            must(all(sk in s.stocks and s.stocks[sk]["gid"] == gid and 0 <= j < s.stocks[sk]["K"] for sk, j in attempts))
            xs = [s.stocks[sk] for sk, _ in attempts]
            s.need(sets_from_the_stocks=all((x["S"], x["W"]) == (S, W) for x in xs), attempts_differ=len(set(attempts)) == len(attempts))
            for sk in {sk for sk, _ in attempts if s.stocks[sk]["sums"] is None}:
                x = s.stocks.pop(sk)
                s.stocks[sk] = x | dict(sums=s.opens(k, x, sds.get(sk, ()), "openings_at_List"))
            s.need(attempt_is_free=all(s.stocks[sk]["mark"][j] == "free" for sk, j in attempts), count_under_J=all(s.stocks[sk]["count"][j] < r["J"] for sk, j in attempts))
        else:
            s.idle(k, S, W)
        s.need(size_of_V=s.members(k, V, r["T0"]), V_inside_S=set(V) <= set(S), approval=s.i not in V or s.approved(gid, S, msg))
        mu = k["ring"].mu(k["pub"], msg)
        d1 = s.d1(k, S, W, V, mu, label, attempts) if s.keeps("signer forms d1") or not d1 else d1
        if works:
            for sk, j in attempts:
                s.stocks[sk]["mark"][j], s.stocks[sk]["count"][j] = "listed", s.stocks[sk]["count"][j] + 1
            s.lists[d1] = dict(gid=gid, S=S, W=W, mu=mu, msg=msg, attempts=attempts, coin=None, kept={}, sent=set())
        own, pads = s.own(k, S, d1), lambda e: sum((1 if l > s.i else -1) * number(P, "pad", k["pair"][l], d1, e if s.uses("pads name the coefficient") else 0) for l in S if l != s.i)
        return [(a * own + (pads(e) if s.uses("pads on terms") else 0)) % P for e, a in enumerate(terms(S, S.index(s.i), r["f"] + 1))] if s.i in S else []

    def held(s, gid, d1):
        k, r = s.key(gid, (True, False))
        must(d1 in s.lists and s.lists[d1]["gid"] == gid)
        return k, r, s.lists.pop(d1)      # a refusal closes the list

    def shut(s, y):
        for a, (sk, j) in enumerate(y["attempts"]):
            x = s.stocks[sk]
            x["mark"][j] = "free" if x["mark"][j] == "listed" or not s.keeps("Close frees no spent attempt") else x["mark"][j]

    def stage_label(s, d1, coin, O, places, tildes): return H("stage", d1, coin, O, places, tildes)
    def call(s, lb, a, j): return lb, a if s.uses("labels name the position") else j

    @step("gid", "d1", "O", "places", "coin?")
    def stage(s, gid, d1, O, places, coin=None):
        k, r, y = s.held(gid, d1)
        try:
            if y["coin"] is None or coin and not s.keeps("kept coin"):
                must(coin)
                s.need(own_point=s.meets(k, y["S"], d1, coin))
                y["first"], y["coin"] = y.get("first", coin), coin
            must(rising(places) and places and all(0 <= a < len(y["attempts"]) for a in places))
            xs = [(a, s.stocks[y["attempts"][a][0]], y["attempts"][a][1]) for a in places]
            s.need(senders=s.senders(k, y["S"], y["W"], O), still_listed=all(x["mark"][j] == "listed" for _, x, j in xs))
        except Refused:
            s.shut(y)
            raise
        ring, picks = k["ring"], []
        for a, x, j in xs:
            x["mark"][j] = "spent"
            picks.append(ring.pick(k["pub"], y["mu"], x["sums"][j], len(y["W"]), (d1, y["coin"] if s.uses("shift reads the coin") else 0, a), x["file"]))
        lb = s.stage_label(d1, y["coin"], O, places, [p[0] if p else NONE for p in picks])
        for (a, x, j), p in zip(xs, picks):
            y["kept"][a] = lb, p, s.test(k, x, j, s.share(k, y["W"]), p, lb, a), O, y["coin"]
        s.lists[d1] = y
        return [y["kept"][a][2] for a in places]

    def tag(s, k, p, i, d1, coin): return s.net.F(k["pair"][p if i == s.i else i], "tag", d1, coin, (p, i) if s.uses("tag names its ends in order") else sorted((p, i)))

    @step("gid", "coin", "mu", "label", "attempts", "V", "S", "W", "d1?")
    def vouch(s, gid, coin, mu, label, attempts, V, S, W, d1=None):
        k, r = s.key(gid, (True, False))
        s.idle(k, S, W)
        d1 = s.d1(k, S, W, V, mu, label, attempts) if s.keeps("idle signer forms d1 for its tags") or not d1 else d1
        s.need(own_point_at_an_idle_signer=s.meets(k, S, d1, coin))
        return {i: s.tag(k, s.i, i, d1, coin) for i in W if i != s.i}

    @step("gid", "d1", "want", "tags")
    def answer(s, gid, d1, want, tags):
        k, r, y = s.held(gid, d1)
        try:
            must(want and rising(want) and all(a in y["kept"] and y["kept"][a][1] for a in want))
            s.need(flag_is_set=all(y["kept"][a][2] for a in want), one_response=not y["sent"] & set(want), four_at_most=len(y["sent"] | set(want)) <= 4,
                   tags_of_idle_signers=r["n"] > 2 * r["f"] or tags == {p: s.tag(k, p, s.i, d1, y["first"]) for p in y["S"] if p not in y["W"]})
        except Refused:
            s.shut(y)
            raise
        y["sent"] |= set(want)
        s.lists[d1] = y
        out = {}
        for a in want:
            (lb, p, flag, O, coin), (sk, j) = y["kept"][a], y["attempts"][a]
            out[a] = s.response(k, s.stocks[sk], j, s.call(lb, a, j), p, flag, O, msg=y["msg"], tilde=p[0], coin=coin, d1=d1)
        return out

    @step("gid", "d1")
    def close(s, gid, d1):
        s.shut(s.held(gid, d1)[2])
        return True

    @step("gid", "coin", "mu", "label", "V", "S", "W", "O", "stocks", "attempts", "places", "tildes", "want", "names?", "lb?")
    def carry_list(s, gid, coin, mu, label, V, S, W, O, stocks, attempts, places, tildes, want, names=None, lb=None):
        """stocks holds the inputs of each sk, and attempts holds pairs of a number in stocks and an index."""
        k, r = s.key(gid, (True, False))
        s.carrier(k, S, W, O)
        must(len(attempts) <= 64 and rising(places) and len(places) == len(tildes) and rising(want) and set(want) <= set(places) <= set(range(len(attempts))))
        where = [W if s.keeps("one worker set for all stocks") else x.get("W", W) for x in stocks]
        [s.carrier(k, S, w, O) for w in where if w != W]      # without this rule a stock brings its own W, under the same tests
        must(all(len(x["cms"]) == len(x["draws"]) == len(w) for x, w in zip(stocks, where)) and all(t < len(stocks) and j < r["K"] and all(j < len(e) for e in stocks[t]["draws"]) for t, j in attempts))
        s.need(wanted_has_a_pick=all(tildes[places.index(a)] != NONE for a in want))
        names = [stock_name(gid, S, w, x["cms"], x["draws"], x["digest"], x["file"]) for x, w in zip(stocks, where)] if s.keeps("carrier forms sk") or not names else names
        d1 = s.d1(k, S, W, V, mu, label, tuple((names[t], j) for t, j in attempts))
        lb = s.stage_label(d1, coin, O, places, tildes) if s.keeps("carrier forms lb") or not lb else lb
        at = lambda a, t, j: s.point(k, S, where[t], stocks[t]["cms"], j, [e[j] for e in stocks[t]["draws"]], k["ring"].challenge(tildes[places.index(a)]), s.named(k, S))
        return {a: s.locked(k, at(a, t, j), where[t], s.call(lb, a, j)) for a in want for t, j in [attempts[a]]}


def stock_name(*inputs): return H("stock", *inputs)
def pad(k, i, sd, K): return ints(K * k["ring"].cells, k["ring"].mod, "pad", k["gid"], i, sd).reshape(K, -1)
