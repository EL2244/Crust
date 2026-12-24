"""The signing steps for enrol_signers_inputs.py: greetings, seed sessions, batches and requests."""
from _enrol_signers_move import *


def total(pieces): return (sum(int.from_bytes(x, "little") for x in pieces) % 2 ** 512).to_bytes(64, "little")


class Place(Mover):
    def coins(s, h, j): return s.net.F(s.seed, "greet-coins", s.ek, h["c"]["hash"], j)

    @step("name", "keys?")
    def greet(s, name, keys=None):
        h, n = s.held.get(name), s.net
        s.holds(h and "desc" in h["c"])
        h["to"] = {j: k and k[0] for j, k in h["c"]["keys"].items()} | ({} if s.keeps("keys of peers stored") or not keys else keys)
        s.save()
        bad = [j for j, k in h["to"].items() if not good(n, k)]
        if bad and not s.keeps("empty entries") and not s.corrupt:
            raise Refused("C8")
        cts = [(j, n.encaps(k, s.coins(h, j))[0]) for j, k in h["to"].items() if j != h["i"] and j not in bad]
        return dict(kind="greet", j=h["i"], desc=h["c"]["hash"], name=name, cts=dict(cts), sig=s.sign("greet", h["c"]["hash"], name, *cts))

    @step("name", "post", "later?")
    def take_greeting(s, name, post, later=False):
        h, n, j = s.held.get(name), s.net, post["j"]
        s.holds(h and "to" in h and j != h["i"] and h["c"]["keys"].get(j))
        i, c = h["i"], h["c"]
        s.need(greeting_signed=n.valid(c["keys"][j][1], post["sig"], *signed(n, "greet", post["desc"], post["name"], *post["cts"].items())), greeting_names=(post["desc"], post["name"]) == (c["hash"], name),
               no_second_key=j % (CAP + 1) not in h["stored"], own_entry=good(n, h["to"][j]))
        s.holds(i in post["cts"])
        ct, ss = n.encaps(h["to"][j], s.coins(h, j)) if good(n, h["to"][j]) else (ZERO, ZERO)
        ctx = (c["hash"],) + ((ct, post["cts"][i]) if i < j else (post["cts"][i], ct))
        a, b = n.F(ss, "pair", i, j, ctx), n.F(n.decaps(s.dk, post["cts"][i]), "pair", j, i, ctx)
        n.rule((a, b), k := xor(a, b))
        if later and not s.keeps("one write"):
            s.stash = (name, h["note"])
        h["k"][j % (CAP + 1)], h["stored"][j % (CAP + 1)] = k, n.F(k, "stored", min(i, j), max(i, j), name)
        s.save()
        return True

    @step()
    def write_late(s):
        if s.stash:
            s.held[s.stash[0]]["note"], s.stash = s.stash[1], None
            s.save()

    def members(s, h, S, keys, test):
        me = h["num"]
        s.need(**{test: all(j in keys for j in S if j != me)})
        return {j: keys.get(j, ZERO) for j in S if j != me}

    @step("run", "name", "desc", "S")
    def seed_start(s, run, name, desc, S):
        h = s.held.get(name)
        s.holds(h and "desc" in h["c"])
        s.need(own_description=desc == h["c"]["hash"], S_rises=rising(S), S_in_range=all(j in h["c"]["keys"] for j in S), S_holds_the_party=h["i"] in S)
        keys = s.members(h, S, h["k"], "keys in a seed session")
        s.spend("consent_to_seed", ("seed", desc))
        st = s.string()
        s.runs[run] = dict(h=name, i=h["i"], task=("seed", desc, S), keys=keys, st=st, nonce=s.net.F(s.hk, "nonce", st, desc, S, size=64), step=10)
        return s.runs[run]["nonce"]

    def own(s, r, xs, mine): return len(xs) == len(r["task"][2]) and all(x == mine for j, x in zip(r["task"][2], xs) if j == r["i"])

    @step("run", "nonces")
    def seed_nonces(s, run, nonces):
        r = s.turn(run, 10)
        s.base(s.own(r, nonces, r["nonce"]))
        r.update(sid=H64("sid", r["task"], nonces), step=11)
        r["piece"] = s.lie.get("piece") or s.net.F(s.hk, "piece", r["st"], r["sid"], size=64)
        r["commit"] = H("commit", r["sid"], r["i"], r["piece"])
        s.net.cache[r["commit"]] = r["piece"]
        return r["commit"]

    @step("run", "commits")
    def seed_commits(s, run, commits):
        r, n = s.turn(run, 11), s.net
        s.base(len(commits) == len(r["task"][2]))
        s.need(own_commitment=s.own(r, commits, r["commit"]))
        r.update(commits=commits, dg=H64("view", r["sid"], commits), step=12)
        keys = s.held[r["h"]]["c"]["keys"]
        honest = [j for j in r["task"][2] if keys.get(j) and (x := n.places.get(keys[j][0])) and x.vk == keys[j][1] and not x.corrupt]
        if honest[:1] == [r["i"]] and s.own(r, commits, r["commit"]) and all(x in n.cache for x in commits):
            n.tossed.add((r["task"][1], total(n.cache[x] for x in commits)))      # a seed opening
        return dict(piece=r["piece"], tags=s.tags(r["keys"], "seed", r["i"], r["dg"], r["piece"]))

    @step("run", "pieces", "tags")
    def seed_pieces(s, run, pieces, tags):
        r = s.turn(run, 12)
        S = r["task"][2]
        s.base(len(pieces) == len(S), all(len(x) == 64 for x in pieces))
        s.need(seed_tags=all(tags.get(j) == s.net.F(r["keys"][j], "echo", "seed", j, r["i"], r["dg"], x) for j, x in zip(S, pieces) if j in r["keys"]),
               seed_openings=[H("commit", r["sid"], j, x) for j, x in zip(S, pieces)] == r["commits"])
        seed = total(pieces)
        s.net.signed.append((s.name, r["task"][1], seed))
        return dict(kind="seed", j=r["i"], desc=r["task"][1], seed=seed, sig=s.sign("seed", r["task"][1], seed))

    def seeded(s, h, stmt, K):
        """The seed of a batch of unaided Moulin."""
        n, c = s.net, h["c"]
        if "desc" not in c:
            s.need(none_at_first=stmt is None)
            if stmt is None:
                return h["crs"]
        s.need(a_seed_after_a_move=stmt is not None)
        if stmt is None:
            return b""
        s.need(statement_names=stmt["desc"] == c["hash"])
        keys = c["keys"] if s.keeps("signers stored") or not K else seen(n, K)["keys"]
        ok = [j for j, sig in stmt["sigs"] if keys.get(j) and n.valid(keys[j][1], sig, *signed(n, "seed", stmt["desc"], stmt["seed"]))]
        s.need(T_signatures=len(set(ok) if s.keeps("distinct signers") else ok) >= c["T"])
        return stmt["seed"]

    @step("run", "name", "kid", "S", "stmt", "K?")
    def batch(s, run, name, kid, S, stmt, K=None):
        """C1 of a batch, or P1."""
        h = s.held.get(name)
        s.holds(h)
        moulin, (_, T, N, _) = h["c"]["signer"] == "moulin", h["group"]
        s.base(kid == H64("kid", h["group"]), rising(S), len(S) >= T, all(1 <= j <= N for j in S), h["num"] in S, len(S) <= h["c"]["kset"][1] if moulin else stmt is None)
        keys = s.members(h, S, h["stored"], "keys in a batch" if moulin else "keys in P1")
        seed = s.seeded(h, stmt, K) if moulin else None
        st = s.string()
        s.runs[run] = dict(h=name, i=h["num"], task=("batch", (kid, seed if rule(s.net, "seed in the task") else None), S), keys=keys, seed=seed, nonce=s.net.F(s.hk, "nonce", st, size=64), share=h["share"],
                           public=(h["public"], h["c"]["kset"]) if moulin else (h["public"][0], h["table"]), signer=h["c"]["signer"], step=20)
        return s.runs[run]["nonce"]

    @step("run", "nonces")
    def batch_nonces(s, run, nonces):
        r = s.turn(run, 20)
        s.base(s.own(r, nonces, r["nonce"]))
        r.update(sid=H64("sid", r["task"], nonces), step=21)
        return s.tags(r["keys"], "final", r["i"], r["sid"], b"")

    def pad(s, r, count, *label): return sum((s.net.stream(k, count, label, r["sid"]) * (1 if r["i"] < j else -1) for j, k in r["keys"].items()), vec([Lin()] * count))

    @step("run", "tags")
    def batch_ready(s, run, tags):
        r, n = s.turn(run, 21), s.net
        S = r["task"][2]
        w = lag(tuple(S), 0)[S.index(r["i"])]
        r.update(s1=r["share"] * w + s.pad(r, ELL, "share"), w=w, spent=set(), step=22)
        if r["signer"] == "graupel":
            return True
        r["step"] = -1
        s.base(all(tags.get(j) == n.F(k, "echo", "final", j, r["i"], r["sid"], b"") for j, k in r["keys"].items()))
        r["step"], h = 22, s.held[r["h"]]
        n.ready.append(dict(place=s.name, sid=r["sid"], seed=r["seed"], ok=r["seed"] == h.get("crs", 0) or (h["c"]["hash"], r["seed"]) in n.tossed))
        return r["share"] * w - n.stream(n.engine, ELL, "masks", r["sid"], r["i"]) + s.pad(r, ELL, "load")

    @step("run", "attempt", "m")
    def request(s, run, attempt, m):
        r, n = s.runs.get(run), s.net
        s.holds(r and r["step"] == 22)
        s.base(attempt not in r["spent"])
        s.need(no_key_file=m is not None)
        if m is None:
            h = s.held[r["h"]]
            m = b"\xff" + H64("report", h["group"])
            s.base("blinds" in h, r["signer"] == "graupel" or ("sign", r["h"], m) in s.consents)      # the mark, which only a generated share has here, and the consent of C12
        else:
            s.base(m[0] in (0, 1))
            mine = [x for x in s.consents if x[0] == "sign" and x[2] == m and (x[1] == r["h"] or not s.keeps("consent names the share"))]
            s.base(mine)
            mine and s.consents.remove(mine[0])
        r["spent"].add(attempt)
        a = numbers(ELL, "challenge", r["sid"], attempt, m)
        v = dot(a, r["share"]) * r["w"]
        n.sent.append(dict(attempt=(r["sid"], attempt, m), i=r["i"], keys=r["keys"], value=v, a=a, public=r["public"], signer=r["signer"]))
        n.released.add((s.name, r["h"], m))
        return v + n.stream(s.hk or r["sid"], 1, "cover", r["nonce"], attempt)[0] + s.pad(r, 1, "online", attempt, m)[0]
