"""Parties of moraine_quorum_inputs.py: voters, an intake, a source, an aggregator and verifiers that read an aggregate as a threshold signature, the check of the half-aggregate at full size, and the judge.

A test or a way to form a value that a play drops has its name in Here.open of that script. All other tests are firm.
"""
import importlib
import os
import sys

from _moraine_parts import *

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "security"))
ml = importlib.import_module("_mldsa65")

CTX = (b"\x06quorum", b"\x06second")      # the constants of two applications


def list_hash(who, d):
    """The hash lh. A list at level 1 has no code of sets. Where the code is not one-to-one, the weights stand in decimal digits with nothing between them."""
    level, sets, T, keys, ws = (d[f] if who.keeps("hash " + f) else none for f, none in (("level", None), ("sets", None), ("threshold", 0), ("keys", ()), ("weights", ())))
    if keys and ws and not who.keeps("hash order"):
        keys, ws = zip(*sorted(zip(keys, ws)))
    code = repr((T, keys, ws)).encode() if who.keeps("code") else b"".join(keys) + ("%d|" % T + "".join(map(str, ws))).encode()
    return flow(64 if who.keeps("hash length") else 2, "list", level, sets, code)


def text(who, r, m, S=(), h=None):
    """The string M'. r holds hash, level, size, the code of sets and the form of messages. Where the code of a set has no fixed length, each index takes one byte."""
    code = b""
    if r["level"] == 4 and who.keeps("signs set"):
        code = sum(1 << j for j in S).to_bytes((r["size"] + 7) // 8, "little") if who.keeps("set code") else bytes(S)
        code = flow(64, "set", code) if r["sets"] == "hash" else code
    body = (h or r["hash"]) + code + m
    return b"\1" + CTX[r["app"]] + flow(64, "body", body) if r["pre"] else b"\0" + CTX[r["app"]] + body


def record(who, d): return dict(hash=list_hash(who, d), size=len(d["keys"]), **{f: d[f] for f in ("threshold", "level", "sets", "pre", "form", "app")})
def committee(d): return d["threshold"], tuple(sorted(zip(d["keys"], d["weights"])))
def apart(keys): return len({address(k) for k in keys}) == len(keys)
def inside(S, size): return bool(S) and rising(S) and 0 <= S[0] and S[-1] < size


def parts(n, d, votes):
    """Votes that begin with their index, in order. Two layers take one inner proof for each run of at most cap votes in one block."""
    if d["form"] != "two":
        return [sorted(votes)]
    blocks = [[v for v in sorted(votes) if v[0] // n.block == b] for b in range(n.blocks)]
    return [g[i:i + n.cap] for g in blocks for i in range(0, len(g), n.cap)]


def fits(n, d, votes): return len(parts(n, d, votes)) <= 4 if d["form"] == "two" else len(votes) <= n.cap


def heaviest(n, d, votes):
    """The votes of most weight among those that fit. Two layers try each split of the four inner proofs over the two blocks."""
    votes = sorted(votes, key=lambda v: -d["weights"][v[0]])
    if d["form"] != "two":
        return votes[:n.cap]
    low, high = ([v for v in votes if v[0] // n.block == b] for b in (0, 1))
    return max((low[:a * n.cap] + high[:(4 - a) * n.cap] for a in range(5)), key=lambda vs: sum(d["weights"][v[0]] for v in vs))


class Voter(Signer):
    """It holds the descriptions of its lists. The game logs each approval, with the signer set as a set of keys."""
    def __init__(s, net, name):
        super().__init__(net, name)
        s.lists = {}

    @step("list", "m", "set?", "hash?")
    def approve(s, list, m, set=(), hash=None):
        s.need(held=list in s.lists)
        d = s.lists[list]
        s.need(line=s.pk in d["keys"])
        if d["level"] == 4:
            s.need(set_inside=inside(set, len(d["keys"])) and fits(s.net, d, [(j,) for j in set]), names_it=lambda: s.pk in [d["keys"][j] for j in set])
        s.net.approved.add((committee(d), m, frozenset(d["keys"][j] for j in set) if d["level"] == 4 else None, s.pk))
        return s.put(text(s, record(s, d), m, set, None if s.keeps("forms hash") else hash))

    @step("m")
    def sign(s, m):
        """Signing for another use."""
        under = m[1:].startswith(CTX if s.keeps("each application") else CTX[0]) and (m[0] == 0 or s.keeps("either form"))
        s.need(other_strings=not (under and (s.lists or s.keeps("from birth"))))
        return s.put(m)


class Intake(Role):
    """The test on keys in Table 4 of proofs/aggregate.md: one line for each name, and no second key at an address."""
    def __init__(s, net, name):
        super().__init__(net, name)
        s.lines = {}

    @step("name", "key")
    def enter(s, name, key):
        s.need(new_name=name not in s.lines, free_address=address(key) not in map(address, s.lines.values()))
        s.lines[name] = key
        return True


class Plain(Circuit):
    @step("pairs", "X")
    def flat(s, pairs, X):
        s.need(valid=len(X) == len(pairs) and all(s.net.good(k, m, x) for (k, m), x in zip(pairs, X)))
        return s.net.proof("flat", pairs, X)

    @step("rows", "z")
    def half(s, rows, z):
        """rows holds (pk, c, w1) for each signer."""
        def meets(pk, c, w1, z):
            u = ml.apply(ml.expand_a(pk[:32]), z) - ml.mul(c, ml.unpack(pk[32:], 10).reshape(ml.K, ml.N) << ml.D) - 2 * ml.GAMMA2 * w1
            return np.abs(z).max() < ml.GAMMA1 - ml.BETA and np.abs(ml.centre(u)).max() <= 2 * ml.GAMMA2 + 1
        s.need(bounds=len(rows) == len(z) and all(meets(*r, x) for r, x in zip(rows, z)))
        return s.net.proof("half", rows, z)


def certify(n, d, groups):
    """A prover for the form of d. groups holds lists of (index, string, signature); for unregistered keys a key stands for the index."""
    groups = [[(j, m, x or (0,) * NDIG) for j, m, x in g] for g in groups]      # a refused request leaves no signature
    if d["form"] == "two":
        sub = prove(n, d["reg"], groups)
        return dict(cm=d["reg"]["cm"], sets=sub["sets"], pi=sub["pi"])
    es = [e for g in groups for e in g]
    pi = Plain(n, "circuit").flat(pairs=tuple((j if d["form"] == "any" else d["keys"][j], m) for j, m, _ in es), X=tuple(x for _, _, x in es))
    return dict(sets=tuple(j for j, _, _ in es), pi=pi)


class Aggregator(Role):
    """With lenient set, a vote at an index with no key counts as a vote that fails."""
    lenient = False

    @step("m", "votes", "set?", "cm?")
    def collect(s, m, votes, set=(), cm=None):
        d, n = dict(s.d), s.net
        if d["form"] == "two":
            s.need(own_header=ident(cm) == d["id"])
            again, rows = build(n, dict(enumerate(d["keys"])), cm["salt"], d["weights"], by_address)
            s.need(rebuild=again == cm)
            d["reg"] = dict(cm=cm, rows=rows)
        M, kept = text(s, record(s, d), m, set), []
        for j, x in votes:
            if not 0 <= j < len(d["keys"]):
                if s.keeps("index") or s.lenient and s.keeps("drops"):
                    continue
                raise Refused("no key at this index")      # a step that reads a value which the party does not hold is refused
            if d["level"] == 4 and j not in set and s.keeps("in set"):
                continue
            if not n.good(d["keys"][j], M, x) and s.keeps("votes"):
                if s.keeps("drops"):
                    continue
                raise Refused("a vote failed")
            if j not in [i for i, _ in kept] or not s.keeps("once"):
                kept.append((j, x))
        if not s.keeps("room"):
            used = kept
        elif s.keeps("most weight"):
            used = heaviest(n, d, kept)
        else:      # in the order of arrival
            used = functools.reduce(lambda got, v: got + [v] * fits(n, d, got + [v]), kept, [])
        return certify(n, d, [[(d["keys"][j] if d["form"] == "any" else j, M, x) for j, x in g] for g in parts(n, d, used)])


class Source(Registrar):
    """It makes the record for verifiers that hold no key. Salts are drawn."""
    def __init__(s, net):
        super().__init__(net, "source")
        s.made = {}

    @step("d", "id?")
    def make(s, d, id=None):
        at = d["keys"], d["weights"]
        if at not in s.made or not s.keeps("registers once"):
            s.made[at] = s.register(keys=list(d["keys"]), weights=list(d["weights"]))
        r = record(s, d)
        del r["size"]
        return dict(reg=s.made[at], record=r | dict(id=s.made[at]["id"] if id is None or s.keeps("registers itself") else id))


class Counter(Role):
    """A verifier. For two layers it holds records from the source of the identifier and no key. The form dig is the flat form with the tests on addresses of a form with a digest."""
    def __init__(s, net):
        super().__init__(net, "verifier")
        s.lists = {}

    @step("name", "d")
    def hold(s, name, d):
        s.need(distinct_keys=len(set(d["keys"])) == len(d["keys"]), distinct_addresses=d["form"] != "dig" or apart(d["keys"]),
               positive=min(*d["weights"], d["threshold"]) > 0, total=sum(d["weights"]) < 2 ** 64)
        s.lists[name] = record(s, d) | dict(keys=d["keys"], weights=d["weights"])
        return True

    @step("name", "d", "told")
    def join(s, name, d, told):
        """A verifier with the keys takes the identifier from a record of the source."""
        s.need(record_fits=told["hash"] == list_hash(s, d))
        s.lists[name] = record(s, d) | dict(id=told["id"])
        return True

    @step("name", "record")
    def take(s, name, record):
        s.lists[name] = record
        return True

    @step("list", "m", "sets", "pi", "cm?", "set?", "hash?", "digest?", "msgs?", "id?", "threshold?", "weights?", "size?")
    def verify(s, list, m, sets, pi, cm=None, set=(), hash=None, digest=None, msgs=None, id=None, threshold=None, weights=None, size=None):
        """The fields from hash on are copies, which count only where a rule is dropped. With unit weights it counts indices, so an index beyond the list has weight 1."""
        n = s.net
        s.need(held=list in s.lists)
        r = dict(s.lists[list])
        if threshold is not None and not s.keeps("threshold"):
            r["threshold"] = threshold
        if r["form"] == "two":
            if id in [x.get("id") for x in s.lists.values()] and not s.keeps("one record"):
                r["id"] = id
            s.need(header=ident(cm) == r["id"])
            r["size"] = cm["size"] if size is None or s.keeps("size from header") else size
        s.need(set_inside=r["level"] < 4 or inside(set, r["size"]))
        M = text(s, r, m, set, None if s.keeps("writes hash") else hash)
        if r["pre"] and digest and not s.keeps("hashes body"):
            M = b"\1" + CTX[r["app"]] + digest
        at = lambda j: text(s, r, msgs[j], set) if msgs and j in msgs and not s.keeps("one message") else M
        if r["form"] == "two":
            lists = [{j: at(j) for b, offs, pl in sets if pl == i for j in (n.block * b + o for o in offs)} for i in range(1 + max(pl for _, _, pl in sets))]
            out = Verifier(n, r["id"]).check(cm=cm, lists=lists, sets=sets, pi=pi)
            s.need(check=out, on_m=lambda: M in [t for _, _, t in out])
            got, ws = [j for _, j, _ in out], cm["weights"]
            got = sorted({*got}) if s.keeps("union") else got
        else:
            if r["form"] == "any":
                s.need(entries=0 < len(sets) <= n.cap, members=all(k in r["keys"] for k in sets))
                keys = sets
                got = [r["keys"].index(k) if k in r["keys"] else len(r["keys"]) + i for i, k in enumerate(sets)]
                got = sorted({*got}) if s.keeps("keys once") else got
            else:
                s.need(bitmap=inside(sets, r["size"]) and len(sets) <= n.cap)
                keys, got = [r["keys"][j] for j in sets], sets
                s.need(address=r["form"] != "dig" or apart(keys))
            s.need(check=n.holds("flat", tuple((k, at(j)) for k, j in zip(keys, sets)), pi), on_m=M in map(at, sets))
            ws = r["weights"]
        ws = ws if weights is None or s.keeps("weights from record") else weights
        s.need(set_equal=r["level"] < 4 or tuple(got) == tuple(set), weighed={*ws} == {1} or all(j < len(ws) for j in got), reached=sum(ws[j] if j < len(ws) else 1 for j in got) >= r["threshold"])
        return list, m

    @step("keys", "msgs", "w1", "pi", "c?")
    def half(s, keys, msgs, w1, pi, c=None):
        """Table A. Values of w1 that do not come as bytes are hashed whole, or as four bits each where hash and relation need not read the same."""
        s.need(count=len(keys) == len(msgs) == len(w1), w1_bytes=all(isinstance(w, bytes) and len(w) == 768 for w in w1))
        hashed = [w if isinstance(w, bytes) else ml.pack(w, 64 if s.keeps("same values") else 4) for w in w1]
        w1 = [ml.unpack(w, 4).reshape(ml.K, ml.N) if isinstance(w, bytes) else w for w in w1]
        if c is None or s.keeps("challenge"):
            c = [ml.sample_in_ball(ml.shake256(ml.message_hash(k, m) + w, 48)) for k, m, w in zip(keys, msgs, hashed)]
        s.need(proof=s.net.holds("half", tuple(zip(keys, c, w1)), pi))
        return list(zip(keys, msgs))


def forged(n, d, m):
    """The judge: no request excuses a certificate on m. A party is a key, with the weight of its first line, and cheaters who weigh T win nothing. Level 4 is read at release.
    Approvals count for each list with the same keys, weights and threshold, in any order, level or code, so a win here is also one where such lists count apart."""
    w, name = {k: d["weights"][d["keys"].index(k)] for k in d["keys"]}, committee(d)
    asked = [(S, k) for l, mm, S, k in n.approved if (l, mm) == (name, m)]
    reach = lambda ks: sum(x for k, x in w.items() if k in ks or k not in n.honest) >= d["threshold"]
    if d["level"] < 4:
        return not reach({k for _, k in asked})
    took = lambda S: {k for SS, k in asked if SS == S}
    return not reach(()) and not any(S is not None and reach(took(S)) and S & n.honest == took(S) for S, _ in asked)
