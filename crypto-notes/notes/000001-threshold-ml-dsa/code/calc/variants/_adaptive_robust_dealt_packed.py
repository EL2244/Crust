"""Numbered messages and a small batch of robust packed signing (one slot; fresh encapsulations, or links with objections, where the lasting key stands for the spare key), with its coordinator and the replay of its batches, for adaptive_robust_inputs.py.
A batch deals x, y, a mask l, a pair (a, b) and masks m1, m2. Level 1 opens xy - l, level 2 folds the claim with the pair, and three signed ends test it.
Tests of the base at a member are forms, which no play drops. Those of the coordinator on refusals, pace, hellos, headers, ends, votes and disclosures have names."""
from itertools import combinations

from _adaptive_robust_signed import *
from _no_clock_base import P, at, dot, fits, inv, lag, vals, vec

ROW = ("x", "y", "l", "a", "b", "m1", "m2")


def coin(*a): return vals(b"", 1, *a)[0]
def weigh(g, pts, m=P): return (pts[-1] + sum(pow(g, t + 1, m) * x for t, x in enumerate(pts[:-1]))) % m      # the last value is the blind
def field(p, name, n, msg, run): return H(name if forms(p, "name in the request") else 0, n if forms(p, "number in the request") else 0, H(msg), run if forms(p, "running hash") else 0)
def hedged(p, *m): return (lambda c: [c, p.net.sign(p.sk, "base", c, *m)])(p.fresh())
def good(p, j, sig, *m): return j in p.rec["vk"] and isinstance(sig, list) and len(sig) == 2 and p.net.valid(p.rec["vk"][j], sig[1], "base", sig[0], *m)


def claims(X, level):
    h = lambda t: (X["x"] + t * (X["a"] - X["x"])) * (X["y"] + t * (X["b"] - X["y"]))
    return [(X["x"] * X["y"] - X["l"]) % P] if level == 1 else [(h(1) - X["m1"]) % P, (h(2) - X["m2"]) % P]


def ends(X, o, r):
    h = [o[1][0] + X["l"], o[2][0] + X["m1"], o[2][1] + X["m2"]]
    return [(X["x"] + r * (X["a"] - X["x"])) % P, (X["y"] + r * (X["b"] - X["y"])) % P, dot(lag((0, 1, 2), r), h)]


def padded(me, group, terms, pad):
    """The Lagrange term plus one pad for each other party of the group."""
    w = lag(tuple(group), 0)[group.index(me)]
    out = [w * x % P for x in terms]
    for l in set(group) - {me}:
        out = [(x + (y if me < l else -y)) % P for x, y in zip(out, pad(l, len(terms)))]
    return out


class Numbered(Signer, Reader):
    """The first rows of the judgement of an accused member. B holds name, n, run, sent and a core, whose answer gives kind, view and body or refuses with no change."""

    def take(s, B, number, msg):
        if number in B["sent"]:
            seen, out = B["sent"][number]
            s.form(seen == H(msg))
            if isinstance(out, list) or s.keeps("same bytes") or "sig" not in out["body"]:
                return out
            return s.seal(out["kind"], out["view"], out["request"], dict(out["body"], sig=hedged(s, *B["core"].text[number])))
        s.need(rising_numbers=number > B["n"])
        kind, view, body = B["core"].answer(msg, number)
        old, B["n"], B["run"] = B["run"], number, H(B["run"], number, msg)
        request = field(s, B["name"], number, msg, B["run"])
        out = s.seal(kind, view, request, body)
        if kind == "terms" and len(body["terms"]) > 1 and not forms(s, "one message for a view"):      # each value of a level stands for an attempt, and is signed by itself
            out = [s.seal(kind, view, request, dict(terms=[t])) for t in body["terms"]]
        if kind == "lack" and not s.keeps("an objection counts as taken") and not s.corrupt:
            B["run"] = old
        B["sent"][number] = H(msg), out
        return out


def history(p, name, taken, compared):
    """The row on the messages that the accused took."""
    run = name
    for n, m in taken:
        run = H(run, n, m)
    p.need(replay_request=compared["request"] == field(p, name, taken[-1][0], taken[-1][1], run))


def differs(p, compared, replay):
    """The row on the verdict. replay gives kind, view and body of the answer to the last message taken."""
    try:
        kind, view, out = replay()
    except Refused as e:
        if e.args[0] != "form" or p.keeps("no verdict from a refusing replay"):
            raise
        kind, view, out = "refusal", compared["view"], {}
    p.need(view_of_the_replay=view == compared["view"], the_message_differs=(kind, view, bare(out)) != (compared["kind"], compared["view"], bare(compared["body"])))


def objection(p, l, i): return "objection", p.rec["ek"][l], p.rec["vk"][i]
def mask(p, ss, ct, name, i, l): return p.net.F(ss, "mask", ct, name, i, l)
def named(task, hellos): return H("name", task, {j: h["nonce"] for j, h in hellos.items()})


class Core:
    """What a member computes. p signs and tests, me is the member, seed gives its draws, key(i, parcel) gives the batch key from i, and link(l, k) gives ciphertext and masked key on the link to l."""

    def __init__(c, p, me, seed, key, link, share=None, lie=None):
        c.p, c.me, c.seed, c.key, c.link, c.share, c.lie, c.f = p, me, seed, key, link, share, lie or {}, p.rec["f"]
        c.at, c.tags, c.o, c.text, c.dead, c.locked, c.waits = "list", set(), {}, {}, False, False, []      # a replay waits for the dealers in waits

    def sign(c, n, *m):
        c.text[n] = m
        return hedged(c.p, *m) if c.share is not None else 0

    def out(c, l): return c.p.net.F(c.seed, "batch key", c.name, c.me, l)
    def tag(c, i, l, k, *m): return H("tag", k, c.name, i, l, c.V, *m)
    def echo(c, *m): return "tags", c.V, dict(tags={l: c.tag(c.me, l, c.k[l], *m) for l in c.k})
    def count(c, tags, *m): return c.tags | {c.me} | {j for j, t in tags.items() if j in c.k and t == c.tag(j, c.me, c.out(j), *m)}

    def group(c, g): c.p.form(rising(g) and len(g) == 2 * c.f + 1 and set(g) <= set(c.M))

    def terms(c, level, group):
        c.group(group)
        if c.me not in group:
            return "empty", c.V, {}
        pad = lambda l, n: vals(xor(c.p.net.F(c.out(l), "pad"), c.p.net.F(c.k[l], "pad")), n, c.V, level, group)
        t = padded(c.me, group, claims(c.X, level), pad)
        return "terms", c.V, dict(terms=[(x + c.lie.get(level, 0)) % P for x in t])

    def answer(c, m, n):
        p, what, f = c.p, m["what"], c.f
        if what == "vote":
            p.form(c.at != "list" and not c.locked)
            c.dead = True
            return "vote", c.name, dict(sig=c.sign(n, "open", c.name))
        if what == "seeds":
            p.form(c.dead and len({j for j, x in m["votes"].items() if good(p, j, x, "open", c.name) and j in c.M}) > 2 * f)
            return "seed", c.name, dict(seed=c.seed)
        if c.dead:
            p.need(refuse_after_a_failure=False)
            return "empty", c.V, {}
        if what == "objected":
            p.form(p.rec["links"] or p.corrupt)      # under fresh encapsulations a hello holds no spare key
            p.form(c.at != "list" and all(l in c.M and p.net.valid(p.rec["vk"][l], x, *objection(p, l, c.me)) for l, x in m["objections"].items()))
            new = {l: p.net.encaps(p.rec["ek"][l], p.net.F(c.seed, "spare coins", c.name, l)) for l in m["objections"]}
            return "answers", c.name, dict(answers={l: dict(ct=ct, masked=xor(c.out(l), mask(p, ss, ct, c.name, c.me, l))) for l, (ct, ss) in new.items()})
        p.form(what == c.at or what == "again" and c.at in ("sums1", "sums2"))
        if what == "answered":
            p.form(set(m["answers"]) == set(c.waits))
            m, what, c.at = dict(c.held, answers=m["answers"]), "test", "test"
        if what == "list":
            c.M, c.name = sorted(m["hellos"]), named(m["task"], m["hellos"])
            poly = {x: vals(c.seed, len(ROW) + 1, "rows", c.name, x) for x in range(f + 1)}
            parcels = {}
            for l in set(c.M) - {c.me}:
                k = c.out(l)
                if p.rec["links"]:
                    ct, masked = c.link(l, k)
                else:
                    ct, ss = p.net.encaps(p.rec["ek"][l], p.net.F(c.seed, "coins", c.name, l))
                    masked = xor(k, mask(p, ss, ct, c.name, c.me, l))
                item = [(x - y) % P for x, y in zip(at(poly, l), vals(k, len(ROW) + 1, "points"))]
                parcels[l] = dict(ct=ct, masked=masked, hash=H("kappa", k, c.name, c.me, l), item=item)
            c.lie.get("parcels", lambda x: 0)(parcels)
            dig = {l: H(x) for l, x in parcels.items()}
            g = coin("gamma", c.name, c.me, dig)
            c.own, c.head, c.at, c.V = at(poly, c.me), dict(digests=dig, sums={x: weigh(g, v) for x, v in poly.items()}), "test", c.name
            return "deal", c.name, dict(head=c.head, parcels=parcels, sig=c.sign(n, "header", c.name, c.head))
        if what == "test":
            heads, par = m["heads"], m["parcels"]
            p.form(set(heads) == set(c.M) and set(par) == set(c.M) - {c.me} and heads[c.me]["head"] == c.head)
            p.form(all(good(p, i, h["sig"], "header", c.name, h["head"]) and len(h["head"]["sums"]) == f + 1 and (i == c.me or H(par[i]) == h["head"]["digests"][c.me]) for i, h in heads.items()))
            k = {i: c.key(i, dict(x, **m.get("answers", {}).get(i, {}))) for i, x in par.items()}
            c.V = H(c.name, {i: h["head"] for i, h in heads.items()})
            miss = [i for i in k if H("kappa", k[i], c.name, i, c.me) != par[i]["hash"]]
            false = c.lie.get("object")      # a cheater may object under either form, also to nobody
            if (p.rec["links"] or false is not None) and "answers" not in m:
                c.waits = sorted(set(miss) | set(false or ())) if c.share is not None else c.waits
                if c.waits or false is not None:
                    c.held, c.at = m, "answered"
                    return "lack", c.V, dict(objections={i: c.share is not None and p.net.sign(p.sk, *objection(p, c.me, i)) for i in c.waits})
            if miss and c.share is not None:
                c.dead = True
                return "complaint", c.V, dict(test="key", dealers=miss)
            pts = {i: [(x + y) % P for x, y in zip(par[i]["item"], vals(k[i], len(ROW) + 1, "points"), strict=True)] for i in k}
            miss = [i for i in k if at({x: [v] for x, v in heads[i]["head"]["sums"].items()}, c.me)[0] != weigh(coin("gamma", c.name, i, heads[i]["head"]["digests"]), pts[i])]
            if miss and c.share is None and not p.keeps("the replay forms memory"):
                return "tags", c.V, dict(tags={})
            if miss:
                c.dead = True
                return "complaint", c.V, dict(test="points", dealers=miss)
            c.k, c.X, c.at = k, dict(zip(ROW, (sum(col) % P for col in zip(c.own, *pts.values())))), "relay1"
            return c.echo("fit")
        if what in ("relay1", "relay2", "relay3"):
            text = dict(relay1=("fit",), relay2=("ends",), relay3=("use", getattr(c, "msg", 0)))[what]
            got = c.count(m["tags"], *text)
            if len(got) <= 2 * f and (c.share is not None or p.keeps("the replay forms memory")):
                c.tags = got
                return "notice", c.V, {}
            if what == "relay1":
                out = c.terms(1, m["group"])
                c.tags, c.at = set(), "sums1"
                return out
            c.tags = set()
            if what == "relay2":
                e, c.at = ends(c.X, c.o, coin("fold", c.V)), "lock"
                return "ends", c.V, dict(points=e, sig=c.sign(n, "ends", c.name, c.V, e))
            c.at = "done"
            return "points", c.V, dict(z=[(c.o[1][0] + c.X["l"] + coin("c", c.V, c.msg) * (c.share or 0)) % P])
        if what == "again":
            return c.terms(int(c.at[-1]), m["group"])
        if what in ("sums1", "sums2"):
            level = int(what[-1])
            p.form(vec(m["sums"], level))
            c.group(m["group"])
            c.o[level], c.V, c.at = m["sums"], H(c.V, m["sums"]), ("sums2", "relay2")[level - 1]
            return c.terms(2, m["group"]) if level == 1 else c.echo("ends")
        if what == "lock":
            e = {j: x["points"] for j, x in m["ends"].items() if j in c.M and good(p, j, x["sig"], "ends", c.name, c.V, x["points"])}
            p.form(len(e) > 2 * f and fits(e, f) and (lambda v: v[0] * v[1] % P == v[2])(at(e, 0)))
            c.locked, c.at = True, "use"
            return "empty", c.V, {}
        if what == "use":
            p.form(c.share is None or m["msg"] in p.approved)
            c.msg, c.at = m["msg"], "relay3"
            return c.echo("use", c.msg)
        p.form(False)


class Member(Numbered):
    def __init__(s, net, disk, corrupt=False):
        Party.__init__(s, net, disk["me"], corrupt)
        s.rec, s.me, s.sk, s.disk, s.hellos, s.batches, s.approved, s.lie = disk["rec"], disk["me"], disk["sk"], disk, {}, {}, set(), {}

    @step("task")
    def hello(s, task):
        s.form(task["digest"] == s.rec["digest"])
        nonce = s.fresh(64)
        s.hellos[nonce] = s.fresh()
        return s.seal("hello", 0, H(task), dict(nonce=nonce, sig=hedged(s, "hello", task, nonce)))

    @step("name", "number", "msg")
    def deliver(s, name, number, msg):
        if name not in s.batches:
            s.form(msg["what"] == "list" and number == 1 and named(msg["task"], msg["hellos"]) == name and msg["task"]["digest"] == s.rec["digest"])
            hs, f = msg["hellos"], s.rec["f"]
            s.form(2 * f < len(hs) <= 3 * f + 1 and hs.get(s.me, {}).get("nonce") in s.hellos and all(good(s, j, h["sig"], "hello", msg["task"], h["nonce"]) for j, h in hs.items()))
            key = lambda i, x: xor(x["masked"], mask(s, s.net.decaps(s.disk["dk"], x["ct"]), x["ct"], name, i, s.me))
            seed = s.net.F(s.hellos.pop(hs[s.me]["nonce"]), "seed", name)

            def link(l, k):
                """The coins of a link read the stored key and the key of l, and not the seed that a disclosure shows."""
                ct, ss = s.net.encaps(s.rec["ek"][l], s.net.F(s.disk["dk"], "coins of links", H(s.rec["ek"][l])))
                return ct, xor(k, mask(s, ss, ct, name, s.me, l))
            s.batches[name] = dict(name=name, n=0, run=name, sent={}, core=Core(s, s.me, seed, key, link, s.disk["share"], s.lie))
        return s.take(s.batches[name], number, msg)

    @step("accused", "taken", "seed", "keys", "compared", "objections?")
    def replay(s, accused, taken, seed, keys, compared, objections=None):
        """The replay of each batch, robust and packed."""
        first = taken[0][1]
        s.form(first["what"] == "list" and accused in first["hellos"])
        name = named(first["task"], first["hellos"])
        s.need(task_of_the_replay=first["task"]["digest"] == s.rec["digest"])
        body = s.read(compared, accused)
        history(s, name, taken, compared)
        sd = s.read(seed, accused, "seed_signed")
        s.need(kind_of_a_disclosure=seed["kind"] == "seed", seed_under_this_name=seed["view"] == name)
        s.form("seed" in sd)
        s.need(no_verdict_on_a_use=all(m["what"] not in ("use", "relay3") for _, m in taken), no_verdict_on_a_key_complaint=(compared["kind"], body.get("test")) != ("complaint", "key"))

        def key(i, x):
            s.form(i in keys)
            s.need(hash_of_a_batch_key=H("kappa", keys[i], name, i, accused) == x["hash"])
            return keys[i]
        sent = body.get("parcels", {}) if compared["kind"] == "deal" else {}      # ciphertexts of links and the keys masked under them are taken as they were sent
        core = Core(s, accused, sd["seed"], key, lambda l, k: (sent.get(l, {}).get("ct"), sent.get(l, {}).get("masked")))
        if objections is None or s.keeps("objections from the answers"):
            core.waits = sorted(i for _, m in taken if m["what"] == "answered" for i in m["answers"])
        else:
            core.waits = sorted(i for i, x in objections.items() if s.net.valid(s.rec["vk"][accused], x, *objection(s, accused, i)))

        def run():
            for n, m in taken:
                if m["what"] == "test":
                    core.head = m["heads"][accused]["head"]      # compared at its own message
                out = core.answer(m, n)
            return out
        differs(s, compared, run)
        return s.verdict(accused)


class Lead(Signer):
    """A coordinator that is party me. It signs its replies, tests each answer, and keeps what each member took and answered."""

    KINDS = dict(list=["deal"], test=["tags", "complaint", "lack"], answered=["tags", "complaint"], objected=["answers"], relay1=["terms", "empty", "notice"], again=["terms", "empty"], sums1=["terms", "empty"],
                 sums2=["tags"], relay2=["ends", "notice"], lock=["empty"], use=["tags"], relay3=["points", "notice"], vote=["vote"], seeds=["seed"])

    def view(s, B, msgs):
        V = B["name"]
        for m in msgs:
            V = H(V, {i: h["head"] for i, h in m["heads"].items()}) if m["what"] == "test" else H(V, m["sums"]) if "sums" in m else V
        return B["name"] if msgs[-1]["what"] in ("objected", "vote", "seeds") else V

    def kinds(s, j, msg):
        """The kinds that the step gives for party j. Where terms are asked, the empty answer is that of a party outside the group."""
        ks = s.KINDS[msg["what"]]
        if "terms" not in ks:
            return ks
        listed = j in msg.get("group", msg.get("list"))
        return [k for k in ks if k == "notice" or (k == "empty") != listed]

    def proves(s, j, msgs, body): return False
    def count(s, B): return len(B["o"]) + 1      # of the terms in an answer
    def live(s, B): return [j for j in B["M"] if j not in B.get("silent", ())]
    def waits(s, B, j, msg): return j in B.get("silent", ()) and msg["what"] not in ("vote", "seeds") and s.keeps("pace")      # no late answer comes in this toy
    def excused(s, msg): return False

    def inside(s, B, j, msg, kind, b):
        """The tests of the base on what a body holds, which the signature on the answer leaves out or does not judge."""
        if kind == "deal":
            s.need(signature_on_a_header=lambda: good(s, j, b["sig"], "header", B["name"], b["head"]),
                   hashes_in_a_header=lambda: len(b["head"]["sums"]) == s.f + 1 and set(b["parcels"]) == set(B["M"]) - {j} and all(H(x) == b["head"]["digests"][l] and vec(x["item"], len(ROW) + 1) for l, x in b["parcels"].items()))
        if kind == "ends":
            s.need(signature_on_ends=lambda: good(s, j, b["sig"], "ends", B["name"], B["V"], b["points"]))
        if kind == "vote":
            s.need(signature_on_a_vote=lambda: good(s, j, b["sig"], "open", B["name"]))
        if kind == "seed":
            s.need(a_disclosure_is_whole="seed" in b)

    def fitting(s, e):
        """The largest set of 2f + 1 or more senders whose ends fit."""
        return next((S for n in range(len(e), 2 * s.f, -1) for S in combinations(sorted(e), n) if fits({j: e[j]["points"] for j in S}, s.f)), None)

    def accept(s, B, j, n, msg, out):
        """The row on answers. A word of lack counts only as an objection of the form that the base gives.
        Gives 2 for an answer, 1 if the message counts as taken while the body fails a test, and else 0."""
        run, taken, grade = B["name"], B["taken"][j] + [(n, msg)], 0
        for k, m in taken:
            run = H(run, k, m)
        try:
            s.need(kind_of_an_answer_in_a_batch=out["kind"] in s.kinds(j, msg))
            if out["kind"] != "lack" or "objections" not in out["body"] or not forms(s, "unsigned words count as in the base"):
                x = dict(view=0, request=0, sig=0) | out
                s.need(signature_of_an_answer_in_a_batch=s.net.valid(s.rec["vk"][j], x["sig"], *line(s, s.rec["digest"], x["kind"], x["view"], x["request"], x["body"])),
                       view_of_an_answer_in_a_batch=x["view"] == s.view(B, [m for _, m in taken]), request_of_an_answer_in_a_batch=x["request"] == field(s, B["name"], n, msg, run))
                grade = 1
                if x["kind"] == "proof" and not s.corrupt and not s.proves(j, [m for _, m in taken], x["body"]):
                    raise Refused("form")
                s.inside(B, j, msg, x["kind"], x["body"])
            else:
                ob = out["body"]["objections"]
                s.need(objections_on_links=s.rec["links"], an_objection_names_a_dealer=bool(ob), an_objection_names_dealers_only=set(ob) <= set(B["M"]), an_objection_names_others=j not in ob,
                       objections_signed=lambda: all(s.net.valid(s.rec["vk"][j], x, *objection(s, j, i)) for i, x in ob.items()))
        except Refused as e:
            s.net.refused.append((s.name, "accept", e.args[0]))
            return grade
        return 2

    def __init__(s, net, disk, p, corrupt):
        Party.__init__(s, net, "lead", corrupt)
        s.rec, s.me, s.sk, s.p, s.f, s.replies = disk["rec"], disk["me"], disk["sk"], p, disk["rec"]["f"], []

    def send(s, B, j, msg, number=None):
        if s.waits(B, j, msg):
            return None
        n = number or B["n"].get(j, 0) + 1
        req = H(j if forms(s, "receiver in a reply") else 0, B["name"] if forms(s, "name in a reply") else 0, n if forms(s, "number in a reply") else 0)
        s.replies.append(s.seal(("reply " if forms(s, "kinds of replies") else "") + msg["what"], B["V"] if forms(s, "view in a reply") else 0, req, dict(msg=msg)))
        out = s.net.show(s.p[j].deliver(name=B["name"], number=n, msg=msg))
        if out or forms(s, "a number is given once"):
            B["n"][j] = max(n, B["n"].get(j, 0))
        parts = out if isinstance(out, list) else [out] if out else []
        B.setdefault("heard", {}).setdefault(j, []).extend(parts)
        if out:
            out = parts[0] if len(parts) == 1 else dict(parts[0], body=dict(terms=[t for x in parts for t in x["body"]["terms"]]))
        loose = out and not s.corrupt and (len(parts) > 1 and forms(s, "one message for a view") or out["kind"] == "terms" and not vec(out["body"].get("terms"), s.count(B)))
        grade = min((s.accept(B, j, n, msg, x) for x in parts), default=0)
        if grade:
            B.get("left", {}).pop((j, H(msg)), 0)
            B["taken"][j].append((n, msg))
            B["got"][j].append(out)
        elif out or s.keeps("a refusal is no answer"):
            B.setdefault("left", {})[j, H(msg)] = msg["what"]
        if (grade < 2 or loose) and (out or s.keeps("a refusal is no answer")):
            B.setdefault("silent", set()).update(() if s.excused(msg) else [j])
            out = None
        return out

    def restart(s, B):
        """A new process. A loose one goes on from a record that was written before its last message."""
        if forms(s, "batches end with the coordinator"):
            return None
        B["n"] = {j: n - 1 for j, n in B["n"].items()}
        return B

    def start(s, who=None):
        task = dict(digest=s.rec["digest"])
        hs = {j: s.p[j].hello(task=task) for j in who or s.p}
        hs = {j: h for j, h in hs.items() if good(s, j, h["body"]["sig"], "hello", task, h["body"]["nonce"]) or not s.keeps("signature on a hello")}
        hellos = {j: h["body"] for j, h in hs.items()}
        name = named(task, hellos)
        B = dict(name=name, V=name, M=sorted(hs), n=dict.fromkeys(hs, 0), taken={j: [] for j in hs}, got={j: [] for j in hs}, hellos=hs, o={})
        B["deals"] = {j: x["body"] for j in B["M"] for x in [s.send(B, j, dict(what="list", task=task, hellos=hellos))] if x}
        if len(B["deals"]) < len(hs):      # a member with no dealing ends the batch, as in the specification of the base
            return B
        heads = {j: dict(head=d["head"], sig=d["sig"]) for j, d in B["deals"].items()}
        B["fit"] = {j: s.send(B, j, dict(what="test", heads=heads, parcels={i: d["parcels"][j] for i, d in B["deals"].items() if i != j})) for j in B["M"]}
        B["V"], B["objections"] = H(name, {i: h["head"] for i, h in heads.items()}), {j: x["body"]["objections"] for j, x in B["fit"].items() if x and x["kind"] == "lack"}
        if any(x and x["kind"] == "complaint" for x in B["fit"].values()):      # votes come at once, and no objection is passed on
            return B
        obs = B["objections"]
        ans = {i: s.send(B, i, dict(what="objected", objections={j: ob[i] for j, ob in obs.items() if i in ob})) for i in sorted(set().union(*obs.values()))}      # one step
        B["dropped"] = not all(ans.values()) and s.keeps("drop on an open objection")
        for j, ob in obs.items():
            B["fit"][j] = not B["dropped"] and all(ans[i] for i in ob) and s.send(B, j, dict(what="answered", answers={i: ans[i]["body"]["answers"][j] for i in ob}))
        return B

    def tags(s, got, j, who=None): return {i: x["body"]["tags"][j] for i, x in got.items() if i != j and x and x["kind"] == "tags" and (who is None or i in who)}
    def total(s, got, g): return [sum(col) % P for col in zip(*(got[j]["body"]["terms"] for j in g if got[j] and "terms" in got[j]["body"]))]

    def run(s, B, group=None):
        """From the echo of the test to the lock, or to the votes and seeds. Where too few members are left for a group or send ends, the batch is dropped with no vote. Tags are relayed with no count of their senders."""
        g = group or B["M"][-2 * s.f - 1:]
        if "fit" not in B or B.get("dropped"):
            return False
        if all(x["kind"] == "tags" for x in B["fit"].values() if x):
            B["open"] = [j for j in s.live(B) if not B["fit"][j]]
            if B["open"] and not s.corrupt:      # the echo closes only once each member has sent its tags or is silent
                return False
            got = {j: s.send(B, j, dict(what="relay1", tags=s.tags(B["fit"], j), group=g)) for j in B["M"]}
            if any(x and x["kind"] == "notice" for x in got.values()):
                s.kill(B)
                return False
            for level in (1, 2):
                while B.get("silent", set()) & set(g):      # the values are asked again, of a group with no silent member
                    g = s.live(B)[:2 * s.f + 1]
                    if len(g) <= 2 * s.f:
                        return False
                    got = {j: s.send(B, j, dict(what="again", group=g)) for j in B["M"]}
                B["o"][level] = s.total(got, g)
                got = {j: s.send(B, j, dict(what="sums%d" % level, sums=B["o"][level], group=g)) for j in B["M"]}
                B["V"] = H(B["V"], B["o"][level])
            got = {j: x for j in B["M"] for x in [s.send(B, j, dict(what="relay2", tags=s.tags(got, j)))] if x}
            if all(x["kind"] == "ends" for x in got.values()):      # a notice leads to votes
                e = {j: x["body"] for j, x in got.items()}
                if len(e) <= 2 * s.f:
                    return False
                on = s.fitting(e) if s.keeps("ends that fit") else fits({j: x["points"] for j, x in e.items()}, s.f) and sorted(e)
                if on and (lambda v: v[0] * v[1] % P == v[2])(at({j: e[j]["points"] for j in on}, 0)):
                    return all([s.send(B, j, dict(what="lock", ends={i: e[i] for i in on})) for j in s.live(B)])
        s.kill(B)
        return False

    def kill(s, B):
        votes = {j: x["body"]["sig"] for j in B["M"] for x in [s.send(B, j, dict(what="vote"))] if x}
        if len(votes) <= 2 * s.f and s.keeps("count of votes"):
            return
        B["seeds"] = {j: x for j in B["M"] for x in [s.send(B, j, dict(what="seeds", votes=votes))] if x}

    def use(s, B, msg):
        got = {j: s.send(B, j, dict(what="use", msg=msg)) for j in B["M"]}
        z = {j: x["body"]["z"] for j in B["M"] for x in [got[j] and s.send(B, j, dict(what="relay3", tags=s.tags(got, j)))] if x and x["kind"] == "points"}
        return at(z, 0)[0] if len(z) > 2 * s.f and fits(z, s.f) else None

    def keys(s, B, j): return {i: s.net.F(x["body"]["seed"], "batch key", B["name"], i, j) for i, x in B["seeds"].items() if i != j and "seed" in x["body"]}
    def case(s, B, j, k): return dict(accused=j, taken=B["taken"][j][:k + 1], seed=B["seeds"][j], keys=s.keys(B, j), compared=B["got"][j][k])
