"""Parties for resets_general_inputs.py: a small signer under the compiler of proofs/resets-general.md, with the tests of Tables A and B.

The base signs in three rounds. The first f + 1 signers, or dealers that the description names, deal a nonce by encrypted points, all send a weighted image of their point, and the senders of round 3 send a weighted response.
The tag of a dealt ciphertext reads its KEM secret, a key of dealer and receiver, both ends, the session and the attempt, so a point is neither forged nor moved to another run or dealer.
With no approval the base steps in silence and later opens its point. With bits, round 2 also lists a secret digit modulo 3 of each signer, which round 3 compares with the list.
Values are linear forms over a small field. An image is a form that travels under the word "img" and shows nothing of its value, which stands for a one-way map.
A response is one value. Masks and seals on values add in the field, apart from the class Sealer. A secret verdict or digit is a hash of the point of the nonce.
"""
import copy

from _inputs_kit import *

LEN, ZERO = 64, bytes(32)      # a ciphertext of the base is 32 bytes of KEM and 32 of tag, beside one padded value
at = lambda c, j: sum(v * pow(j + 1, k, PRIME) for k, v in enumerate(c))
chal = lambda mu, W: int.from_bytes(H("challenge", mu, W)[:4], "little") % (PRIME - 1) + 1
xors = lambda xs, n: functools.reduce(xor, xs, bytes(n))


def bound(n, ss, key, o, j, tau, attempt, v):
    """The tag of a ciphertext of the base from dealer o to receiver j."""
    n.met.add("base tag")
    return n.mix((ss,) if "base tag" in n.drop else (ss, n.F(key, "session", o, j, tau, attempt)), "tag", v)


def weight(P, i):
    w = 1
    for j in set(P) - {i}:
        w = w * (j + 1) * pow(j - i, -1, PRIME) % PRIME
    return w


class View(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.log, n.worlds = [], []      # approvals, and the lists in play

    def see(n, m):
        """The network sees a message. Images show nothing."""
        if isinstance(m, dict):
            for k, v in m.items():
                if k != "img":
                    n.see(v)
        else:
            n.show(m)
        return m

    def mix(n, parents, *label):
        """A hash of secrets, which the adversary knows once it knows them all."""
        out = flow(32, "mix", parents, label)
        n.rule(parents, out)
        return out

    def use(n, key): return key if key in n.close() else n.rng.bytes(32)      # the adversary computes with keys that it knows

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)      # a receiver recovers the coins, as in ML-KEM
        return ct, ss

    def plain(n, form):
        """True if the adversary can take all masks off this form and finds zero."""
        known = n.close()
        return not any(v in form.c for (k, _, _), v in n.var.items() if k not in known)

    def spans(n, form):
        """True if the view fixes this form."""
        known = n.close()
        live = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars)
        pivots = {}

        def cut(f):
            r = {k: v for k, v in f.c.items() if k in live}
            while r and (lead := max(r)) in pivots:
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return r
        for f in n.forms:
            if r := cut(f):
                inv = pow(r[max(r)], -1, PRIME)
                pivots[max(r)] = {k: v * inv % PRIME for k, v in r.items()}
        return not cut(form)


class Signer(Party):
    """One process. disk holds the own key, the KEM key for links and the records. A record holds the description, the number, the share, the key of the base and the pair keys."""

    def __init__(s, net, disk, corrupt=False):
        super().__init__(net, disk["name"], corrupt)
        s.disk, s.supply, s.clock, s.ses, s.per, s.old, s.left, s.yes = disk, [], 0, None, None, None, [], []

    def keeps(s, rule):
        """A corrupt process forms its values as the code does, and makes no test."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def twin(s):
        t = copy.copy(s)
        t.supply, t.ses, t.per, t.old, t.left, t.yes = (copy.deepcopy(x) for x in (s.supply, s.ses, s.per, s.old, s.left, s.yes))
        return t

    def draw(s): return s.supply.pop(0) if s.supply else s.fresh()

    def fall(s):
        """The adversary reads store and memory. left holds what was not erased, and the draws of sessions, since a fall shows the history of the base."""
        s.net.show([s.disk, s.ses, s.per, s.old, s.left])

    def approve(s, record, request):
        """A word of the caller, which the game logs."""
        s.yes.append((record, request))
        s.net.log.append((s.name, s.disk["records"][record]["desc"]["pk"], request))

    def load(s, record):
        if record not in range(len(s.disk["records"])):
            raise Refused("fields")
        R = s.disk["records"][record]
        d = R["desc"]
        s.need(least_size=all(len(S) >= d["T"] for S in d["sets"]), quorum=all(len(S) + d["f"] < 2 * h for S, h in d["sets"].items()),
               echo_of_all=not d["level4"] or d["form"] not in ("echo", "wait") or all(len(S) == h for S, h in d["sets"].items()),
               level_of_key=all(x["desc"]["level4"] == d["level4"] for x in s.disk["records"] if x["desc"]["pk"] == d["pk"]))
        return R

    # Table B: links

    @step("record", "exchange?", "keys?")
    def period(s, record, exchange=None, keys=None):
        R, n = s.load(record), s.net
        d, i = R["desc"], R["i"]
        s.need(new_period=s.per is None)
        ex = d["exchange"] if s.keeps("exchange") or exchange is None else exchange
        eks = d["link"] if s.keeps("peer keys") or keys is None else keys
        rho = s.draw()
        s.per = dict(R=record, ex=ex, p=s.clock, own={}, links={})
        for j in R["pair"]:
            named = (s.clock if d["named"] and s.keeps("coins number") else 0, (i, j, eks[j]) if s.keeps("coins receiver") else 0, H(d) if s.keeps("coins description") else 0)
            coins = n.mix((s.disk["kappa"], rho) if s.keeps("coins key") else (rho,), "coins", named)
            s.per["own"][j] = n.encaps(eks[j], coins)
            if not s.keeps("erase coins"):
                s.left.append(coins)
        if not s.keeps("erase draw"):
            s.left.append(rho)
        both = ex in ("confirmed", "both")
        return dict(p=s.clock, out={j: dict(ct=ct, mac=None if both else s.mac(i, j, ct, None, s.clock)) for j, (ct, _) in s.per["own"].items()})

    def mac(s, a, b, ab, ba, p):
        R, ex = s.disk["records"][s.per["R"]], s.per["ex"]
        cts = (ab, ba) if ex in ("confirmed", "both") and s.keeps("mac both") else (ab,)
        body = ((a, b) if s.keeps("mac names") else None, cts if s.keeps("mac order") or a < b else cts[::-1])
        return s.net.F(R["pair"][b if a == R["i"] else a], "mac", body, H(R["desc"]) if s.keeps("mac description") else None, p if ex in ("numbered", "both") and s.keeps("mac number") else None)

    @step("peer", "ct")
    def confirm(s, peer, ct):
        if s.per is None:
            raise Refused("fields")
        P, i = s.per, s.disk["records"][s.per["R"]]["i"]
        if P["ex"] not in ("confirmed", "both") or peer not in P["own"] or len(ct) != 32:
            raise Refused("fields")
        s.need(confirm_unlinked=peer not in P["links"])
        return dict(mac=s.mac(i, peer, P["own"][peer][0], ct, P["p"]))

    @step("peer", "ct", "mac", "p?")
    def take(s, peer, ct, mac, p=None):
        if s.per is None:
            raise Refused("fields")
        P, n = s.per, s.net
        R = s.disk["records"][P["R"]]
        i = R["i"]
        if peer not in P["own"] or len(ct) != 32:
            raise Refused("fields")
        mine, secret = P["own"][peer]
        s.need(one_link=peer not in P["links"], mac=lambda: mac == s.mac(peer, i, ct, mine, P["p"] if s.keeps("own number") or p is None else p))
        theirs, k = n.decaps(s.disk["dk"], ct), (R["pair"][peer],)
        lasting, fresh = k if s.keeps("pair key in link") else (), s.keeps("secret in link")
        key = lambda K, a, b, ab, ba: n.mix((K,) + lasting if fresh else k, "link", a, b, ab, ba if s.keeps("both ciphertexts") else None)
        (a, b), (Kab, Kba), cts = ((i, peer), (secret, theirs), (mine, ct)) if i < peer else ((peer, i), (theirs, secret), (ct, mine))
        edge = n.mix(((Kab, Kba) if s.keeps("both secrets") else (Kab,)) + lasting if fresh else k, "edge", a, b, cts if s.keeps("ciphertexts in edge") else None)
        P["links"][peer] = dict(out=key(secret, i, peer, mine, ct), inn=key(theirs, peer, i, ct, mine), edge=edge, cts=(mine, ct))
        if not s.keeps("memory only"):
            s.disk.setdefault("kept", []).append(P["links"][peer])
        return dict(ok=True)

    def end(s):
        """The timer ends the period."""
        P = s.per
        if not s.keeps("erase keys"):
            s.left.append([L for L in P["links"].values()])
        if not s.keeps("erase secrets"):
            s.left.append([v for j, v in P["own"].items() if j in P["links"]])
        if not s.keeps("erase waiting"):
            s.left.append([v for j, v in P["own"].items() if j not in P["links"]])
        if s.keeps("end sessions"):
            s.ses = None
        still = {j: (ct, None) for j, (ct, _) in P["own"].items() if j not in P["links"]}      # an exchange that stays open keeps its ciphertexts and no secret
        s.old, s.per = (None if s.keeps("end exchange") else dict(P, own=still, links={})), None

    def tick(s, started_late):
        """The clock passes to the next number. A timer of full length still runs after a late start."""
        s.clock += 1
        if s.keeps("timer by number") or not started_late:
            s.end()

    @step("peer", "ct")
    def late(s, peer, ct):
        """A confirmation after the end of the period, which only a process that kept its exchange can give."""
        if not s.old:
            raise Refused("end exchange")
        s.per, now = s.old, s.per
        out = s.confirm(peer=peer, ct=ct)
        s.per = now
        return out

    # Table A: a session

    @step("record")
    def start(s, record):
        R, n = s.load(record), s.net
        linked = R["desc"]["exchange"] is not None
        if linked and (s.per is None or s.disk["records"][s.per["R"]]["pair"] != R["pair"]):
            raise Refused("fields")
        s.need(period_record=not linked or s.disk["records"][s.per["R"]]["desc"] == R["desc"])
        links = dict(s.per["links"]) if linked else None
        L = H("L", s.per["p"] if s.per["ex"] in ("numbered", "both") and s.keeps("number in list") else 0, [(R["i"], j, x["cts"]) for j, x in sorted(links.items())]) if linked and s.keeps("links in string") else None
        rho, rec = s.draw(), H("record", R) if s.keeps("record") else None
        s.left.append(rho)
        under = (s.disk["kappa"], rho) if s.keeps("own key") else (rho,)
        if rec:      # the hash of a record is hidden while the keys in the record are
            n.rule((R["dk"], *R["pair"].values(), *R["own"].values()), rec)
            under += (rec,)
        v, u = n.mix(under, "seed", L), n.mix(under, "string" if s.keeps("seed label") else "seed", L)
        s.ses = dict(R=record, v=v, u=u, links=links, tau=None, att={})
        return dict(u=u)

    @step("S", "request", "strings", "h?", "form?")
    def open(s, S, request, strings, h=None, form=None):
        Z = s.ses
        if Z is None or len(strings) != len(S) or any(len(u) != 32 for u in strings):
            raise Refused("fields")
        R = s.disk["records"][Z["R"]]
        d, i = R["desc"], R["i"]
        if i not in S or not set(S) <= set(range(d["N"])):
            raise Refused("fields")
        s.need(open_once=Z["tau"] is None, admitted=S in d["sets"], covered=Z["links"] is None or set(S) - {i} <= set(Z["links"]), own_string=strings[S.index(i)] == Z["u"])
        Z.update(S=S, request=request, h=d["sets"].get(S, len(S)) if s.keeps("h") or h is None else h, form=d["form"] if s.keeps("form") or form is None else form,
                 tau=H("open", *(x if s.keeps("node " + k) else None for k, x in (("key", d["pk"]), ("description", d), ("set", S), ("opening", request), ("strings", strings)))))
        return dict(ok=True)

    def key(s, j, kind):
        Z = s.ses
        if Z["links"] is None:
            return s.disk["records"][Z["R"]]["pair"][j]
        now = s.per["links"] if s.per else {}
        if j in Z["links"]:
            return (Z["links"][j] if s.keeps("session keys") else now.get(j, Z["links"][j]))[kind]
        s.need(no_later_link=False)
        return now.get(j, {}).get(kind, ZERO)

    def enter(s, attempt, r):
        Z = s.ses
        if Z is None or Z["tau"] is None:
            raise Refused("fields")
        A = Z["att"].get(attempt)
        if r > 1:
            if A is None or r not in A["node"] and r - 1 not in A["node"]:
                raise Refused("fields")
            s.need(once=A["r"] == r - 1, echo_first=not A["wait"], stop=not A["dead"])
        R = s.disk["records"][Z["R"]]
        return Z, A, R, R["desc"], R["i"]

    def node(s, A, r, *inputs):
        A["node"][r] = H("node", A["node"][r - 1] if s.keeps("node chain") else r, inputs)
        A["r"] = r
        return A["node"][r]

    def tag(s, key, a, b, tau): return s.net.F(key, "tag", (a, b) if s.keeps("tag ends") else (min(a, b), max(a, b)), tau if s.keeps("tag node") else None)

    def send(s, A, r, P, body):
        """body maps (kind, owner of the slot) to a value, with kind "bytes", "z" or "img". The form of the round decides how it leaves."""
        Z, n = s.ses, s.net
        i, S, tau = s.disk["records"][Z["R"]]["i"], Z["S"], A["node"][r]
        form = {"echo": "wait" if r == 3 else "mask", "tags": "mask", "list": "mask", "masked": "mask"}.get(Z["form"], Z["form"])
        tags = {j: s.tag(s.key(j, "out"), i, j, tau) for j in S if j != i} if form != "mask" or Z["form"] == "tags" and r == 3 else None
        if tags and not s.keeps("tag label"):      # one label for both: the tag toward a higher number is the mask of this pair
            tags["mask"] = [n.stream(s.key(j, "out"), 1, "z", (i, j), tau) for j in S if j > i]
        if form == "wait":
            A["wait"] = (r, body if i in P else None)
            return dict(tags=tags)
        if i not in P:
            return dict(silent=True)
        out = {}
        for (kind, slot), v in body.items():
            if form == "seal":
                K = n.mix(tuple(s.tag(s.key(j, "inn"), j, i, tau) for j in S if j != i), "seal", tau, S, i)
                terms = [(K, 1, (slot,))]
            else:
                peers = [j for j in P if j != i and (slot is None or slot in (i, j))] if slot is None or s.keeps("gates") else []
                terms = [(s.key(j, "edge"), 1 if i < j else -1, ((min(i, j), max(i, j)), tau if s.keeps("mask node") else A["node"][r - 1]) + ((slot,) if slot is not None and s.keeps("gate slot") else ())) for j in peers]
            for k, sign, label in terms:
                v = xor(v, n.F(k, kind, *label, size=len(v))) if kind == "bytes" else v + sign * n.stream(k, len(v), kind, *label)
            out.setdefault(kind, {})[slot] = v
        return dict(out, tags=tags)

    @step("attempt", "tags")
    def go(s, attempt, tags):
        """The waiting echo. tags lists pairs of a number and a tag."""
        Z = s.ses
        A = Z and Z["att"].get(attempt)
        if not A or not A["wait"]:
            raise Refused("fields")
        (r, body), i = A["wait"], s.disk["records"][Z["R"]]["i"]
        who = [j for j, _ in tags]
        if not set(who) <= set(s.disk["records"][Z["R"]]["pair"]):
            raise Refused("fields")
        s.need(tags_inside=set(who) <= set(Z["S"]), tags_once=rising(who), tags_count=len(who) >= Z["h"] - 1, tags=lambda: all(t == s.tag(s.key(j, "inn"), j, i, A["node"][r]) for j, t in tags))
        A["wait"], out = None, {}
        for (kind, slot), v in (body or {}).items():
            out.setdefault(kind, {})[slot] = v
        return out

    @step("attempt")
    def one(s, attempt):
        Z, A, R, d, i = s.enter(attempt, 1)
        n, S = s.net, Z["S"]
        s.need(attempt_range=attempt in range(d["cap"]), begun=A is None)
        A = Z["att"][attempt] = dict(r=0, node={0: Z["tau"]}, wait=None, dead=False, abort=False, approved=False, own=Lin(0))
        tau, dealers, body = s.node(A, 1, attempt if s.keeps("node attempt") else None), d["dealers"] or S[:d["f"] + 1], {}
        for o in dealers:
            body["bytes", o], body["z", o] = bytes(LEN * (len(S) - 1)), np.array([Lin(0)] * (len(S) - 1), object)
        if i in dealers:
            coins = n.F(Z["v"], "coins", i, tau) if s.keeps("coins on node") else s.draw()
            c, cts, vals = n.stream(coins, d["deg"] + 1, "nonce"), b"", []
            for j in S:
                if j != i:
                    ct, ss = n.encaps(d["base"][j], n.F(coins, "kem", j))
                    vals.append(at(c, j) + (n.stream(ss, 1, "pad")[0] if s.keeps("ciphertext") else 0))
                    cts += ct + bound(n, ss, R["own"][j], i, j, Z["tau"], attempt, vals[-1])
            A["own"], A["clear"] = at(c, i), (cts, np.array(vals, object))
            body["bytes", i], body["z", i] = A["clear"]
        if Z["form"] in ("wait", "seal"):
            body = {k: v for k, v in body.items() if k[1] == i}
        return s.send(A, 1, S, body)

    def filler(s, A, r, kind):
        if not s.keeps("abort hidden"):
            A["dead"] = True
            raise Refused("abort")
        key = s.net.F(s.ses["v"], "abort", A["node"][r]) if s.keeps("abort coins") else s.draw()
        return s.net.stream(key, 1, kind)[0] if s.keeps("abort uniform") else Lin(0)

    def asked(s, request, mu, requests):
        """The request of the round of approval. It gives what the node reads, the digest of the message, and the tests."""
        Z = s.ses
        R = s.disk["records"][Z["R"]]
        if not isinstance(request, dict) or set(request) != {"msg", "S", "name"}:
            raise Refused("fields")
        common, formed = s.keeps("common request") or requests is None, s.keeps("digest formed") or mu is None
        if not common and (requests[Z["S"].index(R["i"])] != H(request) or not formed and R["i"] in Z["S"][:R["desc"]["f"] + 1] and mu != H("mu", request["msg"])):
            raise Refused("base")      # with private requests the first f + 1 signers test the digest, which keeps level 0
        yes = any((r == Z["R"] or not s.keeps("approval record")) and (q == request or not s.keeps("approval request")) for r, q in s.yes)
        return (request if common else requests, None if formed else mu) if s.keeps("node request") else None, H("mu", request["msg"]) if formed else mu, request["S"] == Z["S"], yes

    @step("attempt", "mine", "digests", "request?", "mu?", "requests?")
    def two(s, attempt, mine, digests, request=None, mu=None, requests=None):
        Z, A, R, d, i = s.enter(attempt, 2)
        n, S = s.net, Z["S"]
        if list(mine) != [o for o in d["dealers"] or S[:d["f"] + 1] if o != i] or len(digests) != len(S) or any(len(x) != 32 for x in digests) or any(len(b) != LEN for b, _ in mine.values()):
            raise Refused("fields")
        read, A["mu"], named, yes = s.asked(request, mu, requests) if d["ask"] == 2 else (None, None, True, True)
        A["dead"] = True
        s.node(A, 2, digests if s.keeps("node digests") else None, read)
        s.need(own_digest=digests[S.index(i)] == H("private", mine), names_set=named)
        A["y"] = A["own"]
        for o, (b, v) in mine.items():
            ss = n.decaps(R["dk"], b[:32])
            A["abort"] |= b[32:] != bound(n, ss, R["own"][o], o, i, Z["tau"], attempt, v)
            A["y"] = A["y"] + v - (n.stream(ss, 1, "pad")[0] if s.keeps("ciphertext") else 0)
        A["abort"] |= s.rejects(A, 2, A["mu"])
        s.need(approval=yes)
        A["dead"], A["approved"] = False, True
        body = {("img", None): np.array([s.filler(A, 2, "img") if A["abort"] else weight(S, i) * A["y"]], object)}
        if d["bits"]:
            A["bit"] = bytes([(n.F(Z["v"], "abort entry", A["node"][2]) if A["abort"] and s.keeps("abort entry") else H("bit", A["y"], A["mu"]))[0] % 3])
            body |= {("bytes", o): A["bit"] if o == i else b"\0" for o in S}
        return s.send(A, 2, S, body)

    def rejects(s, A, r, x): return s.disk["records"][s.ses["R"]]["desc"]["reject"] == r and H("verdict", A["y"], x)[0] < 128      # a verdict that reads a secret

    @step("attempt", "W", "P", "shift", "bits?", "request?")
    def three(s, attempt, W, P, shift, bits=None, request=None):
        Z, A, R, d, i = s.enter(attempt, 3)
        S = Z["S"]
        if not isinstance(W, Lin) or not set(P) <= set(range(d["N"])) or shift not in range(PRIME) or "y" not in A or d["bits"] and (len(bits or ()) != len(S) or not set(bits) <= {b"\0", b"\1", b"\2"}):
            raise Refused("fields")
        read, A["mu"], named, yes = s.asked(request, None, None) if d["ask"] == 3 else (None, A["mu"] if d["ask"] else H("mu", Z["request"]), True, True)
        A["dead"] = True
        s.need(senders_inside=set(P) <= set(S), senders_once=rising(P), senders_count=len(P) >= Z["h"], all_send=not d["level4"] or P == S, names_set=named)
        bare = shift if Z["form"] in ("wait", "seal") and s.keeps("digest under seals") else None
        s.node(A, 3, W if s.keeps("node sum") else None, P if s.keeps("node senders") else None, bits if s.keeps("node list") else None, read, bare)
        if s.keeps("approval first") or yes:
            s.need(approval=yes)
        else:      # the tags leave, and the missing approval stops only the message
            return s.send(A, 3, (), {})
        if d["bits"] and bits[S.index(i)] != A["bit"]:
            waits = bool(A["wait"])      # only a process that took this round before the echo of the last still holds its entry back
            if Z["form"] == "wait" and not waits or not s.keeps("own entry") and not (waits and s.keeps("unsent field")):      # an entry that has left in the clear has a public test
                raise Refused("entry")
            A["abort"] = A["late"] = True
        if A["abort"] and "late" not in A and not s.keeps("abort later"):
            raise Refused("abort")
        c, w = chal(A["mu"], W), weight(P, i)
        other = lambda o: Lin(0)
        if A["abort"] or s.rejects(A, 3, c):
            z = s.filler(A, 3, "z") + (shift if s.keeps("shift both") else 0)
            if Z["form"] == "tags" and not s.keeps("unsent field"):      # the accept bit has not left, and it decides
                return dict(tags=s.send(A, 3, P, {})["tags"])
            if Z["form"] == "echo" and not s.keeps("tags always"):
                raise Refused("abort")
            if not s.keeps("abort own slot"):      # a uniform element in place of the whole list
                other = lambda o: s.net.stream(s.net.F(Z["v"], "abort", A["node"][3], o), 1, "z")[0]
        else:
            z = w * (A["y"] + c * R["share"]) + shift if A["approved"] else w * A["y"] + shift
        A["dead"] = False
        if Z["form"] == "tags":      # an accept bit in the clear waits for the echo
            A["wait"] = (3, {("bit", None): bytes([not (A["abort"] or s.rejects(A, 3, c))])})
        return s.send(A, 3, P, {("z", o): np.array([z if o in (i, None) else other(o)], object) for o in (P if Z["form"] == "list" else (None,))})


class Sealer(Party):
    """The last round of the sealed form on numbers, with the pad as an XOR. The tag of the good party never leaves."""

    def __init__(s, net): super().__init__(net, "sealer"); s.y, s.share, s.pair = int(net.rng.integers(PRIME)), int(net.rng.integers(PRIME)), net.rng.bytes(32)

    @step("W", "shift")
    def three(s, W, shift):
        if shift not in range(PRIME):
            raise Refused("fields")
        tau = H("node", W, shift if s.keeps("digest under seals") else None)
        return dict(box=xor(((s.y + chal(b"m", W) * s.share + shift) % PRIME).to_bytes(2, "little"), flow(2, "seal", tau, H("tag", s.pair, tau))))
