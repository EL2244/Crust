"""A chain of terms on messages: the formats and the client of specs/simplex-lists.md, and the steps of specs/simplex-terms.md, each rule that a play drops under a name.

Real: ML-DSA-65 (package cryptography) and cSHAKE256. vectors() holds identities, committees, the fields of headers, the messages of votes, attestations and posts and the head of a list against the vectors of chain-core.
Ideal: links name the sender of an item, disks keep each write whole, an erased seed is gone, and a table keeps one signature for each key and message, in place of the deterministic mode.
The voters keep the rules in section 1 of proofs/simplex-lists.md, and beyond them one leader for each view, views that only rise, and leaders that build on the highest notarization that they were shown.
Items, committee and payload enter the body in an encoding of this file. Epochs have four heights, of which the last is quiet. Left out are extra bytes, labels, bounds on sizes,
the blocking of peers, requests for turns, the scope of a ready mark, the withdrawal of a word and faults in signing. Votes, proposals and attestations name no sender, a walk is shown true blocks alone,
and a party that has not started confirms its key for the domain that its operator reads.
The adversary is the network. It moves messages, sees who is up, and signs under the seeds that it drew or took by World.read (a key store or an image, and the identity key) or World.leak (one slot).
World.change is an act of the operators. They test names, and a word under the identity key for each listed key. That the next term has few faulty members is a premise, which they do not test.
"""
import copy
import functools
import hashlib
from pathlib import Path

from Cryptodome.Hash import cSHAKE256
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA65PublicKey

KEY, SIG, NONE, L, W = 1952, 3309, bytes(48), 4, 1


@functools.cache
def public(seed): return MLDSA65PrivateKey.from_seed_bytes(seed).public_key().public_bytes_raw()
@functools.cache
def sign(seed, m, ctx=b""): return MLDSA65PrivateKey.from_seed_bytes(seed).sign(m, ctx or None)
@functools.cache
def verify(pk, m, sig, ctx=b""):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, m, ctx or None)
        return True
    except InvalidSignature:
        return False


def H(label, x): return cSHAKE256.new(data=x, custom=b"simplex-lists/" + label).read(48)
def u(n, w=8): return n.to_bytes(w, "big")
def num(b): return int.from_bytes(b, "big")
def faults(K): return (len(K) - 1) // 3
def quorum(K): return len(K) - faults(K)
def ident(name): return H(b"identity", name if isinstance(name, bytes) else name.encode())
def D(K): return H(b"committee", u(len(K), 2) + b"".join(ident(n) + pk for n, pk in K))
def height(h): return num(h[:8])
def parent(h): return h[8:56]
def domain(h): return h[56:104]
def names(h): return h[104:152]
def digest(h): return H(b"header", h)
def is_turn(h): return names(h) != NONE
def epoch(n): return n // L
def last(n): return n % L == L - 1
def vote(kind, e, v, pv=0, p=b""): return bytes([kind]) + u(e) + u(v) + (b"" if kind == 1 else u(pv) + p)
def attest(h): return b"\3" + h[:8] + digest(h)
def change_digest(number, entries): return H(b"data", b"\1" + u(number) + b"".join(ident(n) + (b"\1" + pk if pk else b"\0") for n, pk in entries))
def leader(K, e, v): return (e + max(v, 2)) % len(K)
def filler(name, dom): return hashlib.shake_256(b"filler" + name.encode() + dom).digest(KEY)


def flat(x):
    if isinstance(x, (tuple, list)):
        return b"(" + b"".join(flat(y) for y in x) + b")"
    x = b"" if x is None else x if isinstance(x, bytes) else str(x).encode()
    return u(len(x), 4) + x


def head(b):
    rest = H(b"data", b"\2" + flat(b["items"]) + flat(b["next"]) + flat(b["payload"]))
    return u(b["height"]) + b["parent"] + b["dom"] + (D(b["next"]) if b["next"] else NONE) + H(b"data", b"\0" + rest)


class Refused(Exception):
    """A step refuses its message. The argument names the test."""


class Crash(Exception):
    """A node loses power at a named point of a step."""


def need(ok, test):
    if not ok:
        raise Refused(test)


class Rules:
    """The rules that all honest parties drop, options of a variant, the source of seeds, and a record of refusals."""

    def __init__(r, drop=(), seed=0, options=()): r.drop, r.options, r.seed, r.drawn, r.met, r.refused = set(drop), set(options), seed, 0, set(), []

    def keeps(r, rule):
        r.met.add(rule)
        return rule not in r.drop

    def fresh(r):
        r.drawn += 1
        return hashlib.shake_256(b"fresh" + u(r.seed) + u(r.drawn)).digest(32)

    def opens(r, turn): return digest(turn) if r.keeps("the domain is the digest of the turn") else names(turn)
    def message(r, dom, i, body): return b"simplex-lists" + (dom if r.keeps("each signature names the domain") else b"") + u(i, 4) + body

    def follows(r, p, c):
        return height(c) == height(p) + 1 and parent(c) == digest(p) and domain(c) == (r.opens(p) if is_turn(p) else domain(p)) and (not is_turn(c) or last(height(c)))

    def check(r, K, dom, body, count, lst):
        """Check of the list specification."""
        n, w = len(K), (len(K) + 7) // 8
        if lst is None or count > n or len(lst) != 2 + w + SIG * count or num(lst[:2]) != n:
            return False
        at = [i for i in range(8 * w) if lst[2 + i // 8] >> i % 8 & 1]
        return len(at) == count and all(i < n for i in at) and all(verify(K[i][1], r.message(dom, i, body), lst[2 + w + SIG * j:2 + w + SIG * (j + 1)]) for j, i in enumerate(at))

    def finalized(r, K, dom, h, proof): return domain(h) == dom and r.check(K, dom, vote(2, epoch(height(h)), proof[0], proof[1], digest(h)), quorum(K), proof[2])

    def evidence(r, K, dom, i, a, b):
        """Evidence: two conflicting votes, each a pair of body and signature."""
        x, y = a[0], b[0]
        clash = x[1:17] == y[1:17] and (x[0] == y[0] in (0, 2) and x != y or {x[0], y[0]} == {1, 2})
        return clash and all(verify(K[i][1], r.message(dom, i, body), sig) for body, sig in (a, b))

    def opened(r, turn, K): return dict(K=K, dom=r.opens(turn), first=epoch(height(turn) + 1), posts={}, empty=set(), change=None, marks=set())

    def apply(r, ids, st, item):
        """ApplyItem. ids maps names to identity keys."""
        K, dom = st["K"], st["dom"]
        if item[0] == "post":
            _, i, pk, sig, own = item
            need(0 <= i < len(K) and len(pk) == KEY, "form of a post")
            m = r.message(dom, i, b"\5" + pk)
            need(verify(K[i][1] if r.keeps("a post is signed by the vote key") else ids[K[i][0]], m, sig), "signature on a post")
            need(verify(pk, m, own) if "a posted key signs its post" in r.options else own is None, "second signature on a post")
            if i in st["posts"] and st["posts"][i] != pk and i not in st["empty"] and not r.keeps("the first post stands"):
                return st["empty"].add(i)
            need(i not in st["posts"], "the member has a post")
            need(r.keeps("keys may repeat") or pk not in [k for _, k in K] + list(st["posts"].values()), "repeated key")
            st["posts"][i] = pk
        elif item[0] == "change":
            _, number, entries, lst = item
            r.admits(st, number, entries)
            need(r.check(K, dom, b"\6" + change_digest(number, entries), quorum(K), lst), "T approvals")
            st["change"], st["marks"] = (number, entries), set()
        else:
            _, j, sig = item
            need(item[0] == "ready" and st["change"] and 0 <= j < len(st["change"][1]) and st["change"][1][j][1] and j not in st["marks"], "place of a mark")
            need(verify(st["change"][1][j][1], r.message(dom, j, b"\7" + change_digest(*st["change"])), sig), "signature on a mark")
            st["marks"].add(j)

    def admits(r, st, number, entries):
        who = [n for n, _ in entries]
        need(len(who) >= 4 and who == sorted(set(who)) and all(pk or n in dict(st["K"]) for n, pk in entries), "entries of a change")
        need(number < 2 ** 64 and (not st["change"] or number > st["change"][0]), "the number rises")

    def next_committee(r, st, e, R):
        """NextCommittee."""
        K, ch = st["K"], st["change"]
        at = {n: i for i, (n, _) in enumerate(K)}
        waiting = [n for j, (n, pk) in enumerate(ch[1]) if pk and j not in st["marks"]] if ch else []
        if ch and (not waiting or not r.keeps("a change waits for ready marks")):
            rows = list(ch[1])
        elif ch and st["marks"] and not r.keeps("a change takes effect whole"):
            pairs = zip([n for n, _ in ch[1] if n not in at], [n for n in at if n not in dict(ch[1])])      # a leaver stays for the newcomer that was to take its place
            rows = sorted([x for x in ch[1] if x[0] not in waiting] + [(old, None) for new, old in pairs if new in waiting])
        elif R and e + 1 >= st["first"] + R:
            rows = [(n, None) for n, _ in K]
        else:
            return None
        new, empty = [], 0
        for n, pk in rows:
            if not pk and at[n] in st["empty"]:
                pk, empty = filler(n, st["dom"]), empty + 1
            pk = pk or st["posts"].get(at[n])
            if not pk and not r.keeps("carry, and no key that nobody holds"):
                pk = filler(n, st["dom"])
            if pk or r.keeps("carry, and no drop"):
                new.append((n, pk or K[at[n]][1]))
        same = sum(x in K for x in new) if r.keeps("carried at its own name, in the cap") else sum(pk in [k for _, k in K] for _, pk in new)
        same += empty * ("empty places count in the cap" in r.options)
        return None if len(new) < 4 or same > faults(K) and r.keeps("at most f keys are carried") else tuple(new)

    def step(r, ids, R, st, up, b):
        """Step. It gives the state after the block."""
        h, st = head(b), copy.deepcopy(st)
        need(r.follows(up, h) and domain(h) == st["dom"], "the header follows")
        need(not (b["items"] and height(h) % L >= L - W), "quiet height")
        if last(height(h)):
            need(b["next"] == r.next_committee(st, epoch(height(h)), R), "the committee that is due")
            return r.opened(h, b["next"]) if b["next"] else st
        need(b["next"] is None and sum(x[0] == "change" for x in b["items"]) <= 1, "form of a block")
        for item in b["items"]:
            r.apply(ids, st, item)
        return st


def assemble(K, count, votes):
    """Assemble, from a map of index to signature. It gives None if too few votes are there."""
    at = sorted(votes)[:count]
    bits = sum(1 << i for i in at).to_bytes((len(K) + 7) // 8, "little")
    return u(len(K), 2) + bits + b"".join(votes[i] for i in at) if len(at) == count else None


def step(f):
    """A step on one message, which is copied on the way. A refusal is noted and gives None."""
    @functools.wraps(f)
    def run(s, *msg, **more):
        try:
            need(s.up, "the node is down")
            return copy.deepcopy(f(s, *copy.deepcopy(msg), **copy.deepcopy(more)))
        except Refused as e:
            s.r.refused.append((s.name, f.__name__, e.args[0]))
        except Crash:
            s.stop()
    return run


class Client:
    """The light client. a is the count of attestations that it asks of a turn, T unless a play turns the dial."""
    up = True

    def __init__(s, r, name, turn, K, a=None):
        assert D(K) == names(turn)
        s.r, s.name, s.h, s.K, s.dom, s.took, s.a = r, name, height(turn), K, r.opens(turn), [turn], a

    def attested(s, h, a, lst): return faults(s.K) < a <= quorum(s.K) and domain(h) == s.dom and s.r.check(s.K, s.dom, attest(h), a, lst)

    @step
    def take(s, h, proof, a=None):
        """Step."""
        need(s.attested(h, a, proof) if a else s.r.finalized(s.K, s.dom, h, proof), "client: the list")
        need(height(h) > s.h and not is_turn(h), "client: higher, and no turn")
        s.h = height(h)
        s.took.append(h)
        return True

    @step
    def turn(s, h, lst, K):
        final = isinstance(lst, tuple) and not s.r.keeps("a turn takes attestations") and s.r.finalized(s.K, s.dom, h, lst)
        need(final or s.attested(h, s.a or quorum(s.K), lst), "client: attestations on the turn")
        need(is_turn(h) and D(K) == names(h), "client: the committee")
        s.h, s.K, s.dom = height(h), K, s.r.opens(h)
        s.took.append(h)
        return True


def vectors():
    """True if these forms have the bytes of chain-core's vectors."""
    v = dict(x.split(" = ") for x in (Path(__file__).parents[3] / "commonware/core/vectors/lists.txt").read_text().splitlines() if " = " in x)
    v, r = {k: bytes.fromhex(x) for k, x in v.items()}, Rules()
    K = [(u(i), public(v["seed of member %d in term a" % i])) for i in range(4)]
    h0, h9 = v["header 0, encoded"], v["header 9, encoded"]
    same = [ident(u(0)) == v["identity 0"], D(K) == v["committee a"] == names(h0), digest(h0) == v["header 0"] == domain(h9), digest(h9) == v["header 9"], names(h9) == v["committee b"]]
    bodies = dict(notarize=vote(0, 0, 12, 11, digest(h9)), nullify=vote(1, 0, 11), finalize=vote(2, 0, 12, 11, digest(h9)), attest=attest(h9))
    post = r.message(digest(h0), 2, b"\5" + public(v["seed of member 2 in term b"]))
    same += [assemble(K, 3, dict.fromkeys((3, 0, 2), b"")) == v["finalization of header 9 by members 0, 2 and 3, head"], height(h9) == 9, r.follows(h0, v["header 1, encoded"]),
             hashlib.shake_256(post).digest(32) == v["post, message of member 2, digest"]]
    return all(same) and all(r.message(digest(h0), 2, b) == v[k + ", message of member 2"] for k, b in bodies.items())


class Node:
    """A validator or follower. keys and chain are its two stores, where each update is one write, and mem is lost when it stops. Messages leave through out."""

    def __init__(s, r, ids, name):
        s.r, s.ids, s.name, s.identity, s.up, s.out, s.crash_at = r, ids, name, r.fresh(), False, [], None
        s.chain, s.mem, s.backups, s.admits, s.misled = None, None, [], set(), False
        ids[name] = public(s.identity)
        s.empty_keys()

    def empty_keys(s): s.keys = dict(run=None, next=None, drawn=None, offer=None, kept=(), since=-1, used=False, marked=False, count=0, voted=None)
    def stop(s): s.up, s.mem = False, None
    def image(s): return copy.deepcopy(dict(keys=s.keys, chain=s.chain))
    def tip(s): return head(s.chain["final"][s.chain["tip"]])
    def backup(s): s.backups.append(s.image() if not s.r.keeps("vote keys stay out of backups") else dict(keys={}, chain=copy.deepcopy(s.chain)))

    def point(s, name):
        if s.crash_at == name:
            s.crash_at = None
            raise Crash

    def offer(s):
        """A first key, or a key for a change."""
        st, old = s.chain and s.chain["state"], s.keys["offer"] and (s.name, public(s.keys["offer"]))
        if not (old and (s.keys["marked"] or st and (old in st["K"] or st["change"] and old in st["change"][1]))):
            s.keys.update(offer=s.r.fresh())
        return public(s.keys["offer"])

    def confirm(s, dom): return sign(s.identity, ident(s.name) + public(s.keys["offer"]) + dom, b"confirm")

    def settle(s, K, turn, enters):
        """Settle, in one write."""
        k, keeps, listed = s.keys, s.r.keeps, [pk for _, pk in K]
        if height(turn) < k["since"]:
            return False
        held = next((x for x in ("run", "next", "offer") if k[x] and public(k[x]) == dict(K).get(s.name)), None)
        old = k["kept"] + ((k["run"],) if k["run"] and held != "run" else ())
        kept = tuple(x for x in old if not keeps("old keys are erased") or not keeps("carried at its own name, in Settle") and public(x) in listed)
        stays = held != "next" and k["drawn"] == s.r.opens(turn)
        k.update(run=held and k[held], kept=kept, offer=None if held == "offer" else k["offer"], next=k["next"] if stays else None, drawn=k["drawn"] if stays else None,
                 marked=k["marked"] and height(turn) == k["since"], since=height(turn), used=enters or k["used"] and height(turn) == k["since"] and keeps("only a higher turn clears the note on votes"))
        return True

    def counters(s, e=None):
        c, k = s.chain, s.keys
        e = epoch(c["tip"] + 1) if e is None else e
        c.update(count=k["count"] + 1)
        k.update(count=c["count"], voted=e if e in c["journal"] else k["voted"])

    def start(s, genesis, shown=(), trusted=None, launch=None):
        """Restart, and Joining if the chain store is empty. The operator gives genesis and a trusted turn, whose source names the digest of its genesis, and a peer shows turns."""
        if trusted and s.r.keeps("a trusted turn names its genesis") and launch != digest(head(genesis)):
            return s.r.refused.append((s.name, "start", "another genesis"))
        s.up, s.mem, c, k = True, dict(engine=None, key=None, pool={}, atts={}, ask=False, waited=0), s.chain, s.keys
        count, at = (c["count"], epoch(c["tip"] + 1)) if c else (0, None)
        off = not 0 <= count - k["count"] <= 1
        if not c or off or k["voted"] is not None and (k["voted"] > at or k["voted"] == at and at not in c["journal"]):
            k.update(run=None if k["used"] else k["run"], used=False, voted=None)
        fresh = c is None
        if fresh:
            c = s.chain = dict(R=genesis["payload"][2], journal={}, count=0, dead=False, wait=None, turns={}, terms={}, final={}, roots={})
        if off:
            c.update(count=max(count, k["count"]) + 1)
            k.update(count=c["count"])
        if fresh:
            s.walk(genesis, shown, trusted)
        if c["dead"]:
            s.mem["ask"] = c["dead"] == "ask"
        elif c["wait"]:
            s.send_attestation(c["wait"]["header"], c["wait"]["own"])
        else:
            try:
                s.engine(s.settle(c["state"]["K"], c["origin"], True))
            except Crash:
                s.stop()

    def walk(s, genesis, shown, trusted):
        c, block = s.chain, genesis
        s.settle(genesis["next"], head(genesis), False)
        if trusted:
            block, k = trusted, s.keys
            if k["marked"] and k["offer"] and trusted["height"] > k["since"] and (s.name, public(k["offer"])) not in trusted["next"]:
                k.update(offer=None)
            s.settle(trusted["next"], head(trusted), False)
        me = Client(s.r, s.name, head(block), block["next"])
        for h, lst, K, b, proof in shown:
            old = me.K, me.dom
            if height(h) > me.h and me.turn(h, lst, K):
                c["terms"][old[1]], c["turns"][height(h)] = old[0], (h, lst, K)
                s.settle(K, h, False)
                assert head(b) == h and s.r.finalized(*old, h, proof)
                block = b
        assert block is not trusted
        s.stand_on(block, H(b"data", b"state") if block is genesis else None)

    def stand_on(s, block, root):
        c, h = s.chain, head(block)
        c["final"][height(h)], c["roots"][height(h)], c["terms"][s.r.opens(h)] = block, root, block["next"]
        c.update(tip=height(h), state=s.r.opened(h, block["next"]), origin=h, wait=None, dead=False)

    def engine(s, signs=True):
        c, k = s.chain, s.keys
        st, e = c["state"], epoch(c["tip"] + 1)
        if signs and k["run"] and s.r.keeps("the epoch is noted before the first vote"):
            c["journal"].setdefault(e, [])
        s.counters()
        seat = signs and k["run"] and (s.name, public(k["run"])) in st["K"]
        s.mem.update(engine=dict(e=e, K=st["K"], dom=st["dom"], origin=head(c["final"][max(e * L - 1, 0)]), view=max([1] + [x[0] for x in c["journal"].get(e, ())]), seen=0),
                     key=k["run"] if seat else None, waited=0)
        s.duties()

    def place(s):
        need(s.mem["engine"] and s.mem["key"], "no engine or no key")
        return s.mem["engine"]["K"].index((s.name, public(s.mem["key"])))

    def signs(s, body): return sign(s.mem["key"], s.r.message(s.mem["engine"]["dom"], s.place(), body))
    def send_attestation(s, h, own): own and s.out.append(("attest", height(h), digest(h), *own))

    def cast(s, kind, v, pv=0, p=b""):
        """The record of votes: no two conflicting votes in a view."""
        i, g = s.place(), s.mem["engine"]
        record = s.chain["journal"].setdefault(g["e"], [])
        need(not any(x[0] == v and (x[1] == kind != 1 and x[2:] != (pv, p) or {x[1], kind} == {1, 2}) for x in record), "a conflicting vote is on record")
        record.append((v, kind, pv, p))
        return i, s.signs(vote(kind, g["e"], v, pv, p))

    def certified(s, kind, v, pv, p, lst):
        g = s.mem["engine"]
        ok = s.r.check(g["K"], g["dom"], vote(kind, g["e"], v, pv, p), quorum(g["K"]), lst)
        g["seen"] = max(g["seen"], v) if ok and kind != 1 else g["seen"]
        return ok

    def above(s, line):
        """The state and header after the blocks of line, which must run through the newest final block."""
        c = s.chain
        st, up = c["state"], s.tip()
        for b in line:
            if b["height"] > c["tip"]:
                st, up = s.r.step(s.ids, c["R"], st, up, b), head(b)
        need(up == (head(line[-1]) if line else s.mem["engine"]["origin"]), "the parent lies below the newest final block")
        return st, up

    def grounds(s, v, pv, line, skips, shown):
        s.place()
        need(s.mem["engine"]["view"] <= v and pv < v and bool(pv) == bool(line), "the view has passed")
        need(len(skips) == v - pv - 1 and all(s.certified(1, pv + 1 + j, 0, b"", x) for j, x in enumerate(skips)), "skipped views are nullified")
        need(not pv or shown[0] in (0, 2) and s.certified(shown[0], pv, shown[1], digest(head(line[-1])), shown[2]), "the parent is notarized")
        return s.above(line)

    def tested(s, v, pv, block, st, up):
        if not (head(block) == up and last(height(up)) and pv):
            need(epoch(block["height"]) == s.mem["engine"]["e"], "the height lies in the epoch")
            s.r.step(s.ids, s.chain["R"], st, up, block)
        s.mem["engine"]["view"] = v
        return s.cast(0, v, pv, digest(head(block)))

    @step
    def propose(s, v, pv, line, skips, shown):
        st, up = s.grounds(v, pv, line, skips, shown)
        g, n, items = s.mem["engine"], height(up) + 1, []
        need(leader(g["K"], g["e"], v) == s.place() and g["seen"] <= pv, "not the leader, or a higher notarization was shown")
        if pv and last(height(up)):
            return line[-1], s.tested(v, pv, line[-1], st, up)[1]
        trial = copy.deepcopy(st)
        for item in s.mem["pool"].values() if n % L < L - W else ():
            try:
                need(item[0] != "change" or all(x[0] != "change" for x in items), "one change")
                s.r.apply(s.ids, trial, item)
                items.append(item)
            except Refused:
                pass
        block = dict(height=n, parent=digest(up), dom=st["dom"], items=tuple(items), next=s.r.next_committee(st, g["e"], s.chain["R"]) if last(n) else None, payload=(s.name, v))
        return block, s.tested(v, pv, block, st, up)[1]

    @step
    def notarize(s, v, pv, block, line, skips, shown, lead):
        st, up = s.grounds(v, pv, line, skips, shown)
        g = s.mem["engine"]
        j = leader(g["K"], g["e"], v)
        need(verify(g["K"][j][1], s.r.message(g["dom"], j, vote(0, g["e"], v, pv, digest(head(block)))), lead), "the leader's proposal")
        return s.tested(v, pv, block, st, up)

    @step
    def finalize(s, v, pv, p, lst):
        s.place()
        need(s.mem["engine"]["view"] <= v and s.certified(0, v, pv, p, lst), "a notarization in an open view")
        out = s.cast(2, v, pv, p)
        s.mem["engine"]["view"] = v + 1
        return out

    @step
    def nullify(s, v, before):
        """A timeout. before is a certificate of the view below, by which the node enters this one."""
        s.place()
        g = s.mem["engine"]
        need(g["view"] == v or g["view"] < v and s.certified(before[0], v - 1, *before[1:]), "not in this view")
        g["view"] = v
        return s.cast(1, v)

    @step
    def final(s, line, proof):
        """A finalization of the last block of line, with the blocks below it."""
        c, h, g = s.chain, head(line[-1]), s.mem["engine"]
        need(not c["dead"], "dead chain store")
        if height(h) <= c["tip"]:
            return height(h) in c["final"] and head(c["final"][height(h)]) != h and s.conflicting(h, proof)
        need(g and epoch(height(h)) == g["e"] and s.r.finalized(g["K"], g["dom"], h, proof), "the finalization")
        need(line[0]["height"] <= c["tip"] + 1 and all(b["parent"] == digest(head(a)) for a, b in zip(line, line[1:])), "the blocks link")
        g.update(view=max(g["view"], proof[0] + 1), seen=max(g["seen"], proof[0]))
        return all(s.on_final(b) for b in line if b["height"] > c["tip"])

    def conflicting(s, h, proof):
        """Duties 3 and 4: a conflicting finalization changes nothing. Without the first rule below, a member that waits at a turn signs from its seed
        an attestation on each header of this height whose finalization passes, though it does not take the header."""
        c, w, k = s.chain, s.chain["wait"], s.keys
        need(domain(h) in c["terms"] and s.r.finalized(c["terms"][domain(h)], domain(h), h, proof), "the finalization")
        if w and height(w["header"]) == height(h) and w["own"] and k["run"] and not s.r.keeps("one attestation a height, on the header that was taken"):
            s.send_attestation(h, (w["own"][0], sign(k["run"], s.r.message(w["dom"], w["own"][0], attest(h)))))
        if not s.r.keeps("one block a height"):
            c.update(dead=True)
            s.stop()

    def on_final(s, b):
        """OnFinal."""
        c, h, m = s.chain, head(b), s.mem
        old = c["state"]
        try:
            st = s.r.step(s.ids, c["R"], old, s.tip(), b)
        except Refused:
            c.update(dead="ask" if s.r.keeps("an empty chain store after a false branch") else False)
            return m.update(engine=None, key=None, ask=True)
        root = c["roots"][c["tip"]] and H(b"data", c["roots"][c["tip"]] + flat(b["payload"]))
        own = (s.place(), s.signs(attest(h))) if b["next"] and m["key"] else None
        if root and m["key"] and "members sign the state of the application" in s.r.options:
            s.out.append(("root", old["dom"], height(h), root, s.place(), s.signs(b"\4" + h[:8] + root)))
        c["final"][height(h)], c["roots"][height(h)] = b, root
        c.update(tip=height(h), state=st)
        if not b["next"]:
            s.engine(m["key"]) if last(height(h)) else s.duties()
            return True
        c.update(wait=dict(K=old["K"], dom=old["dom"], header=h, own=own), origin=h)
        s.counters(epoch(height(h)))
        m.update(engine=None, key=None, pool={})
        if not s.r.keeps("Settle waits for T attestations"):
            s.settle(b["next"], h, False)
        s.send_attestation(h, own)
        if s.name not in dict(b["next"]) and s.name in dict(old["K"]) and not s.r.keeps("a leaver stays until it has passed"):
            s.stop()
        elif not s.r.keeps("strict entry"):
            s.passed(None)
        else:
            s.gathered()
        return True

    @step
    def on_attest(s, sender, n, d, i, sig):
        s.mem["atts"][sender, n, d] = i, sig
        s.gathered()

    def gathered(s):
        w = s.chain["wait"]
        if w and not s.chain["dead"]:
            h, K = w["header"], w["K"]
            got = [x for (_, n, d), x in s.mem["atts"].items() if (n, d) == (height(h), digest(h))] + [w["own"]] * bool(w["own"])
            lst = assemble(K, quorum(K), {i: sig for i, sig in got if i < len(K) and verify(K[i][1], s.r.message(w["dom"], i, attest(h)), sig)})
            lst and s.passed(lst)

    def passed(s, lst):
        """Pass."""
        c = s.chain
        h, K = c["wait"]["header"], c["state"]["K"]
        c["turns"][height(h)], c["terms"][c["state"]["dom"]] = (h, lst, K), K
        c.update(wait=None)
        s.engine(s.settle(K, h, True))

    @step
    def on_turn(s, h, lst, K, block):
        """OnTurn, and the answer for which a node asks after step 1 of OnFinal has refused."""
        c = s.chain
        old = c["wait"] or c["state"]
        need(domain(h) == old["dom"] and (s.mem["ask"] or not c["dead"]), "another domain")
        need(s.r.check(old["K"], old["dom"], attest(h), quorum(old["K"]), lst) and names(h) == D(K) and head(block) == h, "T attestations on the turn")
        if c["wait"] and h == c["wait"]["header"]:
            return s.passed(lst)
        if not s.mem["ask"] and not c["wait"] and c["tip"] < height(h):
            return "ask"
        if s.r.keeps("an empty chain store after a false branch"):
            s.settle(K, h, False)
            c.update(dead=True)
            return s.stop()
        s.mem["ask"] = False
        s.stand_on(block, c["roots"][c["tip"]])
        s.engine(s.settle(K, h, True))

    def duties(s):
        c, k, m = s.chain, s.keys, s.mem
        st = c["state"]
        due = st["change"] or c["R"] and epoch(c["tip"] + 1) + 1 >= st["first"] + c["R"]
        by = m["key"] if s.r.keeps("a post is signed by the vote key") else s.name in dict(st["K"]) and s.identity
        i = by and list(dict(st["K"])).index(s.name)
        foreign = by and i in set(st["posts"]) - st["empty"] and st["posts"][i] != (k["next"] and public(k["next"])) and not s.r.keeps("the first post stands")
        due = due or foreign      # Under the option a member answers a foreign post at once.
        if by and (i not in st["posts"] or foreign) and (due or not s.r.keeps("the next key is drawn late")):
            seed = k["next"] if k["drawn"] == st["dom"] else s.r.fresh()
            text = s.r.message(st["dom"], i, b"\5" + public(seed))
            post = "item", st["dom"], ("post", i, public(seed), sign(by, text), sign(seed, text) if "a posted key signs its post" in s.r.options else None)
            acts = [lambda: k.update(next=seed, drawn=st["dom"]), lambda: due and s.out.append(post)]
            acts[not s.r.keeps("the secret is stored before the post leaves")]()
            s.point("post")
            acts[s.r.keeps("the secret is stored before the post leaves")]()
        mine = k["offer"] and (s.name, public(k["offer"]))
        if st["change"] and mine in st["change"][1] and st["change"][1].index(mine) not in st["marks"]:
            j = st["change"][1].index(mine)
            k.update(marked=True)
            s.out.append(("item", st["dom"], ("ready", j, sign(k["offer"], s.r.message(st["dom"], j, b"\7" + change_digest(*st["change"]))))))

    @step
    def on_item(s, sender, scope, item):
        st = s.chain["state"]
        need(scope == st["dom"] and not s.chain["wait"], "another scope")
        s.r.apply(s.ids, copy.deepcopy(st), item)
        need(item[0] == "change" or sender == (st["K"] if item[0] == "post" else st["change"][1])[item[1]][0], "only from its signer")
        s.mem["pool"].setdefault(item[:3] if item[0] != "ready" else (item[:2], st["change"][0]), item)

    @step
    def approve(s, number, entries, words):
        """Approve, with the tests of the operator: admitted names, and a word from each party that is listed with a key. A misled operator makes neither."""
        c = s.chain
        st = c["state"]
        need(not c["wait"], "waits for Pass")
        s.place()
        s.r.admits(st, number, entries)
        need(number <= c["tip"] + 1 or not s.r.keeps("the bound on the number"), "the bound on the number")
        need(not any(pk == key and n != name for n, pk in entries for name, key in st["K"]), "a running key under another name")
        need(dict(entries).get(s.name) in (None, s.keys["offer"] and public(s.keys["offer"])), "the own entry")
        need(s.misled or all(n in s.admits or n in dict(st["K"]) for n, _ in entries), "operator: admitted names")
        need(s.misled or all(n in words and verify(s.ids[n], ident(n) + pk + st["dom"], words[n], b"confirm") for n, pk in entries if pk), "operator: the named party confirms")
        return s.place(), s.signs(b"\6" + change_digest(number, entries))

    @step
    def tick(s):
        """The fixed interval: counters, repeats of items and of the attestation."""
        c, k, m = s.chain, s.keys, s.mem
        if c["dead"]:
            return
        if k["run"]:
            s.counters()
        m["waited"] += bool(k["next"])
        if m["waited"] > 8 and not s.r.keeps("no erasure on a timer"):
            k.update(run=None)
            m.update(key=None)
        s.send_attestation(c["wait"]["header"], c["wait"]["own"]) if c["wait"] else s.duties()


ALL = "each place whose key the adversary knows"


class World:
    """The network and the adversary. bad holds the names of corrupt members, which are seeds in the adversary's hands."""

    def __init__(w, r, n=4, bad=(), R=1, first=None, start=True):
        w.r, w.R, w.ids, w.n, w.bad, w.known, w.heads, w.st, w.sent, w.posted = r, R, {}, {}, set(), {}, {}, {}, {}, set()
        K = []
        for i in range(n):
            name = "v%02d" % i
            K.append((name, w.stranger(name) if i in bad else w.add(name).offer()))
            if first:      # a second launch on the first keys of another one
                w.n[name].keys.update(offer=first[i])
                K[-1] = name, public(first[i])
        w.genesis = dict(height=0, parent=NONE, dom=NONE, items=(), next=tuple(K), payload=(r.fresh(), L, R, W))
        w.z = head(w.genesis)
        w.heads[digest(w.z)], w.st[digest(w.z)] = w.z, r.opened(w.z, w.genesis["next"])
        w.main = Side(w, [w.genesis])
        for x in w.n.values() if start else ():
            x.start(w.genesis)

    def add(w, name):
        w.n[name] = Node(w.r, w.ids, name)
        return w.n[name]

    def learn(w, seed):
        w.known[public(seed)] = seed
        return public(seed)

    def draw(w): return w.learn(w.r.fresh())

    def stranger(w, name):
        """A corrupt party with an identity key and a vote key."""
        w.bad.add(name)
        w.ids[name] = w.draw()
        return w.draw()

    def forge(w, pk, m, ctx=b""): return sign(w.known[pk], m, ctx) if pk in w.known else None
    def seeds(w, keys): return [x for slot in ("run", "next", "offer") for x in [keys.get(slot)] if x] + list(keys.get("kept", ()))

    def read(w, x, identity=False):
        """A read of a node's key store, or of an image of it, and of the identity key in a break-in."""
        for seed in w.seeds(x["keys"] if isinstance(x, dict) else x.keys) + ([x.identity] if identity else []):
            w.learn(seed)

    def leak(w, name, slot="run"):
        """One key of a node leaks, or the old keys that it has kept, or its identity key."""
        x = w.n[name]
        for seed in x.keys["kept"] if slot == "kept" else [x.identity if slot == "identity" else x.keys[slot]]:
            w.learn(seed)

    def honest(w): return [n for n, x in w.n.items() if x.up]
    def client(w, a=None): return Client(w.r, "client", w.z, w.genesis["next"], a)
    def admit(w, *who): [x.admits.update(who) for x in w.n.values()]
    def submit(w, item): item and w.n[w.honest()[0]].out.append(("item", w.main.dom, item))

    def send(w, sender, msg):
        """A message of the adversary. An item needs the identity key of its sender, and anyone may hand on an attestation."""
        assert msg[0] == "attest" or w.ids[sender] in w.known
        w.sent[sender, msg] = set()

    def note(w, b):
        """Headers and states of blocks are public."""
        h = head(b)
        w.heads[digest(h)] = h
        try:
            w.st[digest(h)] = w.st.get(digest(h)) or w.r.step(w.ids, w.R, w.st[b["parent"]], w.heads[b["parent"]], b)
        except (Refused, KeyError):
            pass
        return b

    def block(w, up, items=(), payload="x", fill=False):
        """A block of the adversary on up. With fill it takes those items that pass."""
        st, n, out = w.st[digest(head(up))], up["height"] + 1, []
        trial = copy.deepcopy(st)
        for item in items if n % L < L - W else ():
            try:
                if fill:
                    need(item[0] != "change" or all(x[0] != "change" for x in out), "one change")
                    w.r.apply(w.ids, trial, item)
                out.append(item)
            except Refused:
                pass
        return w.note(dict(height=n, parent=digest(head(up)), dom=st["dom"], items=tuple(out), next=w.r.next_committee(st, epoch(n), w.R) if last(n) else None, payload=payload))

    def post(w, side, name, pk=None, by=None):
        """A post of the adversary at the place of name, signed under the vote key of that place or under the key by."""
        i, pk = [n for n, _ in side.K].index(name), pk or w.draw()
        m = w.r.message(side.dom, i, b"\5" + pk)
        signer = by or (side.K[i][1] if w.r.keeps("a post is signed by the vote key") else w.ids[name])
        return "post", i, pk, w.forge(signer, m) or bytes(SIG), (w.forge(pk, m) or bytes(SIG)) if "a posted key signs its post" in w.r.options else None

    def change(w, side, number, entries, who=None, help=None):
        """Words of the named parties, approvals, and the item. It gives None if fewer than T members approve."""
        entries = tuple(sorted(entries))
        offers = {n: x.keys["offer"] and public(x.keys["offer"]) for n, x in w.n.items()}
        words = {n: w.n[n].confirm(side.dom) if offers.get(n) == pk else w.forge(w.ids[n], ident(n) + pk + side.dom, b"confirm") or bytes(SIG) for n, pk in entries if pk}
        lst = side.gather(b"\6" + change_digest(number, entries), who, lambda x: x.approve(number, entries, words), help)
        return lst and ("change", number, entries, lst)

    def mark(w, side, item, name):
        j = [n for n, _ in item[2]].index(name)
        return "ready", j, w.forge(item[2][j][1], w.r.message(side.dom, j, b"\7" + change_digest(*item[1:3])))

    def deliver(w, who, help, barred):
        """All messages among who and from help arrive, but for barred items, which reach their sender alone."""
        more = True
        while more:
            for n, x in w.n.items():
                while x.out:
                    w.sent[n, x.out.pop(0)] = set()
            more = False
            for (sender, msg), done in list(w.sent.items()):
                for n in who if msg[0] != "root" and (sender in who or sender in help) else ():
                    if n not in done and (n == sender or msg[0] != "item" or not barred(msg[2])):
                        done.add(n)
                        more = True
                        (w.n[n].on_item if msg[0] == "item" else w.n[n].on_attest)(sender, *msg[1:])

    def rival(w, K, dom, up, a=None, also=()):
        """A turn of the adversary's own on the header up, to keys that it draws, attested under all keys that it knows. It gives header, list and committee."""
        new = tuple(("x%d" % i, w.draw()) for i in range(4))
        h = head(dict(height=height(up) + 1, parent=digest(up), dom=dom, items=(), next=new, payload="rival"))
        w.heads[digest(h)] = h
        return h, w.signed(K, dom, attest(h), a or quorum(K), also), new

    def signed(w, K, dom, body, count, also=()):
        """A list from the votes in also and the keys that the adversary knows, with as many signatures as it has if these are too few."""
        got = dict(also)
        got.update({i: w.forge(pk, w.r.message(dom, i, body)) for i, (_, pk) in enumerate(K) if pk in w.known})
        return assemble(K, min(count, len(got)), got)

    # Judges. They read all state, and no rule.
    def above(w, x, y):
        while x and height(x) > height(y):
            x = w.heads.get(parent(x))
        return x == y

    def forked(w, *held): return any(not w.above(x, y) and not w.above(y, x) for a in held for x in a for b in held for y in b)
    def taken(w, name): return [head(b) for b in w.n[name].chain["final"].values()]
    def exposed(w, K): return sum(pk in w.known for _, pk in K)

    def held(w, K):
        """The places of K whose seed is left anywhere: in a key store, a backup or the adversary's hands."""
        left = set(w.known) | {public(s) for x in w.n.values() for k in [x.keys] + [b["keys"] for b in x.backups] for s in w.seeds(k)}
        return sum(pk in left for _, pk in K)


class Side:
    """One branch as the network runs it: final blocks, the certificates of the running epoch, and a log for nodes that catch up."""

    def __init__(s, w, path):
        s.w, s.path, s.log, s.turns = w, list(path), [], []
        s.open()

    def open(s):
        st = s.w.st[digest(head(s.path[-1]))]
        s.K, s.dom, s.e, s.v, s.pv, s.line, s.skips, s.shown, s.before = st["K"], st["dom"], epoch(s.path[-1]["height"] + 1), 1, 0, [], [], None, None

    def fork(s):
        t = copy.copy(s)
        t.path, t.log, t.turns, t.line, t.skips = list(s.path), list(s.log), list(s.turns), list(s.line), list(s.skips)
        return t

    def top(s): return head(s.path[-1])
    def lead(s): return s.K[leader(s.K, s.e, s.v)][0]
    def place(s, name): return [n for n, _ in s.K].index(name)

    def votes(s, body, who, ask, help):
        w = s.w
        got = dict(x for n in (w.honest() if who is None else who) for x in [ask(w.n[n])] if x)
        for i, (n, pk) in enumerate(s.K):
            if pk in w.known and (help is ALL or n in (w.bad if help is None else help)):
                got[i] = w.forge(pk, w.r.message(s.dom, i, body))
        return {i: x for i, x in got.items() if verify(s.K[i][1], w.r.message(s.dom, i, body), x)}

    def gather(s, body, who, ask, help): return assemble(s.K, quorum(s.K), s.votes(body, who, ask, help))

    def propose(s, who, help=None, items=None, payload="x", barred=lambda x: False):
        """The leader's block and vote. The adversary leads where it knows the key and helps or is given items."""
        w, (name, pk) = s.w, s.K[leader(s.K, s.e, s.v)]
        up = s.line[-1] if s.line else s.path[-1]
        if pk in w.known and (items is not None or help is ALL or name in (w.bad if help is None else help)):
            heard = [m[2] for _, m in w.sent if m[0] == "item" and m[1] == s.dom and not barred(m[2])]
            b = up if s.line and last(up["height"]) else w.block(up, heard if items is None else items, (payload, s.v), items is None)
            return b, w.forge(pk, w.r.message(s.dom, s.place(name), vote(0, s.e, s.v, s.pv, digest(head(b)))))
        got = name in who and w.n[name].propose(s.v, s.pv, s.line, s.skips, s.shown)
        return got and (w.note(got[0]), got[1])

    def notarize(s, got, who, help=None):
        b, lead = got
        out = s.votes(vote(0, s.e, s.v, s.pv, digest(head(b))), [n for n in who if n != s.lead() or s.K[s.place(n)][1] in s.w.known],
                      lambda x: x.notarize(s.v, s.pv, b, s.line, s.skips, s.shown, lead), help)
        return assemble(s.K, quorum(s.K), {**out, s.place(s.lead()): lead})

    def finalize(s, b, lst, who, help=None):
        p = digest(head(b))
        return s.votes(vote(2, s.e, s.v, s.pv, p), who, lambda x: x.finalize(s.v, s.pv, p, lst), help)

    def nullify(s, who, help=None): return s.gather(vote(1, s.e, s.v), who, lambda x: x.nullify(s.v, s.before), help)

    def skip(s, lst):
        s.skips.append(lst)
        s.before, s.v = (1, 0, b"", lst), s.v + 1

    def adopt(s, b, kind, lst):
        """The next view builds on b."""
        s.line += [b] * (not s.line or s.line[-1] != b)
        s.shown, s.before, s.skips = (kind, s.pv, lst), (kind, s.pv, digest(head(b)), lst), []
        s.pv, s.v = s.v, s.v + 1

    def commit(s, b, lst, take, help=None, passers=None):
        """b is final. The nodes of take are shown this, and at a turn their attestations and those of help reach them, or the passers alone."""
        w, proof, h = s.w, (s.v, s.pv, lst), head(b)
        s.adopt(b, 2, lst)
        s.path += [x for x in s.line if x["height"] > s.path[-1]["height"]]
        s.log.append((list(s.line), proof))
        for n in take:
            w.n[n].final(s.line, proof)
        if b["next"]:
            help = w.bad if help is None else help
            for i, sig in s.votes(attest(h), [], None, help).items():
                w.send(s.K[i][0], ("attest", height(h), digest(h), i, sig))
            w.deliver(take if passers is None else passers, [*take, *(dict(s.K) if help is ALL else help)], lambda x: True)
            s.turns.append((h, s.attestations(h), b["next"], b, proof))
        if last(height(h)):
            s.open()
        return proof

    def attestations(s, h):
        """The list that the network can form from the attestations that have left."""
        got = {m[3]: m[4] for _, m in s.w.sent if m[0] == "attest" and m[2] == digest(h) and verify(s.K[m[3]][1], s.w.r.message(s.dom, m[3], attest(h)), m[4])}
        return assemble(s.K, quorum(s.K), got)

    def view(s, who=None, help=None, barred=lambda x: False, passers=None, items=None, posts=True):
        """One view in which all messages among who arrive in time, but for barred items and the proposals that hold them. It tells whether a block became final."""
        w = s.w
        who, helpers = w.honest() if who is None else who, w.bad if help is None else help
        st = w.st[digest(s.top())]
        for n, pk in s.K if posts and (st["change"] or w.R and s.e + 1 >= st["first"] + w.R) else ():
            if n in helpers and pk in w.known and (s.dom, s.e, n) not in w.posted:
                w.posted.add((s.dom, s.e, n))
                w.send(n, ("item", s.dom, w.post(s, n)))
        w.deliver(who, helpers, barred)
        got = s.propose(who, help, items, barred=barred)
        lst = got and not any(map(barred, got[0]["items"])) and s.notarize(got, who, help)
        done = lst and assemble(s.K, quorum(s.K), s.finalize(got[0], lst, who, help))
        if done:
            s.commit(got[0], done, who, help, passers)
        elif lst:
            s.adopt(got[0], 0, lst)
        elif nul := s.nullify(who, help):
            s.skip(nul)
        for n in who:
            w.n[n].tick()
        return bool(done)

    def run(s, views, until=lambda: False, **how):
        """Up to this many views. It gives the number of views with a final block."""
        done = 0
        for _ in range(views):
            if until():
                break
            done += s.view(**how)
        return done

    def to_height(s, n, **how): return s.run(6 * len(s.K), lambda: s.path[-1]["height"] >= n, **how) >= 0 and s.path[-1]["height"] == n

    def to_turn(s, epochs=2, **how):
        """True if a turn is final before this many epochs have ended."""
        n, end = len(s.turns), (s.e + epochs) * L - 1
        s.run(6 * len(s.K) * epochs, lambda: len(s.turns) > n or s.path[-1]["height"] >= end, **how)
        return len(s.turns) > n

    def to_leader(s, name, who, help=None):
        """The network holds proposals back until name leads."""
        while s.lead() != name:
            s.skip(s.nullify(who, help))

    def stray(s, voters, early, late, help=None, items=None, adopt=False):
        """A block is notarized by voters, early members vote to finalize it, and late ones time out and nullify the view. It gives the block, view, parent view, the votes to finalize, the nullification and the notarization."""
        got = s.propose(voters, help, items, "stray")
        lst = s.notarize(got, voters, help)
        out = got[0], s.v, s.pv, s.finalize(got[0], lst, early, ()), s.nullify(late, help), lst
        s.adopt(got[0], 0, lst) if adopt else s.skip(out[4])
        return out

    def complete(s, K, dom, stray):
        """The finalization of a skipped block, from the old votes and the keys that the adversary knows now."""
        b, v, pv, old = stray[:4]
        return v, pv, s.w.signed(K, dom, vote(2, epoch(b["height"]), v, pv, digest(head(b))), quorum(K), old)

    def both(s, left, right):
        """The known keys lead and vote on both sides of a split network. It gives block, finalization and members of each side on which one forms."""
        if not s.w.exposed(s.K):
            return []
        while s.K[s.place(s.lead())][1] not in s.w.known:
            s.skip(s.nullify(left + right, ALL))
        out = []
        for who, tag in ((left, "left"), (right, "right")):
            got = s.propose([], ALL, (), tag)
            lst = s.notarize(got, who, ALL)
            fin = lst and assemble(s.K, quorum(s.K), s.finalize(got[0], lst, who, ALL))
            out += [(got[0], (s.v, s.pv, fin), who)] * bool(fin)
        return out

    def walked(s, client, upto=None):
        for h, lst, K, _, _ in s.turns[:upto]:
            client.turn(h, lst, K)
        return client

    def halves(s):
        good = [n for n, pk in s.K if n in s.w.honest() and pk not in s.w.known]
        return good[:len(good) // 2], good[len(good) // 2:]

    def two_clients(s, *sides):
        """The network splits the running members whose keys the adversary lacks into halves, or into the given sides. True if two clients on this branch then take rival blocks from both()."""
        took = []
        for b, proof, _ in s.both(*(sides or s.halves())):
            c = s.walked(s.w.client())
            c.take(head(b), proof)
            took.append(c.took)
        return s.w.forked(*took)

    def stopped(s, rounds=5, **how):
        """True if no block becomes final in five rounds of leaders on timely links."""
        return s.run(rounds * len(s.K), **how) == 0

    def sync(s, name):
        """A node fetches all final blocks and turns."""
        for line, proof in s.log:
            s.w.n[name].final(line, proof)
            for h, lst, K, b, _ in s.turns:
                if b == line[-1] and lst:
                    s.w.n[name].on_turn(h, lst, K, b)


def posts_of(*at): return lambda item: item[0] == "post" and (not at or item[1] in at)
def old_turn(w):
    """All keys that the adversary knows attest a rival of the first turn. True if a client at genesis takes it."""
    return bool(w.client().turn(*w.rival(w.genesis["next"], w.main.turns[0][3]["dom"], w.heads[parent(w.main.turns[0][0])])))


def misled(r, read=True):
    """Seven members, of which v05 and v06 are corrupt. A change puts w07 in the place of v03. Blocks at heights 6 and 7, the upper one a turn that carries the old key of v04, are notarized and skipped,
    and v00 and v01 vote to finalize the turn. The true turn lists the key that v04 posted. v00 to v02 pass it and erase, v03 is down and v04 lags at height 5. Then the disk of v03 is read.
    It gives the world, the blocks up to the skipped turn, and their finalization from two old votes, two corrupt keys and the late key."""
    w = World(r, 7, (5, 6), R=0)
    s, x, K = w.main, w.add("w07"), w.genesis["next"]
    w.admit("w07")
    w.submit(w.change(s, 1, [(n, None) for n, _ in K if n != "v03"] + [("w07", x.offer())]))
    x.start(w.genesis)
    s.to_height(3, barred=lambda item: item[0] == "ready" or posts_of(4)(item))
    s.to_height(5, barred=posts_of(4))
    s.to_leader("v05", list(w.n)[:5])
    t = s.fork()
    low = t.stray(["v00", "v01", "v02"], [], ["v02", "v03", "v04"], items=(), adopt=True)
    high = t.stray(["v00", "v01", "v03"], ["v00", "v01"], ["v02", "v03", "v04"], items=())
    s.skip(low[4])
    s.skip(high[4])
    w.n["v03"].stop()
    s.to_leader("v05", ["v00", "v01", "v02"])
    assert s.to_turn(who=["v00", "v01", "v02", "w07"]) and s.turns[0][1] and high[0]["next"]
    read and w.read(w.n["v03"])
    return w, s.path[4:6] + [low[0], high[0]], s.complete(K, high[0]["dom"], high)


def attest_with_known_keys(w, K, h, to):
    """It gives the number of members with a valid attestation on h."""
    for i, (n, pk) in enumerate(K):
        if pk in w.known:
            w.send(n, ("attest", height(h), digest(h), i, w.forge(pk, w.r.message(domain(h), i, attest(h)))))
    w.deliver(to, [n for n, pk in K if pk in w.known], lambda x: True)
    return len({m[3] for _, m in w.sent if m[0] == "attest" and m[2] == digest(h) and verify(K[m[3]][1], w.r.message(domain(h), m[3], attest(h)), m[4])})


def table(rows):
    """Each row is (place, words, rules, play) or with (setting, options) after it. A play takes Rules and gives the gain, true or false, and its figures.
    If rules is a list of names, the play runs with them kept and dropped. If it is a text, it names an event that the rules do not stop, and the play runs without and with it.
    setting holds rules that both runs drop, and options name a variant or a circumstance of both runs. A row passes if the first run gains nothing and the second gains, or for words that begin with "no gain" if neither does."""
    good = True
    for k, (place, words, rules, play, *more) in enumerate(rows):
        setting, options = (more + [(), ()])[:2] if more else ((), ())
        event = isinstance(rules, str)
        kept, gone = Rules(setting, k, options), Rules([*setting, *(() if event else rules)], k, options)
        a, b = (play(kept, False), play(gone, True)) if event else (play(kept), play(gone))
        ok = not a[0] and bool(b[0]) != words.startswith("no gain") and set(gone.drop) <= gone.met
        good &= ok
        why = sorted({x for _, _, x in kept.refused} - {x for _, _, x in gone.refused})
        print("%s %s: %s" % ("ok  " if ok else "FAIL", place, words))
        print("       %s: %s%s" % ("event" if event else "dropped", rules if event else "; ".join(rules), "".join(" [in both runs, %s]" % x for x in [*("no rule: " + y for y in setting), *options])))
        print("       %s: %s, %s%s" % ("without it" if event else "kept      ", "yes" if a[0] else "no", a[1], "; refusals in this run alone: " + ", ".join(why) if why else ""))
        print("       %s: %s, %s" % ("with it   " if event else "dropped   ", "yes" if b[0] else "no", b[1]))
    print("all rows pass" if good else "FAIL: a row does not pass")
