"""Parties for adaptive_tools_inputs.py: the steps of Tables A and B of proofs/adaptive-tools.md, on the three small designs that use the tools."""
from _inputs_kit import H, Net, Party, Refused, flow, step, wire

P = 17592186044399  # a prime of 44 bits, 3 modulo 4
OWN, DEALERS = ("own", "spare"), (3, 4, 5)  # names of a party's own items; the parties that deal a nonce within a session
DIM, WIDE, T = 8, 1 << 20, 3  # the key has 8 values in [-2, 2], a nonce 8 values in [-WIDE, WIDE]


def num(count, *a):
    x = flow(16 * count, *a)
    return [int.from_bytes(x[16 * i:16 * i + 16], "little") % P for i in range(count)]


def add(x, y, t=1): return [(a + t * b) % P for a, b in zip(x, y, strict=True)]
def ev(c, x): return sum(a * pow(x, i, P) for i, a in enumerate(c)) % P


def weight(S, i, at=0):
    w = 1
    for j in set(S) - {i}:
        w = w * (at - j) * pow(i - j, -1, P) % P
    return w


def point(i): return i and num(1, "point", i)[0]  # the public points of the signers, with 0 for the key
def lam(S, i, at=0): return weight([point(j) for j in S], point(i), point(at))


class Tools(Net):
    """The KEM is ideal for honest keys. It also has open keys, whose ciphertext is the key and whose secret is public."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.sent, n.took, n.coins, n.first, n.fallen, n.own = {}, [], [], None, set(), {}

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def kem_key(n, seed):
        dk = n.F(seed, "dk")
        n.sks[flow(32, "kem", dk)] = dk
        return dk, flow(32, "kem", dk)

    def encaps(n, ek, coins): return (ek, flow(32, "open", ek)) if ek[:4] == b"OPEN" else super().encaps(ek, coins)
    def decaps(n, dk, ct): return flow(32, "open", ct) if ct[:4] == b"OPEN" else super().decaps(dk, ct)
    def some(n, **f): return tuple(v if n.on(k.replace("_", " ")) else None for k, v in f.items())

    # The strings below are public code, so plays form them too.
    def on_ct(n, ct, a, b, ses): return ("ciphertext", ct, a) + n.some(receiver_in_signature=b, session_in_signature=ses)
    def label(n, a, b, ses, st): return n.some(sender_in_label=a, receiver_in_label=b, session_in_label=ses, step_in_label=st)
    def drawn(n, a, b, ses, what, alone=False):
        """The label of a seed. A mask of one holder names this holder first, and an edge names the pair."""
        first = alone and n.on("the holder that masks")
        pair = (a, b) if first else (min(a, b), max(a, b))
        return (pair if n.on("holders in seed label") else (a if first else None, None)) + n.some(session_in_seed_label=ses) + (what,)

    def pad(n, key, label, size): return num(size, n.some(word_of_kind="pad"), key, label)
    def mask(n, key, label, size): return num(size, n.some(word_of_kind="seed"), key, label)
    def ring(n, key, a, b, ses, c): return num(2, "ring", key, n.drawn(a, b, ses, c))  # an edge for hide(), under a word of its own and with the request in the label
    def tag(n, key, label, ct): return flow(16, "tag", key, label, n.some(tag_on_ciphertext=ct))
    def seal(n, key, label, x): return (lambda ct: dict(ct=ct, tag=n.tag(key, label, ct)))(add(x, n.pad(key, label, len(x))))
    def bind(n, who, ses, salt, x): return flow(32, "commitment", n.some(committer_in_id=who), ses, salt, x)
    def challenge(n, mu, w): return 1 + H(mu, w)[0] % 16

    def joined(n, a, b, mine, theirs):
        """The pair key of a with b, from the secret that a sent and the secret that it got."""
        both = (mine, theirs) if a < b else (theirs, mine)
        return flow(32, "pair", n.some(names_in_pair_key=(min(a, b), max(a, b))), both if n.on("both secrets") else both[1])

    def view(n, ses, S, st, mu, w, item=None):
        mu = mu if st == "z" or n.on("message at the first sum") else None
        return n.some(session_in_edge=ses, set_in_edge=tuple(S), step_in_edge=st, digest_in_edge=H(mu, w), item_in_edge=None if item in OWN else item)

    def piece(n, key, G, i, ses, S):
        """What the seed of the set G adds to the point of party i, for a nonce that all five share."""
        r, f = num(DIM, "nonce", key, G, ses, n.some(set_in_seed_label=tuple(S))), lam([0] + [j for j in range(1, 6) if j not in G], 0, i)
        return [(x % (2 * WIDE + 1) - WIDE) * f % P for x in r]

    def edge(n, key, i, j, label):
        r = num(DIM, "edge", key, n.some(pair_in_edge=(min(i, j), max(i, j))), label)
        r = r if n.on("width of an edge") else [x % (1 << 24) for x in r]
        return r if i < j else [-x % P for x in r]


class Node(Party):
    """Table A. The design sends t + c s, where t and s are lasting secrets for each receiver and the request names c."""

    def __init__(s, net, name, corrupt=False, form="signed"):
        super().__init__(net, name, corrupt)
        s.form, s.seed = form, s.fresh()
        (s.dk, s.ek), (s.sk, s.vk) = net.kem_key(s.seed), net.pair("sig")
        s.lasting = s.fresh()
        s.keys, s.pair, s.half, s.coins, s.nonces, s.ses = {}, {}, {}, {}, set(), {}

    def restart(s): s.nonces, s.ses = set(), {}
    def read(s): return wire([x for x in (s.seed, s.dk, s.sk, s.lasting, *s.pair.values(), *s.half.values(), *s.coins.values()) if x])

    def at(s, ses, st=""):
        if ses not in s.ses or not isinstance(st, str):
            raise Refused("no such session or step")
        return s.ses[ses]

    def key(s, j):
        if j not in s.pair:
            raise Refused("no key")
        return s.pair[j]

    @step()
    def nonce(s):
        x = s.fresh()
        s.nonces.add(x)
        return x

    @step("task", "nonces")
    def open(s, task, nonces):
        s.need(own_nonce=nonces.get(s.name) in s.nonces, parties_of_a_session=set(nonces) == set(s.keys))
        ses = H(task, nonces, s.net.some(description_in_the_name=H(s.keys)))
        if ses in s.ses:
            raise Refused("twice")
        s.nonces.discard(nonces.get(s.name))
        s.ses[ses] = dict(who=sorted(nonces), sent=set(), got=set(), bound={})
        return ses

    @step("to", "ses", "ek?")
    def encaps(s, to, ses, ek=None):
        s.at(ses)
        if to == s.name or to not in s.keys or to in s.coins or to in s.pair:
            raise Refused("receiver")
        s.need(higher_to_lower=s.form == "joined" or to < s.name)
        s.coins[to] = s.fresh()
        ct, K = s.net.encaps(s.keys[to][0] if s.keeps("keys from the record") or ek is None else ek, s.coins[to])
        if s.form == "joined":
            s.half[to] = K
            return dict(ct=ct)
        s.pair[to] = K
        return dict(ct=ct, sig=s.net.sign(s.sk, *s.net.on_ct(ct, s.name, to, ses)))

    @step("frm", "ses", "ct", "sig")
    def take_signed(s, frm, ses, ct, sig):
        s.at(ses)
        if s.form != "signed" or frm == s.name or frm not in s.keys or frm in s.pair or s.dk is None:
            raise Refused("sender")
        s.need(higher_to_lower=frm > s.name, signature=lambda: s.net.valid(s.keys[frm][1], sig, *s.net.on_ct(ct, frm, s.name, ses)))
        s.pair[frm] = s.net.decaps(s.dk, ct)
        return True

    @step("frm", "ses", "ct")
    def take_joined(s, frm, ses, ct):
        s.at(ses)
        if frm not in s.half or frm in s.pair or s.dk is None:
            raise Refused("sender")
        s.pair[frm] = s.net.joined(s.name, frm, s.half[frm], s.net.decaps(s.dk, ct))
        return True

    def secret(s, what, to): return num(2, s.lasting, what, to)
    def value(s, to, ses, c): return add(s.secret("t", to), s.secret("s", to), c)

    @step("to", "ses", "st", "c")
    def send(s, to, ses, st, c):
        r, k = s.at(ses, st), s.key(to)
        s.need(send_once=(to, st) not in r["sent"])
        r["sent"].add((to, st))
        x = s.net.sent[s.name, to, ses, st] = s.value(to, ses, c)
        return s.net.seal(k, s.net.label(s.name, to, ses, st), x)

    @step("frm", "ses", "st", "ct", "tag", "label?")
    def recv(s, frm, ses, st, ct, tag, label=None):
        r, k = s.at(ses, st), s.key(frm)
        if s.keeps("receiver forms label") or label is None:
            label = s.net.label(frm, s.name, ses, st)
        if len(ct) != 2:
            raise Refused("length")
        s.need(take_once=(frm, st) not in r["got"], tag=lambda: tag == s.net.tag(k, label, ct))
        r["got"].add((frm, st))
        r[frm, st] = add(ct, s.net.pad(k, label, 2), -1)
        s.net.took.append((frm, s.name, ses, st, r[frm, st]))
        return True

    @step("to", "ses", "st")
    def masked(s, to, ses, st):
        """The pair key also serves as a seed. It masks a value that the design opens in its next step, so both are returned here."""
        r, k, w = s.at(ses, st), s.key(to), num(2, s.fresh())
        s.need(mask_once=("mask", to, st) not in r)
        r["mask", to, st] = True
        return dict(m=add(w, s.net.mask(k, s.net.drawn(s.name, to, ses, st, True), 2)), w=w)

    @step("ses", "c")
    def hide(s, ses, c):
        """A zero sum among the parties of the session. The lower name adds an edge, and the higher name subtracts it."""
        r, v = s.at(ses), s.value(None, ses, c)
        if "hid" in r:
            raise Refused("twice")
        for j in set(r["who"]) - {s.name}:
            v = add(v, s.net.ring(s.key(j), s.name, j, ses, c), 1 if s.name < j else -1)
        r["hid"] = True
        return dict(ct=v)

    @step("ses")
    def commit(s, ses):
        r = s.at(ses)
        if "x" in r:
            raise Refused("twice")
        r["salt"], r["x"] = s.fresh() if s.keeps("fresh salt") else bytes(32), s.fresh(2)
        return s.net.bind(s.name, ses, r["salt"], r["x"])

    @step("ses", "frm", "cm")
    def take_commit(s, ses, frm, cm):
        r = s.at(ses)
        s.need(member_of_the_session=frm in r["who"] and frm != s.name, one_commitment=frm not in r["bound"])
        r["bound"][frm] = cm
        return True

    @step("ses")
    def opening(s, ses):
        r = s.at(ses)
        if "x" not in r:
            raise Refused("order")
        s.need(all_commitments_first=set(r["bound"]) >= set(r["who"]) - {s.name})
        return dict(salt=r["salt"], x=r["x"])

    @step("ses", "frm", "salt", "x")
    def check(s, ses, frm, salt, x):
        r = s.at(ses)
        if len(salt) != 32 or len(x) != 2 or frm not in r["bound"] or "coin" in r:
            raise Refused("form")
        s.need(opening=lambda: s.net.bind(frm, ses, salt, x) == r["bound"][frm])
        r["coin"] = bytes(a ^ b for a, b in zip(r["x"], x))
        s.net.coins.append(r["coin"])
        return True

    @step()
    def erase(s):
        for rule, what in (("erase keys", "pair"), ("erase secrets", "half"), ("erase coins", "coins"), ("erase the key", "dk"), ("erase the seed", "seed")):
            if s.keeps(rule):
                setattr(s, what, {} if isinstance(getattr(s, what), dict) else None)
        s.restart()
        return True


class Marked(Node):
    """A design with no nonce. The name of a session hashes its task and the description, under a stored mark."""

    marks = frozenset()

    @step("task")
    def start(s, task):
        ses = H(task, s.net.some(description_in_the_name=H(s.keys)))
        if ses in s.ses:
            raise Refused("twice")
        s.need(name_has_not_served=ses not in s.marks)
        if s.keeps("mark at the opening"):
            s.marks |= {ses}
        s.ses[ses] = dict(who=sorted(s.keys), sent=set(), got=set(), bound={})
        return ses

    def value(s, to, ses, c):
        s.marks |= {ses}
        return super().value(to, ses, c)


class Squarer(Node):
    """A masked program among 7 with f = 3. Each party deals a source and a mask of degree 2f with a hidden constant, and masked squares open before the test of degree."""

    N, F = 7, 3

    def polys(s, ses):
        r = s.at(ses)
        if "deal" not in r:
            r["deal"] = num(s.F + 1, s.fresh()), num(2 * s.F + 1, s.fresh())
        return r["deal"]

    def value(s, to, ses, c): return [ev(p, to) for p in s.polys(ses)]

    @step("ses")
    def squares(s, ses):
        r = s.at(ses)
        if "a" in r or any((j, "deal") not in r for j in r["who"] if j != s.name):
            raise Refused("order")
        pts = {j: s.value(s.name, ses, 0) if j == s.name else r[j, "deal"] for j in r["who"]}
        r["a"], m = ([sum(pow(j, k, P) * pts[j][u] for j in pts) % P for k in range(s.N - s.F)] for u in (0, 1))
        return [(x * x + y) % P for x, y in zip(r["a"], m)]

    @step("ses")
    def respond(s, ses):
        """The linear opening of a batch that has passed: the first source plus three times the share of the key. The test of degree is left out, since all deal truly in the batch that responds."""
        r = s.at(ses)
        if "a" not in r or "z" in r:
            raise Refused("order")
        r["z"] = (r["a"][0] + 3 * s.share) % P
        return r["z"]


class Signer(Node):
    """Table B. A session opens a sum w and then a sum of nonce plus challenge times share. A nonce is fresh, or an item made ahead (the party's own, or shared by a dealer among all), or it comes from the seeds of all sets of three."""

    def load(s, share, items, seeds): s.share, s.items, s.seeds, s.spent, s.marks = share, items, seeds, set(), set()

    @step("name", "S", "y", "w")
    def file(s, name, S, y, w):
        """A shared item comes from its dealer, in the order that the network picks."""
        name = name if s.corrupt or s.keeps("name of an item") else len(s.items) - len(OWN)
        if name in s.items:
            raise Refused("twice")
        s.items[name] = dict(S=S, y=y, w=w)

    def seeded(s, ses, S):
        y = [0] * DIM
        for G, k in s.seeds.items():
            y = add(y, s.net.piece(k, G, s.name, ses, S))
        return y

    def restart(s):
        super().restart()
        s.marks = set()

    @step("ses", "S", "mu", "item", "also?")
    def begin(s, ses, S, mu, item, also=None):
        """A second shared item, if the request names one, gives the nonce in place of the first."""
        r = s.at(ses)
        if "S" in r or s.name not in S:
            raise Refused("form")
        made = item not in (None, "seeds", "dealt")
        if made:
            if item not in s.items:
                raise Refused("no such item")
            s.need(unspent=item not in s.spent | s.marks, set_of_the_item=item in OWN or list(S) == s.items[item]["S"])
        if also is not None:
            if not made or {item, also} & set(OWN) or also == item or also not in s.items:
                raise Refused("no such item")
            s.need(unspent=also not in s.spent | s.marks, set_of_each_item=list(S) == s.items[also]["S"])
        s.fits(r, S)
        if made:
            (s.spent if s.keeps("mark on disk") else s.marks).update({item, also} - {None})
            r.update(y=s.items[item if also is None else also]["y"], w=s.items[item]["w"])
            item = item if also is None else (item, also)
        else:
            r.update(y=s.seeded(ses, S) if item == "seeds" else [0] * DIM if item else [(x % (2 * WIDE + 1) - WIDE) % P for x in num(DIM, s.fresh())], w=num(DIM, s.fresh()))
        r.update(S=list(S), mu=mu, item=item, shared=item not in (None,) + OWN, u=num(DIM, s.fresh()), due=set(DEALERS if item == "dealt" else ()))
        s.net.own[s.name, ses], s.net.own[s.name, ses, "u"] = r["y"], add(r["u"], r["w"], -1)
        return True

    def fits(s, r, S): s.need(distinct=len(set(S)) == len(S), size=len(S) >= T, inside=set(S) <= set(s.keys), dealer_keeps_one_set=r.get("dealt for", list(S)) == list(S))

    @step("to", "ses", "S")
    def deal(s, to, ses, S):
        """A dealer, inside S or outside it, sends a point of its part of the nonce on a channel. Its own point stays in memory, and the message to itself holds zeros."""
        r, st = s.at(ses), ("deal", tuple(S))
        if s.name not in DEALERS or to not in S or not s.corrupt and r.get("S", list(S)) != list(S):
            raise Refused("form")
        s.fits(r, S)
        s.need(send_once=(to, st) not in r["sent"])
        r["sent"].add((to, st))
        r.setdefault("dealt for", list(S))
        if "part" not in r:
            r["part"] = [[(x % (2 * WIDE + 1) - WIDE) % P] + num(T - 1, s.fresh()) for x in num(DIM, s.fresh())]
        x = [ev(c, point(to)) for c in r["part"]]
        return dict(ct=[0] * DIM, tag=b"") if to == s.name else s.net.seal(s.key(to), s.net.label(s.name, to, ses, st), x)

    @step("frm", "ses", "ct", "tag")
    def dealt(s, frm, ses, ct, tag):
        r = s.at(ses)
        if frm not in r.get("due", ()) or len(ct) != DIM:
            raise Refused("form")
        if frm == s.name:
            x = [ev(c, point(frm)) for c in r["part"]]
        else:
            k, label = s.key(frm), s.net.label(frm, s.name, ses, ("deal", tuple(r["S"])))
            s.need(tag=tag == s.net.tag(k, label, ct))
            x = add(ct, s.net.pad(k, label, DIM), -1)
        r["due"].discard(frm)
        r["y"] = s.net.own[s.name, ses] = add(r["y"], x)
        return True

    def padded(s, r, S, st, label, v):
        if r["due"]:
            raise Refused("order")
        s.need(once_for_a_step=st not in r["sent"], all_edges=all(j in s.pair for j in set(S) - {s.name}))
        r["sent"].add(st)
        for j in set(S) & set(s.pair):
            v = add(v, s.net.edge(s.pair[j], s.name, j, label))
        return v

    @step("ses")
    def w(s, ses):
        r = s.at(ses)
        if "S" not in r:
            raise Refused("order")
        return s.padded(r, r["S"], "w", s.net.view(ses, r["S"], "w", r["mu"], None, r["item"]), r["w"])

    @step("ses")
    def u(s, ses):
        """A second padded send in the round of w, so on the same digest."""
        r = s.at(ses)
        if "S" not in r:
            raise Refused("order")
        return s.padded(r, r["S"], "u", s.net.view(ses, r["S"], "u", r["mu"], None, r["item"]), r["u"])

    @step("ses", "w", "S?")
    def z(s, ses, w, S=None):
        r = s.at(ses)
        if "w" not in r["sent"] or len(w) != DIM:
            raise Refused("order")
        if s.keeps("set is kept") or S is None:
            S = r["S"]
        c, l = s.net.challenge(r["mu"], w), lam(S, s.name)
        v = [l * x % P for x in add(r["y"], s.share, c)] if r["shared"] else add(r["y"], s.share, c * l)
        return s.padded(r, S, "z", s.net.view(ses, S, "z", r["mu"], w, r["item"]), v)