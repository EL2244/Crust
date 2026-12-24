"""Signers, servers and a publisher that take messages and make the tests of Tables A to C (proofs/exact-outside.md).

Channels run on real ML-KEM-1024 and (V3) on real ML-DSA-65. Runs are those of _exact_engine.py, on real seeds, points, masks and pads. The links that carry reports are ideal.
Set-up, key generation and batches are ideal: they run on values and hand out points. The last two take the names that the servers form. An own set-up comes with its name, and a server forms that of a dealt one.
Fields of asks and labels are joined end to end, so only the tests on lengths give them one reading.
"""
import hashlib

from cryptography.hazmat.primitives.asymmetric import mldsa, mlkem

import _exact_engine as EE
from _exact_group import *
from _inputs_kit import Net, Refused, controls, plain, step, xor
from _inputs_kit import Party as Seat

EE.message_rep = lambda pk, mu: mu      # a run reads mu
RING = {r.name: r for r in (B, K, P, F, N_, W_)}
box = lambda x: Box(**{k: box(v) for k, v in x.items()}) if isinstance(x, dict) and all(isinstance(k, str) for k in x) else x
flat = lambda x: {k: flat(v) for k, v in vars(x).items()} if isinstance(x, Box) else x
distinct = lambda xs: len(set(xs)) == len(xs)
shake = lambda x, n=64: hashlib.shake_256(x).digest(n)
text = lambda word, *xs: b"yedoma-outside/" + word.encode() + b"\0" + b"".join(xs)
J = lambda word, *xs, size=64: shake(text(word, *xs), size)
tag = lambda p: H("profile", repr(plain(p)))      # picks a profile among those that a party has taken
form = lambda msg, ctx=b"": bytes([0, len(ctx)]) + ctx + msg
mu_of = lambda pk, M: shake(shake(pk) + M)
chans_of = lambda p: [c for _, c in p["servers"]]


def forms(net, rule):
    """A rule on how a value is formed. Corrupt parties form what honest ones do."""
    net.met.add(rule)
    return rule not in net.drop


def pf_of(net, p):
    out = {"group in pf": ("group", "Tp"), "servers in pf": ("servers",), "dealer in pf": ("dealer",)}
    return tag({k: v for k, v in p.items() if all(forms(net, r) or k not in ks for r, ks in out.items())})


def ask_of(net, pf, kid, G, tk, mu, md, I):
    part = lambda rule, x: x if forms(net, rule + " in the ask") else b""
    return J("ask", part("pf", pf), part("kid", kid), part("G", b"".join(G)), part("ticket", tk), part("mu", mu), part("md", md), b"" if I is None else part("I", bytes(i % 256 for i in I)))


def valid(vk, sig, m):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(vk).verify(sig, m); return True
    except Exception: return False


class Node(Seat):
    """Profiles and channels, at both ends."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.dk, s.sk = mlkem.MLKEM1024PrivateKey.from_seed_bytes(net.rng.bytes(64)), mldsa.MLDSA65PrivateKey.from_seed_bytes(net.rng.bytes(32))
        s.ek, s.vk, s.engine = s.dk.public_key().public_bytes_raw(), s.sk.public_key().public_bytes_raw(), net.rng.bytes(1568)
        s.profiles, s.chans, s.work = {}, {}, {}

    def me(s, p): return s.vk if "V3" in p["variants"] else s.ek

    @step("profile")
    def profile(s, profile):
        p, servers = profile, [k for x in profile["servers"] for k in x]
        s.need(a_key_once_on_the_list=distinct(p["group"]), keys_of_servers_apart=distinct(servers) and not set(servers) & set(p["group"]),
               own_place=s.me(p) in (chans_of(p) if s.server else p["group"]), threshold_from_1=p["Tp"] >= 1, threshold_within_the_list=p["Tp"] <= len(p["group"]), r_from_1=p["r"] >= 1)
        s.need(not_V2_with_V3=not {"V2", "V3"} <= set(p["variants"]))
        if s.server and not (2 * p["f"] < p["T"] <= p["M"] <= len(p["servers"]) and (p["T"] > 3 * p["f"] or not p["flat"])): raise Refused("sizes")
        if s.server: s.need(T_approvers=p["approvers"] == p["T"])
        s.profiles[tag(p)] = p
        return True

    def slot(s, peer, p=None):
        """The name under which a channel is filed."""
        if s.server or s.corrupt or s.keeps("a channel is filed under its own key"): return peer
        return next((e for q in ([p] if p else s.profiles.values()) for e, c in q["servers"] if c == peer), peer)

    def ends(s, peer):
        ends = (peer, s.ek) if s.server else (s.ek, peer)
        return ends if forms(s.net, "roles in the name") else tuple(sorted(ends))

    @step("peer")
    def salt(s, peer):
        s.need(a_peer_from_a_profile=any(peer in (p["group"] if s.server else chans_of(p)) for p in s.profiles.values() if "V3" not in p["variants"]), not_its_own_key=peer != s.ek)
        s.work[peer] = Box(at="salt", salt=s.fresh(64))
        return s.work[peer].salt

    def turn(s, peer, at, then):
        if (w := s.work.get(peer)) is None: raise Refused("no run")
        try: s.need(steps_of_a_channel_once=w.at == at)
        except Refused: del s.work[peer]; raise
        w.at = then
        return w

    @step("peer", "salts")
    def named(s, peer, salts):
        w = s.turn(peer, "salt", "name")
        try: s.need(lengths_of_salts=[len(x) for x in salts] == [64, 64], own_salt=salts[s.ends(peer).index(s.ek)] == w.salt)
        except Refused: del s.work[peer]; raise
        w.ch = J("peer", *s.ends(peer), *salts)
        w.out, ct = s.encaps(peer, w.ch)
        return ct

    def encaps(s, peer, ch): return mlkem.MLKEM1024PublicKey.from_public_bytes(peer).encapsulate()

    @step("peer", "ct")
    def keyed(s, peer, ct):
        w = s.turn(peer, "name", "key")
        if len(ct) != 1568: del s.work[peer]; raise Refused("form")
        got = s.dk.decapsulate(ct); v, i = (got, w.out) if s.server else (w.out, got)
        if not forms(s.net, "roles in the name"): v, i = (got, w.out) if s.ek > peer else (w.out, got)
        part = lambda rule, x: x if forms(s.net, rule + " in the key") else b""
        w.chan = Box(ch=w.ch, k=J("peerkey", part("the name", w.ch), part("the secret toward the server", v), part("the secret toward the signer", i), size=32))
        return s.mac(w.chan, "joined", *s.both(s.ek, peer, "joined"))

    @step("peer", "mac")
    def joined(s, peer, mac):
        w = s.turn(peer, "key", "end"); del s.work[peer]
        s.need(the_MAC_at_the_end=mac == s.mac(w.chan, "joined", *s.both(peer, s.ek, "joined")))
        s.chans[s.slot(peer)] = w.chan
        return True

    def both(s, a, b, word): return (a, b) if forms(s.net, "ends in " + word) else ()
    def mac(s, c, word, *xs): return shake(c.k + c.ch + text(word, *xs), 32)

    def channel(s, peer, p):
        if (c := s.chans.get(s.slot(peer, p))) is None: raise Refused("no channel")
        return c


def vouch_text(net, pf, kid, pk): return pf, kid if forms(net, "kid in a vouch") else b"", pk if forms(net, "pk in a vouch") else b""


class Signer(Node):
    server = False

    def __init__(s, *a, **k):
        super().__init__(*a, **k)
        s.entries, s.words, s.bound, s.link = {}, [], {}, s.net.pair("sig")

    @step("profile", "kid", "pk", "proofs", "pf?")
    def enrol(s, profile, kid, pk, proofs, pf=None):
        if (p := s.profiles.get(profile)) is None: raise Refused("profile")
        mine = pf_of(s.net, p); pf = pf if pf and not s.keeps("pf from its own profile") else mine; body = vouch_text(s.net, pf, kid, pk)
        holds = lambda v, x: valid(v, x, text("vouch", *body, v)) if "V3" in p["variants"] else x == s.mac(s.channel(v, p), "vouch", *body, *s.both(v, s.ek, "a vouch"))
        good = [holds(v, x) for v, x in zip(chans_of(p), proofs)]; name = J("entry", mine, kid)
        s.need(lengths_of_an_entry=(len(kid), len(pk)) == (64, 1952), a_vouch=any(good), all_servers_vouch=len(good) == len(p["servers"]) and all(good), an_entry_once=name not in s.entries)
        s.entries[name] = Box(p=p, pf=mine, kid=kid, pk=pk)
        return name

    @step("entry", "context", "message")
    def consent(s, entry, context, message): s.words.append((entry, context, message))

    @step("entry", "M", "G", "tk", "I?", "mu?", "variants?")
    def approve(s, entry, M, G, tk, I=None, mu=None, variants=None):
        if (e := s.entries.get(entry)) is None or len(M) < 2: raise Refused("entry")
        p, ctx, msg = e.p, M[2:2 + M[1]], M[2 + M[1]:]; V = variants if variants is not None and not s.keeps("variants from the entry") else p["variants"]
        s.need(first_byte=M[0] == 0, length_of_the_context=len(ctx) == M[1], lengths_at_a_signer=len(G) == p["r"] and all(len(g) == 64 for g in G) and len(tk) == 32)
        if ("V1" in V) != (I is not None): raise Refused("fields")
        if I is not None: s.need(I_at_a_signer=len(I) == p["Tp"] and distinct(I) and all(0 <= i < len(p["group"]) for i in I), own_position=p["group"].index(s.me(p)) in I)
        same = lambda n: n == entry if s.keeps("a word names the entry") else s.entries[n].pk == e.pk
        words = [n for n, w in enumerate(s.words) if same(w[0]) and w[2] == msg and (w[1] == ctx or not s.keeps("a word names the context"))]
        ak = ask_of(s.net, e.pf, e.kid, G, tk, mu if mu and not s.keeps("mu is formed") else mu_of(e.pk, M), J("message", M), I)
        free = [n for n in words if s.bound.get(n, ak) == ak]
        s.need(a_word=words, a_word_serves_one_ask=free or not words)
        s.bound |= dict.fromkeys(free[:1], ak)
        out = s.sk.sign(text("yes", ak, s.vk)) if "V3" in p["variants"] else [s.mac(s.channel(v, p), "yes", ak, *s.both(s.ek, v, "an approval")) for v in chans_of(p)]
        return out

    @step("entry")
    def report(s, entry):
        if (e := s.entries.get(entry)) is None: raise Refused("entry")
        return report(s.net, s.link[0], e.pf, e.kid, e.pk)

    @step()
    def restart(s): s.work, s.bound = {}, s.bound if s.keeps("the binding is on disk") else {}


def report(net, sk, pf, kid, pk): return net.sign(sk, "report", pf if forms(net, "pf in a report") else b"", kid, pk if forms(net, "pk in a report") else b"")


class Publisher(Seat):
    @step("profile", "links")
    def set(s, profile, links):
        s.need(tests_on_the_profile_of_a_publisher=distinct([k for x in profile["servers"] for k in x] + list(profile["group"])) and 1 <= profile["Tp"] <= len(profile["group"]) == len(links)
               and profile["r"] >= 1 and not {"V2", "V3"} <= set(profile["variants"]), a_link_for_each_position=distinct(links))
        s.p, s.links = profile, links
        return True

    @step("kid", "pk", "reports")
    def publish(s, kid, pk, reports):
        pf, f = pf_of(s.net, s.p), lambda r, x: x if forms(s.net, r) else b""
        s.need(reports_from_positions_of_the_list=all(0 <= i < len(s.links) for i, _ in reports))
        good = [i for i, x in reports if -len(s.links) <= i < len(s.links) and s.net.valid(s.links[i], x, "report", f("pf in a report", pf), kid, f("pk in a report", pk))]
        s.need(a_position_reports_once=distinct(good), enough_reports=len(good) >= s.p["Tp"])
        return pk


class Server(Node):
    server = True

    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.setups, s.keys, s.approved, s.cap, s.disk, s.early = j, {}, {}, set(), 99, {}, {}
        s.making, s.batches, s.items, s.books, s.runs = {}, {}, {}, {}, {}

    def process(s):
        """A second process on the same store, with a memory of its own."""
        t = copy.copy(s); t.work, t.making, t.batches, t.items, t.books, t.runs = {}, {}, {}, {}, {}, {}
        return t

    @step()
    def restart(s):
        s.work, s.making, s.batches, s.runs, s.books = {}, {}, {}, {}, {}
        s.items = {} if s.keeps("a restart drops batches") else copy.deepcopy(s.disk)
        for (last, kind, _), x in s.items.items() if not s.keeps("a ledger opens at a pass only") else (): s.books.setdefault(last, Box(kid=x.kid, prep=x.prep, O=x.O, asks={}))

    @step("name", "origin", "holders", "N", "f", "seeds", "pairs")
    def setup(s, name, origin, holders, N, f, seeds, pairs):
        """From the ideal set-up, or from a dealer that the caller names. By (S2) the server reads the word of a dealer as the salt of the deal, and forms the name."""
        if origin is not None and forms(s.net, "the name of a dealt set up is formed"): name = H("dealt set-up", name, holders, N, f, origin)
        s.need(a_set_up_is_not_replaced=name not in s.setups)
        s.setups[name] = Box(N=N, f=f, sets=list(combinations(range(1, N + 1), f)), seeds={s.j: seeds}, pairs=pairs, origin=origin, holders=holders)
        return name

    def lists(s, setup, p): return s.setups[setup].holders == tuple(e for e, _ in p["servers"])
    def mark(s, setup):
        """What a key keeps of a set-up that it admits: the origin and a digest of the keys."""
        x = s.setups[setup]
        return x.origin, H("setup", repr(plain([x.holders, x.N, x.f, x.seeds, x.pairs])))

    @step("profile", "setup", "salts", "told?")
    def keygen(s, profile, setup, salts, told=None):
        """The caller has admitted this set-up. told is a profile in the message."""
        p = s.profiles.get(profile) or (told if told and not s.keeps("a profile that it has taken") else None)
        if p is None or setup not in s.setups: raise Refused("profile")
        s.need(the_list_of_a_set_up=s.lists(setup, p))
        name = H("name", tag(p) if forms(s.net, "the profile in the name") else b"", setup, salts); s.making[name] = p, setup, s.mark(setup)
        return name

    @step("name", "points", "pub")
    def made(s, name, points, pub):
        p, setup, mark = s.making.pop(name); kid = H("keyname", name)
        early = {x: m for x, m in s.early.pop(kid, {}).items() if s.lists(x, p) or not s.keeps("the list of a set up")}
        s.keys[kid] = Box(p=p, key=box(points), pub=box(pub), origin=None, setups={setup: mark} | early)
        return kid

    @step("profile", "setup", "dealer", "salt", "points", "pub")
    def dealt(s, profile, setup, dealer, salt, points, pub):
        """From a dealer that the caller names."""
        kid = H("dealt", salt, profile, pub["pk"], dealer)
        if profile not in s.profiles or setup not in s.setups or kid in s.keys: raise Refused("deal")
        s.need(the_list_of_a_set_up=s.lists(setup, s.profiles[profile]))
        s.keys[kid] = Box(p=s.profiles[profile], key=box(points), pub=box(pub), origin=dealer, setups={setup: s.mark(setup)})
        return kid

    @step("kid", "setup")
    def admit(s, kid, setup):
        origin = s.setups[setup].origin
        if (k := s.keys.get(kid)) is None:
            s.need(admission_for_a_stored_key=False)
            s.early.setdefault(kid, {})[setup] = s.mark(setup)
            return
        s.need(no_later_dealer=origin in (None, k.p["dealer"]), the_list_of_a_set_up=s.lists(setup, k.p))
        k.setups[setup] = s.mark(setup)

    @step("kid", "signer", "pf?", "pk?")
    def vouch(s, kid, signer, pf=None, pk=None):
        if (k := s.keys.get(kid)) is None: raise Refused("key")
        s.need(a_member_of_the_list=signer in k.p["group"], origin_of_the_key=k.origin in (None, k.p["dealer"]), origin_of_each_set_up=all(o in (None, k.p["dealer"]) for o, _ in k.setups.values()))
        return s.vouches(k.p, pf if pf and not s.keeps("pf from the key") else pf_of(s.net, k.p), kid, pk if pk and not s.keeps("pk from the key") else k.pub.pk, signer)

    def vouches(s, p, pf, kid, pk, signer):
        """For a profile outside the game an honest server vouches for any key."""
        body = vouch_text(s.net, pf, kid, pk)
        return s.sk.sign(text("vouch", *body, s.vk)) if "V3" in p["variants"] else s.mac(s.channel(signer, p), "vouch", *body, *s.both(s.ek, signer, "a vouch"))

    @step("kid", "setup", "prep", "O", "salts")
    def join(s, kid, setup, prep, O, salts):
        k = s.keys.get(kid)
        if k is None or setup not in k.setups or s.j not in prep or len(set(prep)) != k.p["M"]: raise Refused("batch")
        if (len(set(O)) != k.p["T"] or not set(O) <= set(prep)) if k.p["named"] and k.p["T"] < k.p["M"] else O: raise Refused("O")
        s.need(the_digest_of_a_set_up=k.setups[setup] == s.mark(setup))
        rid = H("name", kid, setup, prep, O, salts); s.batches[rid] = Box(kid=kid, setup=setup, prep=prep, O=O)
        return rid

    @step("rid", "last", "items")
    def passed(s, rid, last, items):
        b = s.batches.pop(rid)
        for (kind, i), x in items.items():
            x = s.items[last, kind, i] = box(x); vars(x).update(vars(b), state={"attempt": "ready", "gate": "free", "K": "bound"}[kind])
            if kind == "attempt": x.K = (last, "K", i)
            if kind == "K": x.att = (last, "attempt", i)
        s.disk |= copy.deepcopy({n: x for n, x in s.items.items() if n[0] == last})
        s.books.setdefault(last, Box(kid=b.kid, prep=b.prep, O=b.O, asks={}))

    @step("last")
    def close_batch(s, last):
        for n, x in s.items.items():
            if n[:2] == (last, "attempt") and x.state == "ready": x.state, s.items[x.K].state = "closed", "free"

    @step("last")
    def forget(s, last):
        s.need(a_ledger_outlasts_its_attempts=all(x.state == "closed" for n, x in s.items.items() if n[:2] == (last, "attempt")))
        s.books.pop(last, None)

    @step("G", "tk", "mu", "md", "I?", "sum?", "each?", "kid?", "group?", "Tp?", "variants?", "vks?")
    def take(s, G, tk, mu, md, I=None, sum=None, each=None, kid=None, group=None, Tp=None, variants=None, vks=None):
        told = lambda x, rule, own: x if x is not None and not s.keeps(rule) else own
        if kid in s.keys and not s.keeps("a ledger opens at a pass only"):
            for g in G: s.books.setdefault(g, Box(kid=kid, prep=(), O=(), asks={}))
        books = [s.books[g] for g in dict.fromkeys(G) if g in s.books]
        s.need(all_ledgers_are_held=len(books) == len(set(G)))
        if not books: raise Refused("held")
        s.need(one_kid=len({b.kid for b in books}) == 1, one_list_of_preparers=len({b.prep for b in books}) == 1, one_O=len({frozenset(b.O) for b in books}) == 1)
        kid = told(kid, "kid from the ledgers", books[0].kid); p = s.keys[kid].p
        group, Tp, V = told(group, "the list from the key", p["group"]), told(Tp, "the threshold from the key", p["Tp"]), told(variants, "variants from the key", p["variants"])
        apart = "V2" in V or "V3" in V
        if (I is None) != (apart and "V1" not in V) or (sum is None) != apart or (each is None) == apart: raise Refused("fields")
        s.need(count_of_G=len(G) == p["r"], lengths_at_a_take=(len(tk), len(mu), len(md)) == (32, 64, 64))
        ak = ask_of(s.net, pf_of(s.net, p), kid, G, tk, mu, md, I if "V1" in V else None); at = list(I or ()) + [i for i, _ in each or ()]
        s.need(an_ask_is_taken_once=all(ak not in b.asks for b in books), positions_of_the_list=all(0 <= i < len(group) for i in at))
        if any(not -len(group) <= i < len(group) for i in at): raise Refused("held")
        if I is not None: s.need(I_once=distinct(I), size_of_I=len(I) == Tp)
        mac = lambda c: s.mac(s.chans[c], "yes", ak, *s.both(c, s.ek, "an approval"))
        if apart:
            key = lambda n, i: told(vks and vks[n], "keys from the list", group[i])
            good = [i for n, (i, x) in enumerate(each) if (valid(key(n, i), x, text("yes", ak, key(n, i))) if "V3" in V else key(n, i) in s.chans and x == mac(key(n, i))) or not s.keeps("each proof holds")]
            s.need(each_position_once=distinct([i for i, _ in each]), enough_hold=len(good) >= Tp, all_members_of_I=set(I or ()) <= set(good))
        else:
            s.need(a_channel_with_each=all(group[i] in s.chans for i in I))
            s.need(the_sum_holds=lambda: sum == total([mac(group[i]) for i in I if group[i] in s.chans]))
        for b in books:
            if len(b.asks) >= s.cap:
                s.need(a_full_ledger_drops_nothing=False)
                del b.asks[next(iter(b.asks))]
        for b in books if s.corrupt or s.keeps("an ask enters each ledger") else books[:1]: b.asks[ak] = Box(state="open", mu=mu)
        return ak

    @step("kid", "M")
    def consent(s, kid, M): s.approved.add((kid, M))

    def book(s, ak, attempt, rule):
        """The entry of an ask in the ledger of the batch of an attempt."""
        books = [s.books.get(attempt[0])] if s.keeps(rule) else s.books.values()
        return next((b.asks[ak] for b in books if b and ak in b.asks), None)

    @step("kid", "O", "attempt", "gate", "ak?", "S?", "mu?", "M?", "top?")
    def start(s, kid, O, attempt, gate, ak=None, S=None, mu=None, M=None, top=None):
        k, a, g = s.keys.get(kid), s.items.get(attempt), s.items.get(gate)
        if None in (k, a, g): raise Refused("not held")
        p = k.p; fixed = p["named"] or p["T"] == p["M"]
        if s.corrupt: a.state, g.state, s.items[a.K].state = "ready", "free", "bound"
        if len(set(O)) != p["T"] or len(O) != p["T"] or s.j not in O or (a.state, g.state, a.kid, g.kid) != ("ready", "free", kid, kid) or (a.prep, a.setup) != (g.prep, g.setup) or not set(O) <= set(a.prep): raise Refused("request")
        if (a.O and set(a.O) != set(O)) or (g.O and set(g.O) != set(O)) or not fixed and 2 * p["T"] - p["M"] <= p["f"]: raise Refused("O")
        s.need(the_digest_of_a_set_up=k.setups[a.setup] == s.mark(a.setup))
        gated = False
        if M is not None:      # the request of the main file
            s.need(no_request_of_the_main_file=False)
            if len(set(S)) != p["approvers"] or not set(S) <= set(O) or s.j in S and (kid, M) not in s.approved and not s.corrupt: raise Refused("approval")
            read = mu_of(k.pub.pk, M)
        else:
            s.need(S_is_O=S is None or tuple(S) == tuple(O)); told = S is not None and tuple(S) != tuple(O) and not s.corrupt
            if told and (len(set(S)) != p["approvers"] or not set(S) <= set(O)): raise Refused("S")
            if told and s.j not in S: read = mu      # a helper
            else:
                e = s.book(ak, attempt, "the ledger of the attempt at the start"); gated = True
                s.need(mu_from_the_ledger=mu is None or told and e is not None and mu == e.mu)
                s.need(the_ask_is_in_a_ledger=e is not None)
                if e is None and mu is None: raise Refused("held")
                s.need(open_at_the_start=e is None or e.state == "open")
                read = mu or e.mu
        O = tuple(sorted(O)); g0 = H("run", kid, O, attempt, gate, ak if forms(s.net, "the ask in the name of a run") else None, S, mu, M, top)
        panel = tuple(sorted(O[(attempt[2] + i) % len(O)] for i in range(p["f"] + 1))) if fixed else O
        s.need(senders_of_Top_are_formed=top in (None, panel)); panel = top or panel
        a.state, g.state = "running", "locked"
        r = s.runs[g0] = Run(s, k, g0, O, attempt, gate, ak if gated else None, read, panel)
        return dict(run=g0, out=r.next(None))

    @step("run", "reply")
    def reply(s, run, reply):
        if run not in s.runs: raise Refused("run")
        return dict(run=run, out=s.runs[run].next(reply))

    @step("run")
    def close(s, run):
        if run in s.runs: s.runs[run].gen.close()

    def last(s, ak, attempt):
        """(A5)."""
        e = s.book(ak, attempt, "the ledger of the attempt at the last check")
        s.need(open_at_the_last_check=e is not None and e.state == "open")
        for g, b in s.books.items():
            if ak in b.asks and (g == attempt[0] or s.keeps("a mark in each ledger")): b.asks[ak].state = "used"


def total(macs):
    out = bytes(32)
    for m in macs: out = xor(out, m)
    return out


class Run(EE.Runner):
    """One run at one server, on its own seeds, pair keys and memory."""

    def __init__(s, me, k, g0, O, attempt, gate, ak, mu, top):
        view = Box(**vars(me.setups[me.items[attempt].setup]), mem={me.j: me.items})
        super().__init__(view, me.j, dict(prep=O, outs=(), M=mu, attempt=attempt, fix={"no fold": k.p["flat"]}))
        s.me, s.k, s.name, s.ak, s.gate_, s.fixed, s.rid = me, k, g0, ak, gate, {("top",): top}, attempt
        s.g = s.other = g0; s.gen = s.go()

    def panel(s, name, size): return s.prep[:size] if name[0] == "z" and s.k.p["one"] else super().panel(name, size)

    def next(s, reply):
        if reply and all(isinstance(n, str) for n in reply): reply = {RING[n]: x for n, x in reply.items()}
        try: out = s.gen.send(reply)
        except (Stop, StopIteration): return None
        if isinstance(out, dict): return {v: {W.name: x for W, x in m.items()} for v, m in out.items()}
        return [dict(name=x.name, ring=x.ring.name, n=x.n, senders=x.senders, msg=x.msg) for x in out]

    def go(s):
        me, at, n = s.me, s.rid, 0; att, gate = me.items[at], me.items[s.gate_]; omega = s.k.p["omega"]
        try:
            run = EE.signer(s.k.pub, omega)(s, att, me.items[att.K], gate, s.k.key)
            while True:
                try: what = next(run)
                except StopIteration: return
                if what is None: yield from s.round(); continue
                loc, n = run.gi_frame.f_locals, n + 1
                last = s.ak is not None and (what == "check 2" and (loc["lo"] | loc["hi"]).sum() <= omega or what == "check 3" and me.keeps("check 3 may be last"))
                early = last and me.keeps("the mark goes with the Verdict")
                if early: me.last(s.ak, at)
                s.rid = (at, "check", n); ok = yield from s.check(); s.rid, s.rows = at, []
                if not ok and early and not me.keeps("a used ask stays used"):
                    for b in me.books.values():
                        if s.ak in b.asks: b.asks[s.ak].state = "open"
                if not ok: raise Stop(what)
                if last and not early: me.last(s.ak, at)
        finally:
            att.state = "closed"; gate.state = "free" if gate.state == "locked" else gate.state
            if me.items[att.K].state == "bound": me.items[att.K].state = "free"
            me.runs.pop(s.name, None)
