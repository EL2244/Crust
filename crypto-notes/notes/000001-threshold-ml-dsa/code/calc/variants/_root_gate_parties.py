"""Parties for root_gate_inputs.py. Each step takes one message and makes the tests of Tables A to C in section 7 of proofs/nilas-root.md.

The root is ideal: a stock key signs a representative once T members of one true record have released it, each under its share. Signed approvals and links are ideal too.
A flag tells a host that its second store is lost, in place of head and checksum. The name of a run or deal is a field of the description, and binds neither the kind of take nor the key.
need() makes a test that has a row, formed() and uses() serve rules on how a value is formed, and base() makes a test that a crate builds.
"""
import copy
from datetime import datetime, timedelta

from cryptography import x509
from cryptography.x509.oid import NameOID
from cryptography.x509.verification import Criticality, ExtensionPolicy, PolicyBuilder, Store, VerificationError

from _inputs_kit import H, Net, Party, Refused, flow, step
from _root_gate_forms import *

BASE, MOVE, NOW = set(), b"root/move", 18 * 10**8      # MOVE is a context that the root's own scheme keeps


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.height, n.other, n.shown = NOW, 1000, 1000, 1000      # shown is a height that the network lets a host see

    def turn(n):
        """The order of the operators' words."""
        n.turns = getattr(n, "turns", 0) + 1
        return n.turns

    def clock(n, unit): return dict(second=n.now, height=n.height, other=n.other)[unit]      # other is the height of a second chain


class Root:
    """The key with its public vector and chain code, the shares of its true records, all hosts that took one, those with a word for a take to come, and their operators."""

    def __init__(r, n):
        seed = n.rng.bytes(32)
        r.n, r.key, r.shares, r.chain, r.held, r.waiting, r.desk = n, Pair(seed), {}, n.rng.bytes(32), [], [], Desk(n)
        r.t = lambda: (fips.unpack(r.key.pk[32:], 10) * 2**13 + fips.keygen(65, seed)[1][5]) % fips.q

    def finish(r, rid, mu, tokens):
        T, shares = r.shares.get(rid, (1, {}))
        return r.key.sk.sign_mu(mu) if sum(tokens.get(x) == flow(32, "release", s, rid, mu) for x, s in shares.items()) >= T else None


def report(desc):
    x = desc["title"] + le(desc["order"], 8) + H(desc["pk"])
    return H(x) if desc["hashed"] else x


def under(desc, path): return derive(desc["pk"], desc["t"], desc["chain"], path)[0] if path else desc["pk"]


class Role(Party):
    def base(s, **tests):
        for rule, t in tests.items():
            BASE.add(rule.replace("_", " "))
            if not s.corrupt and not (t() if callable(t) else t):
                raise Refused("base " + rule)

    def uses(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def formed(s, rule, own, sent): return own if s.uses(rule) or sent is None else sent

    def holds(s, x):
        if x is None:
            raise Refused("not held")
        return x


class Host(Role):
    """disk is the store that a backup holds, and firm is the second store. told holds the words of the operators on takes, and given each mark that they gave, as they recall it after a load or a loss. sender stands for an authenticated link."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk, s.yes, s.told, s.given = dict(records={}, entries=[]), [], {}, []
        s.lose(False)

    def lose(s, lost=True): s.firm, s.lost = dict(words={}, counts={}, caps={}, marks={}), lost

    def serves(s): s.need(store_written=not s.lost)      # each step on a message but a drop and the new store (the toy takes no key file)

    def record(s, rid):
        s.serves()
        s.need(record_filed=("record", rid) in s.firm["words"])
        return s.holds(s.disk["records"].get(rid))

    def filed(s, desc): return desc["pk"] if s.uses("word by key") else H(desc)
    def owner(s, rec): return H(rec["desc"]) if s.uses("approval names record") else rec["pk"]
    def marked(s, e): return e["list"] if s.uses("mark names the list") else label(e["kind"], e["list"], e["digest"])
    def mark(s, es):
        s.given += es
        for e in es:
            if s.uses("marks side by side") or all(k[0] != s.marked(e) for k in s.firm["marks"]):
                s.firm["marks"][(s.marked(e), *[e["unit"], e["skew"]] * s.uses("mark replaces no mark"))] = e

    def bound(s, pk, told):
        """Cap and requesters at a take. None is the word that there is no cap, which admits all."""
        cap, admits, turn = told["cap"], told["admits"], told["turn"]
        was, let, at = s.firm["caps"].get(pk, (cap, admits, 0))
        if told["key"] is None:
            admits = [x for x in dict.fromkeys(admits + let) if (was is None or x in let or not s.uses("keyless word admits nobody")) and (cap is None or x in admits or not s.uses("keyless word strikes requesters"))]
            if s.uses("keyless word raises no cap") if was is not None and (cap is None or cap > was) else not s.uses("keyless word lowers a cap"):
                cap = was
            turn = at * s.uses("keyless word keeps the place") if s.uses("keyless word is never later") else max(at, turn)
        elif s.uses("later cap stays") and at > turn:
            return
        else:
            turn *= s.uses("take writes its place")
        s.firm["caps"][pk] = cap, admits, turn

    # Table A
    @step("sender", "desc", "share", "ident", "label?", "cut?")
    def take(s, sender, desc, share, ident, label=None, cut=False):
        told, pk, records = s.holds(s.told.get(s.formed("word by record", desc["deal"], label))), desc["pk"], s.disk["records"]
        s.base(named_dealer=sender == told["sender"])
        s.serves()
        s.need(named_kind=(desc["order"] > 0) == bool(told["move"]), named_key=told["key"] in (None, pk), replaces_nothing=records.get(H(desc), {}).get("share") is None, one_record=told["move"] == pk or all(r["pk"] != pk for x, r in records.items() if x != H(desc)))
        word = s.formed("word from operators", told["word"], desc.get("word"))
        s.need(form_of_share=not (word and desc["t"] is not None))
        had = s.firm["words"].get(s.filed(desc), word)
        s.need(other_word_refused=had == word)
        if s.uses("word fixed"):      # with this rule dropped the take writes its word over the filed one
            word = had
        name = {("record", H(desc)): True}
        first = s.uses("word first") or cut is not True      # a cut comes after the share is stored, or "early", after the first write
        if first and s.uses("word at its test"):
            s.firm["words"].update({s.filed(desc): word} | ({} if s.uses("name last") else name))
        if cut == "stored" and not s.uses("name last"):      # with this rule dropped the share may go before marks and cap
            records[H(desc)] = dict(desc=desc, pk=pk, share=share, ident=ident)
        if cut == "early" or cut == "stored" and not s.uses("name last"):
            return None
        if s.uses("marks at a take"):
            s.mark(told["marks"])
        if s.uses("cap at a take"):
            s.bound(pk, told)
        if (pk not in s.firm["counts"] or not s.uses("count made once")) and (cut != "stored" or s.uses("count before the name")):
            s.firm["counts"][pk] = {}
        if first:
            s.firm["words"].setdefault(s.filed(desc), word), s.firm["words"].update(name)
        records[H(desc)] = dict(desc=desc, pk=pk, share=share, ident=ident)
        return True

    @step("sender", "desc", "ident")
    def enrol(s, sender, desc, ident):
        """A party of a record of Gyre that took no share."""
        s.base(named_dealer=sender == s.holds(s.told.get(desc["deal"]))["sender"])
        s.serves()
        s.need(enrol_replaces_nothing=H(desc) not in s.disk["records"])
        s.disk["records"][H(desc)] = dict(desc=desc, pk=desc["pk"], share=None, ident=ident)
        return True

    @step("rid", "word")
    def change(s, rid, word):
        """No table lists this step. It is a later word of the operators."""
        rec = s.record(rid)
        s.need(**{"first_use" if word else "word_stays": False})
        s.firm["words"][s.filed(rec["desc"])] = word
        return True

    @step("rid", "word")
    def agree(s, rid, word):
        """word is what the operators of the new hosts were told."""
        s.need(same_word=s.firm["words"].get(s.filed(s.record(rid)["desc"])) == word)
        return True

    @step("rid")
    def drop(s, rid):
        s.holds(s.disk["records"].pop(rid, None))
        s.yes = [a for a in s.yes if a[0] != rid]
        return True

    @step("sender", "entry")
    def add(s, sender, entry):
        e, keys = entry, keys_of(entry["list"])
        s.serves()
        s.need(operators_add=sender == "operators")
        s.base(form_of_list=len(set(keys)) == len(keys) and (e["kind"] != "range" or len(keys) >= 4 and e["list"][1] == (len(keys) - 1) // 3 + 1))
        s.need(written=e["format"] == "plain" or e["kind"] in UNIT, seconds=e["format"] == "plain" or e["unit"] == "second", one_entry=all(x["list"] != e["list"] for x in s.disk["entries"]),
               root_on_no_list=s.record(e["rid"])["pk"] not in keys)
        s.disk["entries"].append(dict(e, pk=s.record(e["rid"])["pk"]))
        return True

    @step("sender", "list", "rid")
    def point(s, sender, list, rid):
        s.serves()
        s.need(operators_point=sender == "operators", same_key=all(e["pk"] == s.record(rid)["pk"] for e in s.disk["entries"] if e["list"] == list))
        s.disk["entries"] = [dict(e, rid=rid) if e["list"] == list else e for e in s.disk["entries"]]
        return True

    @step("sender", "entry")
    def retire(s, sender, entry):
        s.serves()
        s.need(operators_retire=sender == "operators")
        s.mark([entry])
        s.disk["entries"] = [e for e in s.disk["entries"] if e["list"] != entry["list"]]
        return True

    @step("sender", "pk", "cap", "admits", "place?")
    def limit(s, sender, pk, cap, admits, place=None):
        """A word with no place is given now."""
        s.serves()
        s.need(operators_limit=sender == "operators")
        place = place or s.net.turn()
        if not (s.uses("late word changes nothing") and s.firm["caps"].get(pk, (0, 0, 0))[2] > place):
            s.firm["caps"][pk] = cap, admits, place
        return True

    @step("words", "caps", "marks")
    def renew(s, words, caps, marks):
        """A second store that the operators write anew."""
        s.firm, s.lost = dict(words=words, counts={pk: {} for pk in words}, caps=caps, marks={}), False
        s.mark(marks)
        return True

    def clock(s, e): return s.net.clock(e["unit"]) if e["unit"] == "second" or s.uses("live height") else s.net.shown

    @step()
    def load(s):
        s.yes, keep = [], s.uses("mark lasts skew more")
        s.firm["marks"] = {k: e for k, e in s.firm["marks"].items() if (s.clock(e) if s.uses("mark keeps its unit") else s.net.now) < int.from_bytes(e["list"][3:11], "little") + keep * e["skew"] + s.uses("mark lasts the last tick")}
        return True

    def backup(s): return copy.deepcopy((s.disk, s.firm))

    def restore(s, old):
        s.disk = copy.deepcopy(old[0])
        for part in s.firm:
            if not s.uses(part + " outlast restores"):
                s.firm[part] = copy.deepcopy(old[1][part])
        return s.load()

    # Table B
    def spend(s, rec, proc, lid, cut):
        s.need(count_held=rec["pk"] in s.firm["counts"])
        counts, cap = s.firm["counts"].setdefault(rec["pk"], {}), s.firm["caps"].get(rec["pk"], [None])[0]
        at = (None if s.uses("count for all processes") else proc, None if s.uses("count for all entries") else lid)
        s.need(cap=cap is None or counts.get(at, 0) < cap)
        if (s.uses("raised first") or not cut) and (s.uses("counted with no cap") or cap is not None):
            counts[at] = counts.get(at, 0) + 1

    def approval(s, rec, path, m, mu): return s.owner(rec), path if s.uses("path in approval") else b"", mu or m

    def approve(s, rec, way, m, path=b"", mu=None):
        if way == "signed":
            return s.net.sign(rec["ident"], "approval", H(rec["desc"]), rec["pk"], m)
        s.yes.append(s.approval(rec, path, m, mu))
        return True

    @step("who", "list", "cert", "way", "proc?", "cut?", "ctx?", "string?", "rid?", "rpk?", "format?", "kind?", "digest?", "rho?", "now?")
    def certify(s, who, list, cert, way, proc=0, cut=False, ctx=None, string=None, rid=None, rpk=None, format=None, kind=None, digest=None, rho=None, now=None):
        found = [e for e in s.disk["entries"] if e["list"] == list]
        s.need(held_list=bool(found))
        found = found or [dict(s.holds((s.disk["entries"] or [None])[0]), list=list)]
        e = next((x for x in found if x["rho"] and cert["pk"].startswith(x["rho"])), found[0])
        s.need(no_mark=all(k[0] != s.marked(e) for k in s.firm["marks"]))
        rec, form, kind = s.record(s.formed("record from entry", e["rid"], rid)), s.formed("format from entry", e["format"], format), s.formed("kind from entry", e["kind"], kind)
        s.need(cap_held=rec["pk"] in s.firm["caps"])
        cap, admits, *_ = s.firm["caps"].get(rec["pk"], (None, []))
        s.need(no_statement=way != "ahead", admitted=cap is None or who in admits)
        if early := not s.uses("raised after tests"):
            s.spend(rec, proc, list, cut)
        digest = s.formed("digest from entry", e["digest"], digest)
        fields = check(kind, list, s.holds(digest) if kind == "flurry" else None, cert)
        s.base(vouches=fields)
        lid, pk, tm = s.holds(fields)
        first, last, note, _ = read_terms(tm)
        now = s.formed("own clock", s.clock(e), now)
        if kind == "flurry":
            s.base(form=(note[:1] == b"\1") == e["gated"])
            note = note[e["gated"]:]
            s.need(second_byte_at_approver=not e["gated"] or note[:1] >= b" " or not note)
        policy = dict(dates=last - first <= e["longest"] and abs(first - now) <= e["skew"], suffix=named(note, e["suffix"]))
        if kind == "range":
            s.base(rho_of_card=pk.startswith(s.formed("rho from entry", e["rho"], rho)))
            s.need(**{k + " of a card": v for k, v in policy.items()})
        else:
            s.base(**policy)
        if form != "plain":
            rpk = s.formed("key from entry", e["pk"], rpk)
            s.need(no_string_for_the_root=pk != rpk)
        own = (CONTEXT[kind], lid + pk + tm) if form == "plain" else (b"", s.holds(x509_string(rpk, UNIT.get(kind, b""), lid, pk, terms(first, last, note))))
        s.need(own_context=ctx in (None, own[0]), own_string=string in (None, own[1]))
        if not early:
            s.spend(rec, proc, list, cut)
        return s.approve(rec, way, formatted(own[0] if ctx is None else ctx, string or own[1]))

    def race(s, messages):
        """Requests that arrive together."""
        old, out = copy.deepcopy(s.firm["counts"]), []
        for m in messages:
            if not s.uses("one act"):
                s.firm["counts"] = copy.deepcopy(old)
            out.append(s.certify(**m))
        return out

    @step("rid", "way", "ctx", "msg", "path?", "m?", "mu?", "digest?")
    def ask(s, rid, way, ctx, msg, path=b"", m=None, mu=None, digest=None):
        """A request with no approver. The adversary plays the application, which approves each free string."""
        rec = s.record(rid)
        word = s.firm["words"].get(s.filed(rec["desc"]) if s.uses("word of the record") or not path else under(rec["desc"], path))
        root = s.firm["words"].get(s.filed(rec["desc"]))
        s.need(word_held=None not in (word, root), no_path=not (path and root), no_statement=not (way == "ahead" and root))
        s.need(short_context=len(ctx) < 256, contexts_of_the_scheme=ctx != MOVE)
        if word and (way != "signed" or s.keeps("gate on signed")):
            s.need(empty_context=ctx != b"", prefix=not ctx.startswith(b"nilas-root/"))
        own = hashed(ctx, digest) if digest else bytes([0, len(ctx) % 256]) + ctx + msg
        s.need(pure=not (word and digest), own_formatted=m in (None, own), own_mu=mu in (None, mu_of(under(rec["desc"], path), own)))
        return s.approve(rec, way, m or own, path, None if s.uses("own mu") else mu)

    # The context that the toy's root keeps for itself
    @step("rid", "names")
    def give(s, rid, names):
        s.base(gift_approved=tuple(names) in s.told)
        return s.approve(s.record(rid), "direct", formatted(MOVE, b",".join(names)))

    @step("rid", "names", "sig")
    def hand(s, rid, names, sig):
        rec = s.record(rid)
        s.base(gift_signed=verifies(rec["pk"], MOVE, b",".join(names), sig))
        return rec["share"]

    def token(s, rid, mu): return flow(32, "release", s.holds(s.record(rid)["share"]), rid, mu)

    @step("rid", "m", "path?", "mu?")
    def release(s, rid, m, path=b"", mu=None):
        rec, mu = s.record(rid), s.formed("own mu", None, mu)
        a = s.approval(rec, path, m, mu)
        s.need(approved=a in s.yes)
        s.yes = [x for x in s.yes if x != a]
        return s.token(rid, mu or mu_of(under(rec["desc"], path), m))

    @step("rid", "m", "sigs", "others?")
    def echo(s, rid, m, sigs, others=()):
        rec = s.record(rid)
        keys = dict(rec["desc"]["members"]) if s.uses("signers of the record") else {x: k for d in (*others, rec["desc"]) for x, k in d["members"]}
        s.need(form_at_taker=len(m) > 1 and m[0] == 0 and len(m) >= 2 + m[1], T_signers=len(sigs) == rec["desc"]["T"], distinct_signers=len({x for x, _ in sigs}) == len(sigs))
        s.base(signatures=all(s.net.valid(keys.get(x), y, "approval", rid, rec["pk"], m) for x, y in sigs))
        return s.token(rid, mu_of(rec["pk"], m))

    @step("rid", "m?")
    def file(s, rid, m=None):
        rec = s.record(rid)
        m = s.formed("file formed", (b"\xff" if s.uses("first byte") else b"\0\0") + report(rec["desc"]), m)
        s.need(first_byte=m[:1] == b"\xff")
        return s.token(rid, mu_of(rec["pk"], m))


class Desk(Role):
    """The operators of all hosts of a root, and the source of lists. Its inputs are their own words."""

    def __init__(s, net):
        super().__init__(net, "desk")
        s.entries, s.retired, s.ever, s.settled = [], [], [], []

    @step("pk", "words", "earlier", "used")
    def name_root(s, pk, words, earlier, used):
        s.need(named_with_word=all(words), named_over_all_committees=all(earlier), clean_import=not used)
        return pk

    @step("pk", "entry", "there?")
    def enter(s, pk, entry, there=()):
        """there holds the marks that operators gave to the hosts of this root, also those that have ended."""
        same, other = ([e for k, e in s.entries if k == pk and (e["list"] == entry["list"]) == x] for x in (True, False))
        s.need(names_apart=not any(overlap(e["suffix"], entry["suffix"]) for e in other), one_form=all(e["gated"] == entry["gated"] for e in same), one_unit=all(e["unit"] == entry["unit"] for e in same))
        s.need(one_digest=all(e["digest"] == entry["digest"] for e in same if e["kind"] == entry["kind"] == "flurry"))
        on = lambda marks: [e for e in marks if e["list"] == entry["list"] and (s.uses("ended marks too") or s.net.clock(e["unit"]) <= int.from_bytes(e["list"][3:11], "little") + e["skew"])]
        ended = on(s.retired) or on(there) * s.uses("marks of other roots")
        s.need(no_other_unit=all(entry["unit"] == e["unit"] for e in ended), no_larger_skew=all(entry["skew"] <= e["skew"] for e in ended))
        s.need(gated_suffix=not entry["gated"] or entry["suffix"][:1] >= b" " or not entry["suffix"], later_lists=all(all(s.fits(u, [(pk, entry)])) for u in s.settled))
        s.entries.append((pk, entry)), s.ever.append((pk, entry))
        return entry

    @step("settings")
    def settle(s, settings):
        """The settings of a use, against the entries of the lists that it takes."""
        u = dict(lid=None, name=None, rho=None, gated=False, ascribe=False, unit="second") | settings
        unit, form = s.fits(u, s.ever if s.uses("retired lists too") else s.entries)
        s.need(name_not_empty=u["name"] != b"", unit_of_the_use=unit, gated_lists=form)
        s.settled.append(u)
        return u

    def fits(s, u, entries):
        takes = lambda e: u["format"] == e["format"] and u["kind"] in (None, e["kind"]) and u["lid"] in (None, label(e["kind"], e["list"], e["digest"])) and (u["name"] is None or named(u["name"], e["suffix"]))
        taken, chain = [e for k, e in entries if k == u["rpk"] and takes(e)], lambda x: x if s.uses("unit names the chain") or x == "second" else "height"
        return all(chain(e["unit"]) == chain(u["unit"]) for e in taken), not u["gated"] or all(e["gated"] for e in taken if e["format"] == "x509")

    @step("digests")
    def pair(s, digests):
        """The source pairs an encoded list with KEM keys."""
        s.need(paired_once=len(digests) == 1)
        return True


class App(Role):
    """The application of the honest signers of a certified key."""

    def __init__(s, net, key, tm, lid=b""):
        super().__init__(net, "app")
        s.key, s.note, s.lid, s.own = key, read_terms(tm)[2], lid, set()

    @step("ctx", "msg")
    def sign(s, ctx, msg):
        s.need(own_handshake=ctx != b"" or not s.note or msg in s.own)
        msg = s.lid * s.uses("own group written") + msg
        return msg, s.key.sign(ctx, msg)


# Table C

ANY = ExtensionPolicy.permit_all()
CA = ExtensionPolicy.webpki_defaults_ca()


class Verifier(Role):
    """Settings for each use: rpk, format, kind (None takes each kind), lid, name, rho, gated, ascribe, unit. trusted holds further anchors of its machine."""

    def __init__(s, net, trusted=()):
        super().__init__(net, "verifier")
        s.use, s.kept, s.trusted = {}, {}, trusted

    @step("use", "settings")
    def set(s, use, settings):
        s.use[use] = settings
        return True

    def shelf(s, use, pk): return s.kept.setdefault((pk, (H(s.use[use]) if s.uses("filed by settings") else use) if s.uses("filed by use") else None), {})

    def keep(s, use, u, lid, pk, first, last, note):
        s.need(not_the_root=pk != u["rpk"], lid=u["lid"] in (None, lid), name=u["name"] in (None, note), rho_at_verifier=pk.startswith(u["rho"] or b""))
        s.shelf(use, pk)[lid] = first, last
        return True

    @step("use", "cred", "ctx?", "rpk?")
    def plain(s, use, cred, ctx=None, rpk=None):
        u, tm = s.holds(s.use.get(use)), read_terms(cred, 64 + PK)
        s.need(format_of_the_use=u["format"] == "plain")
        ctx, rpk = s.formed("context from kind", CONTEXT[u["kind"]], ctx), s.formed("root from settings", u["rpk"], rpk)
        s.base(reserved_context=ctx.startswith(b"nilas-root/"), credential=lambda: tm and verifies(rpk, ctx, cred[:tm[3]], cred[tm[3]:]))
        s.need(gated_at_verifier=not u["gated"] or tm[2][:1] == b"\1", second_byte=not u["gated"] or tm[2][1:2] >= b" " or len(tm[2]) < 2)
        return s.keep(use, u, cred[:64], cred[64:64 + PK], tm[0], tm[1], tm[2][u["kind"] == "flurry" and tm[2][:1] == b"\1":])

    def prehashed(s, c): return c.signature_algorithm_oid.dotted_string.endswith(".33") and not s.uses("pure at validator")

    def signed_under(s, pk, c):
        """The signature of the certificate, in the mode that the validator takes."""
        x = c.tbs_certificate_bytes
        return verifies_internal(pk, hashed(b"", hashlib.sha512(x).digest()) if s.prehashed(c) else formatted(b"", x), c.signature)

    def path(s, c, tops):
        """The length of the path at a stock validator, or with the rule dropped at one that also takes HashML-DSA."""
        if s.prehashed(c):
            return 2 * any(c.issuer == a.subject and s.signed_under(a.public_key().public_bytes_raw(), c) for a in tops)
        try:
            at = PolicyBuilder().store(Store(tops)).time(datetime(1970, 1, 1) + timedelta(seconds=s.net.now)).extension_policies(ca_policy=CA, ee_policy=ANY)
            return len(at.build_client_verifier().verify(c, []).chain)
        except VerificationError:
            return 0

    @step("use", "cert", "top?")
    def x509(s, use, cert, top=None):
        u, c = s.holds(s.use.get(use)), x509.load_der_x509_certificate(cert)
        s.need(format_of_the_use=u["format"] == "x509")
        tops = [s.formed("anchor formed", anchor(u["rpk"]), top), *([] if s.uses("one anchor") else s.trusted)]
        s.base(path=(length := s.path(c, [x509.load_der_x509_certificate(a) for a in tops])))
        ext = {type(e.value): e.value for e in c.extensions}
        s.need(below_the_anchor=length == 2, no_CA=not ext[x509.BasicConstraints].ca, key_usage=ext[x509.KeyUsage].digital_signature, purpose=x509.ExtendedKeyUsage in ext, signed_by_the_root=s.signed_under(u["rpk"], c))
        value = lambda oid: b"".join(a.value.encode() for a in c.subject.get_attributes_for_oid(oid))
        names = [x.encode() for e in c.extensions if isinstance(e.value, x509.SubjectAlternativeName) for x in e.value.get_values_for_type(x509.DNSName)]
        s.need(unit=u["kind"] is None or value(NameOID.ORGANIZATIONAL_UNIT_NAME) == UNIT[u["kind"]])
        dates = [int(d.timestamp()) for d in (c.not_valid_before_utc, c.not_valid_after_utc)]
        return s.keep(use, u, bytes.fromhex(value(NameOID.DN_QUALIFIER).decode()), c.public_key().public_bytes_raw(), *dates, b"".join(names))

    @step("use", "pk", "ctx", "msg", "sig", "group?", "now?")
    def message(s, use, pk, ctx, msg, sig, group=None, now=None):
        u = s.holds(s.use.get(use))
        kept = s.holds(s.shelf(use, pk) or None)
        if u["ascribe"]:
            s.need(group_kept=group in kept, group_in_message=msg.startswith(s.holds(group)) if s.uses("field of the group") else group in msg)
        if u["unit"] != "second" and u["kind"] == "range":
            now = s.formed("height from the message", int.from_bytes(msg[:8], "little"), now)
        else:
            now = s.formed("clock of the verifier", s.net.clock(u["unit"]), now)
        s.base(message=any(first <= now <= last for lid, (first, last) in kept.items() if lid == group or group not in kept) and verifies(pk, ctx, msg, sig))
        return True
