"""The taking of a record and the verifier, for public_verdicts_inputs.py."""
from _verdicts_dispute import *


class Reader(Party):
    """Whoever takes a record from outside: a verifier, or a coordinator that did not run the registration."""

    def __init__(s, w, card, corrupt=False, name="verifier"):
        super().__init__(w, name, corrupt)
        s.w, s.card, s.group, s.kid, s.record, s.table = w, {k: wire(card[k]) for k in ("group", "hosts", "option", "layout", "records", "re")}, wire(card["group"]), kid_of(card["group"]), None, None
        s.T, s.N, s.now, s.erased, s.protected = s.group["T"], s.group["N"], s.card["hosts"], False, True

    @step("table")
    def load(s, table):
        s.need(C0=H(table) == s.group["th"])
        s.table = table
        return True

    def keep(s, rec, run, entries, lists, t0, kid):
        dg = s.w.dg(s.kid if s.keeps("own kid in rec") or kid is None else kid, t0, run)
        s.need(entries_hold_keys=len(entries) == len(lists) == s.N and all(len(e[1]) == L * s.card["option"] for e in entries), forms_rec=s.w.rec(dg, entries, lists) == rec)
        s.record = dict(rec=rec, run=run, entries=entries, lists=lists, t0=t0, dg=dg)
        return True

    @step("hosts", "erased", "protected")
    def news(s, hosts, erased, protected):
        """The word of the caller: the committee that now holds the key, whether a place may have been erased, and whether the key is protected."""
        s.now, s.erased, s.protected = hosts, erased, protected

    def restart(s):
        x, s.record = s.record, None
        try:
            s.keep(x["rec"], x["run"], x["entries"], x["lists"], x["t0"], None) if s.keeps("forms rec at a load") else setattr(s, "record", x)
        except Refused as e:
            s.w.refused.append((s.name, "load", e.args[0]))

    @step("rec", "reports", "run", "entries", "lists", "t0", "kid?")
    def take(s, rec, reports, run, entries, lists, t0, kid=None):
        word = lambda r: s.w.word(s.kid, r["i"], rec)
        true = lambda r: r["word"] == s.w.vouch(s.card["hosts"][r["i"] - 1], word(r)) if s.keeps("path of reports") else s.w.valid(entries[r["i"] - 1][1], r["word"], word(r))
        good = [r["i"] for r in reports if 1 <= r["i"] <= s.N and true(r)]
        s.need(reports_before_an_erasure=not s.erased, T_reports=len(set(good) if s.keeps("distinct reports") else good) >= s.T)
        return s.keep(rec, run, entries, lists, t0, kid)

    @step("rec", "sig", "run", "entries", "lists", "t0", "ctx?", "kid?")
    def take_signed(s, rec, sig, run, entries, lists, t0, ctx=None, kid=None):
        s.need(protected_key=s.protected, signature_of_the_group=sig == flow(L, s.w.hidden, "group", pk_of(s.group), s.card["records"] if s.keeps("context of its own") or ctx is None else ctx, rec))
        return s.keep(rec, run, entries, lists, t0, kid)


FIELDS = set("step kid th rec sid blocks bid j task fb jr views r1 opener pick v cands kind flag coins hashes answers lockhash ctz".split())


def ranged(st, i, T, N):
    S, n = st["task"]["S"], st["task"]["blocks"]
    return (st.keys() == FIELDS and rising(S) and len(S) == T and i in S and 1 <= S[0] and S[-1] <= N and 1 <= n <= 2 and [len(b) for b in st["blocks"]] == [DIGESTS] * n and 0 <= st["j"] < PER * n and st["kind"] in (0, 1)
            and st["flag"] in (0, 1) and 0 <= st["v"] < P and offered(*st["cands"]) and (st["kind"] or st["answers"][:1] != [bytes([DIFFERS])]) and len(st["hashes"]) == 3 and len(st["views"]) == 4)


class Verifier(Reader):
    def match(s, e):
        """The case of one statement, or a refusal."""
        try:
            if s.record and ranged(e["st"], e["i"], s.T, s.N):
                return s.fit_to(e)
        except (KeyError, TypeError):      # a part is missing
            pass
        raise Refused("fields")

    def fit_to(s, e):
        i, st, k, w = e["i"], e["st"], s.record, s.w
        copy = lambda rule, name, own: own() if s.keeps(rule) or name not in e else e[name]
        group, task, kind, j = copy("own group key", "group", lambda: s.group), st["task"], st["kind"], st["j"]
        keys = [x[1] for x in k["entries"]]
        s.need(C0_at_each_use=H(s.table) == s.group["th"], counts_of_the_step=st["step"] in (2, 3, 6) and len(st["answers"]) == st["step"] and len(st["coins"]) == st["step"] - 2,
               names_are_equal=(st["kid"], task["kid"], st["th"], st["rec"]) == (s.kid, s.kid, s.group["th"], k["rec"]),
               forms_dn=lambda: e["dn"] == w.dn(w.view(s.kid, k["rec"], st, j), task["root"], kind),
               signature=lambda: any(w.valid(x, e["sig"], w.stated(e["dn"], i, st, s.card["layout"])) for x in ([keys[i - 1]] if s.keeps("key at its place") else keys)),
               chain_to_bid=lambda: bid_of(st["sid"], st["blocks"]) == st["bid"])
        order = list if s.keeps("messages by role") else sorted
        s.need(message_hashes=order(H("sent", m) for m in e["msgs"]) == order(st["hashes"]))
        at, block = needs(j, kind), e["cts"]
        due = lambda n: [st["blocks"][j // PER][n]] if s.keeps("ciphertexts by place") else sum(st["blocks"], [])
        s.need(ciphertext_hashes=sorted(block) == at and all(cth(block[n]) in due(n) for n in at))
        if kind == 0:
            cts = ciphertexts(w, s.table, st, block, None, group["T"])[0]
            cts["z"] = copy("forms ct z", "ctz", lambda: cts["z"])
            s.need(hash_of_ct_z=cth(cts["z"]) == st["ctz"])
        else:
            ctb = copy("forms ct b", "ctb", lambda: ct_b([block[n] for n in at], st["v"]))
            sw = copy("forms the switched ciphertexts", "sw", lambda: w.switched(s.table, e["ctv"], ctb, st["v"]))
            s.need(LockHash_is_equal=lock_hash(e["ctv"], sw) == st["lockhash"])
            cts = dict(v=e["ctv"], lock=w.lock(sw, st["bid"], j, st["pick"], st["v"], group["T"]))
        dg = k["dg"] if s.keeps("dg from the record") or "t0" not in e else w.dg(s.kid, e["t0"], k["run"])
        return Case(w, group, s.table, s.card["re"], dg, k["entries"], k["lists"], i, st, e["msgs"], cts, e["dn"])

    def host(s, i): return (s.card["hosts"] if s.keeps("committee of the key") else s.now)[i - 1]

    @step("e", "earlier?", "rest?")
    def judge(s, e, earlier=None, rest=None):
        try:
            c = s.match(e)
        except Refused:
            if s.keeps("a failed match discards"):
                raise
            return (s.host(e["i"]), "form")
        if not s.keeps("one statement at a time") and earlier and (earlier["i"], earlier["dn"]) == (e["i"], e["dn"]):
            first = s.match(earlier).st["answers"]
            c.st["answers"][:len(first)] = first
        fails = c.fails(c.st["step"] if s.keeps("tests of the step") else 6)
        if not s.keeps("no correlation test") and rest and not fails and (c.st["step"], c.kind) == (6, 0):      # test (e), after every signer has passed D6
            more = [s.match(x) for x in rest]
            if sorted([c.i] + [x.i for x in more]) == c.S and all((x.dn, x.st["step"]) == (c.dn, 6) and not x.fails(6) for x in more) and leans(c.centred(), [x.centred() for x in more]):
                fails = "correlation"
        return (s.host(c.i), fails) if fails else False

    @step("a", "b")
    def pair(s, a, b):
        x = s.match(a)
        y = s.match(b) if s.keeps("both match") else Case(s.w, s.group, s.table, s.card["re"], None, None, None, b["i"], b["st"], None, None, b["dn"])
        s.need(two_parties=x.i != y.i and x.i in y.S and y.i in x.S, one_dn=x.dn == y.dn, pair_sums_held=min(x.st["step"], y.st["step"]) > 2, one_coin=x.st["coins"][:1] == y.st["coins"][:1])
        try:
            sums = lambda c, p: c.third()["du"].get(p) if s.keeps("sums by slot") else list(c.third()["du"].values())
            return (s.host(x.i), s.host(y.i)) if sums(x, y.i) != sums(y, x.i) else False
        except Form:
            return False
