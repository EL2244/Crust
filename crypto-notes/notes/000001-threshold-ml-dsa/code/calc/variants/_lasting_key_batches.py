"""Members and the log for lasting_key_batches.py: channels, dealings, batches and the replay of specs/group-key.md, section 3."""
from _lasting_key import *

E, PIECES, LEVELS, FEW = b"epoch", 3, 3, 3      # FEW bounds the untaken dealings that a receiver holds of one dealer, and the starts of one peer


def plus(a, b):
    """The sum of the kit, with the same value and fewer steps. Sums take a third of the time of this toy."""
    if isinstance(b, np.ndarray):
        return NotImplemented
    out = Lin.__new__(Lin)
    out.c = c = a.c.copy()
    for k, v in b.c.items() if isinstance(b, Lin) else ((0, int(b)),):
        if x := (c.get(k, 0) + v) % PRIME:
            c[k] = x
        else:
            c.pop(k, None)
    return out


Lin.__add__ = Lin.__radd__ = plus


class Net3(World):
    def decaps(n, dk, ct):
        """A second made-up ciphertext gives the decryption key away, as many do for K-PKE."""
        if (flow(32, "kem", dk), ct) not in n.kem:
            n.made = getattr(n, "made", []) + [dk]
            if n.made.count(dk) > 1:
                n.tell(dk)
        return super().decaps(dk, ct)


def plan(N, f):
    """Places in a dealing: rows of numbers, rows of hidden values, pieces (seed, vector, lift), the mask of the header and rows of zeros."""
    rows = lambda count: -(-count // (f + 1))
    a, b, z = rows(2 * f + 2), rows(6 * f + 11 + N * N), rows(5 * f)
    return dict(num=range(a), hid=range(a, a + b), piece=a + b, mask=a + b + 3 * PIECES, zero=range(a + b + 3 * PIECES + 1, a + b + 3 * PIECES + 1 + z), size=a + b + 3 * PIECES + 1 + z)


def root(leaves): return H("root", leaves)
def leaves(xs): return [H("leaf", x) for x in xs]
def pad(net, key, size): return net.stream(net.keyof(key, "pad"), size, "pad")
def grown(net, seed): return net.stream(net.keyof(seed, "piece"), 1, "piece")[0]


def encode(v, N, f):
    cols = [list(v[i:i + f + 1]) for i in range(0, len(v), f + 1)]
    return [vec([value(c, h) for c in cols]) for h in range(1, N + 1)]


def coefficients(pts):
    """The coefficients of the polynomial through these points."""
    out, rest = [], dict(pts)
    while rest:
        out.append(read(rest))
        rest = {j: (v - out[-1]) * pow(j, -1, PRIME) for j, v in list(rest.items())[:-1]}
    return out


def rebuild(frags, size): return vec(np.array(coefficients(frags), object).T.flatten()[:size])
def name_of(net, h): return H("header", {k: v for k, v in h.items() if k != "w" and (k != "comb" or net.on("combination signed"))})
def weighed(s, h, size): return [number(h["epoch"], h["dealer"], h["hp"], h["hk"], h["roots"], i) for i in range(size)] if s.net.on("weights") or "w" not in h else h["w"]


def score(net, w, pts, P):
    """The masked combination of the values of a dealing. Zeros do not enter it."""
    return sum(pts[i] * w[i] for i in range(P["mask"])) + pts[P["mask"]] * int(net.on("header mask"))


def said(net, x): return (x["d"], x["list"]) + tuple(x[k] if net.on(k + " named") else "" for k in ("dealer", "drop"))
def dropped(at, body): return H("drop", at, body)


class Log(Machine):
    """One path of records. It tests signers and fit, as each node and reader does by Table E."""

    def start(s, K): s.K, s.f, s.recs, s.taken, s.open, s.named, s.drop = K, faults(K), [], set(), {}, set(), None

    @step("kind", "body", "sigs")
    def put(s, kind, body, sigs):
        count, f = lambda *fields: len(s.signers(s.K, sigs, kind, E, *fields)), s.f
        if kind == "take":
            s.need(found_finished=all(len(s.signers(s.K, sigs, "finished", E, *said(s.net, x))) > f for x in body), last_drop=all(x["drop"] == s.drop for x in body), taken_once=not s.taken & {x["d"] for x in body},
                   not_identified=not s.named & {x["dealer"] for x in body}, distinct_dealers=distinct([x["dealer"] for x in body]), enough_dealers=len(body) - f >= f + 1)
            s.taken |= {x["d"] for x in body}
            s.open[H("batch", len(s.recs), body)] = dict(level=0, dealers={x["dealer"] for x in body}, ended=False)
        elif kind == "drop":
            if count(body) <= 2 * f or body["before"] != s.drop:      # the toy on blocks plays these two tests
                raise Refused("held")
            s.drop = dropped(len(s.recs), body)
            for b in s.open.values():
                b["ended"] = True
        elif kind == "identify":
            s.need(identify_count=count(body) > f)
            s.named.add(body)
            for b in s.open.values():
                b["ended"] |= body in b["dealers"] and s.net.on("identify ends")
        else:
            b = s.open[body["batch"]]
            s.need(ends_once=not b["ended"])
            if kind == "reply":
                s.need(reply_count=count(body) > 2 * f, level_order=body["level"] == b["level"] + 1)
                b["level"] = body["level"]
            else:
                s.need(**(dict(commit_count=count(body) > 2 * f) if kind == "commit" else dict(abort_count=count(body) > f)))
                b["ended"] = True
        s.recs.append((kind, body))
        return True


class Channels(Machine):
    """Channels, names and decodings."""

    def start(s, K, log, mask):
        s.K, s.j, s.N, s.f, s.log, s.P = K, place(K, s.vk), len(K), faults(K), log, plan(len(K), faults(K))
        s.mem = dict(dk={}, to={}, frm={}, seen=set(), sent={}, pts={}, got={}, dealt={}, held={}, lists={}, frags={}, waiting={}, at=0, batch={}, named=set(), mask=mask, signed={}, found=set(), evidence={}, own={}, drop=None, began=len(log.recs), met={})

    def names(s, holder, sender): return (E, holder, sender) if s.net.on("key names") else (E,)

    @step()
    def announce(s):
        """The signed start of this process, on a request. Without the rule each request gets a new one."""
        if "start" not in s.mem or not s.keeps("one start"):
            nonce = s.fresh()
            s.mem["start"] = dict(epoch=E, nonce=nonce, sig=s.sign("start", E, nonce))
        return s.mem["start"]

    def meets(s, peer, start):
        if peer not in range(1, s.N + 1):
            raise Refused("held")
        met = s.mem["met"].setdefault(peer, set())
        s.need(start_signed=s.valid(s.K[peer - 1], start["sig"], "start", start["epoch"], start["nonce"]), start_epoch=start["epoch"] == E, few_starts=len(met | {start["nonce"]}) <= FEW)
        met.add(start["nonce"])

    @step("peer", "start")
    def offer(s, peer, start):
        s.meets(peer, start)
        dk, ek = s.net.pair("kem")
        s.mem["dk"][peer] = dk, ek
        if s.corrupt:
            s.net.tell(dk)
        return dict(ek=ek, sig=s.sign("key", ek, *s.names(s.j, peer)), start=s.mem.get("start") or s.announce())

    @step("peer", "ek", "sig", "start")
    def accept(s, peer, ek, sig, start):
        s.meets(peer, start)
        s.need(key_signed=s.valid(s.K[peer - 1], sig, "key", ek, *s.names(peer, s.j)))
        ct, s.mem["to"][peer] = s.net.encaps(ek, s.fresh())
        return dict(ct=s.net.show(ct), sig=s.sign("ciphertext", ek, ct, *((E, peer, s.j) if s.net.on("ciphertext names") else ())))

    @step("peer", "ct", "sig")
    def finish(s, peer, ct, sig):
        dk, ek = s.mem["dk"][peer]
        s.need(one_ciphertext=peer not in s.mem["frm"], ciphertext_signed=s.valid(s.K[peer - 1], sig, "ciphertext", ek, ct, *((E, s.j, peer) if s.net.on("ciphertext names") else ())))
        s.mem["frm"][peer] = s.net.decaps(dk, ct)
        return True

    def label(s, obj, sender, to): return (E, obj if s.net.on("message names") else obj[:1], sender, to)

    def send(s, to, obj, body, private=False, paths=None): return frame(s.net, s.mem["to"].get(to, bytes(32)), s.label(obj, s.j, to), vec(body), private, paths)

    def take(s, frm, obj, msg, private=False, paths=None):
        """The body of a tagged message, under the name that this step forms. The tag also covers the Merkle paths that come beside the body."""
        name, key = s.label(obj, frm, s.j), s.mem["frm"].get(frm)
        s.need(tag=key and msg["tag"] == flow(32, "tag", key, name, msg["body"], paths), first_message=(obj, frm) not in s.mem["seen"])
        s.mem["seen"].add((obj, frm))
        return msg["body"] - s.net.stream(key, len(msg["body"]), name) if private and s.net.on("private") else msg["body"]

    def release(s, obj, body):
        """Its point of a decoding, to all."""
        s.mem["sent"][obj, None] = body
        s.mem["pts"].setdefault(obj, []).append((s.j, vec(body)))
        s.tries(obj)
        return {k: s.send(k, obj, body) for k in range(1, s.N + 1) if k != s.j}

    @step("frm", "obj", "msg")
    def point(s, frm, obj, msg):
        s.shut(obj[1], "commit" if obj[0] in ("link", "z") else None)
        s.mem["pts"].setdefault(obj, []).append((frm, s.take(frm, obj, msg)))
        return s.tries(obj)

    def shut(s, B, opens=None):
        """Refuses a message for no open step: before the record of its batch is read, or after a drop or finding has ended it.
        Without the two rules a commit or an abort closes it too, unless this record is the one that opens the step."""
        end = s.mem["batch"][B]["end"] if B in s.mem["batch"] else "ended"
        if end == "ended" or end and end != opens and not (s.corrupt or s.keeps("open after the " + end)):
            raise Refused("held")

    def tries(s, obj):
        got = s.mem["pts"][obj]
        need = 2 * s.f + 1 if s.net.on("decoding") else s.f + 1
        one = list(dict(got[::-1]).items())
        for S in combinations(one, s.f + 1) if obj not in s.mem["got"] else ():
            if sum(same(read(dict(S), j), v) for j, v in (one if s.net.on("one per sender") else got)) >= need:
                s.mem["got"][obj] = read(dict(S))
                break
        return obj in s.mem["got"]

    def lacks(s, obj):
        """Requests on a timer, for the points of a decoding on which it waits."""
        if obj in s.mem["got"] or not s.keeps("asks on a timer"):
            return []
        start = s.announce()["nonce"]
        return [(k, dict(frm=s.j, obj=obj, to=None, start=start, sig=s.sign("again", E, obj, None, start))) for k in range(1, s.N + 1) if k not in dict(s.mem["pts"].get(obj, ()))]

    @step("frm", "obj", "to", "start", "sig")
    def again(s, frm, obj, to, start, sig):
        s.need(request_signed=s.valid(s.K[frm - 1], sig, "again", E, obj, to, start), released=(obj, to) in s.mem["sent"], to_receiver=to in (None, frm))
        return s.send(frm, obj, s.mem["sent"][obj, to] if (obj, to) in s.mem["sent"] else s.form(obj), to is not None)


def frame(net, key, name, body, private, paths=None):
    if private and net.on("private"):
        body = body + net.stream(key, len(body), name)
    return net.show(dict(body=body, tag=flow(32, "tag", key, name, body, paths)))


class Dealings(Channels):
    """Steps 1 of section 3. A cheater sets lie before it deals."""
    lie = {}

    def deal(s):
        """No message comes in. It gives the header and the private part for each receiver."""
        n, P, f, N, lie = s.net, s.P, s.f, s.N, s.lie
        polys = [list(n.numbers(f + 1)) for _ in P["num"]] + [list(s.draw(f + 1)) for _ in P["hid"]]
        for k in range(PIECES):
            seed = s.draw(1)[0]
            polys += [[v] + list(s.draw(f)) for v in (seed, grown(n, seed), grown(n, seed) + int(k in lie.get("pieces", ())))]
        polys += [list(s.draw(f + 1))] + [[Lin(0)] + list(s.draw(2 * f)) for _ in P["zero"]]
        pts = {l: vec([value(c, l) for c in polys]) for l in range(1, N + 1)}
        true = dict(pts)
        for l, (row, eps) in lie.get("shift", {}).items():
            pts[l] = pts[l] + vec([eps * (i == row) for i in range(P["size"])])
        keys = {l: list(s.draw(f + 1)) for l in pts if l != s.j}
        padded = {l: pts[l] + pad(n, k[0], P["size"]) * int(n.on("pads")) for l, k in keys.items()}
        parts = {l: [value(k, h) for h in pts] for l, k in keys.items()}
        at = lambda make: [make(l) if l != s.j else None for l in pts]
        h = dict(epoch=lie.get("epoch", E), kind=lie.get("kind", "batch"), drop=lie.get("drop", s.mem["drop"]), dealer=s.j, hp=at(lambda l: n.digest(padded[l], None, "padded")), hk=at(lambda l: H("key", keys[l][0])), roots=at(lambda l: root(leaves(parts[l]))))
        if "w" in lie:
            h["w"] = [int(i != lie["w"]) for i in range(P["mask"])]
        w = weighed(s, h, P["mask"])
        fit = lambda S, src: coefficients({l: score(n, w, src[l], P) for l in S})
        h["comb"] = fit(pts, pts) if lie.get("long") else fit(lie.get("fit", range(1, f + 2)), pts if "fit" in lie else true)
        d = name_of(n, h)
        s.mem["dealt"][d] = dict(h=h, padded=padded, parts=parts, keys=keys, true=true, pts=pts, polys=polys, fit=fit, list=None)
        s.mem["held"][d] = dict(h=h, pts=true[s.j], key=None, padded=None, parts={l: p[s.j - 1] for l, p in parts.items() if s.corrupt or s.keeps("own part")}, paths={l: leaves(p) for l, p in parts.items()})
        return d

    @step("d")
    def own(s, d):
        """The receipt of the dealer on a dealing in its memory."""
        if d not in s.mem["dealt"] or not (s.corrupt or s.keeps("own receipt")):
            raise Refused("held")
        return s.sign("receipt", E, d)

    def asks(s):
        """Requests to the dealers whose messages were not taken. They leave after a read record. A request with d = None asks for all untaken dealings."""
        due, start = [k for k, at in s.mem["waiting"].items() if at < s.mem["at"]], s.announce()["nonce"]
        [s.mem["waiting"].pop(k) for k in due]
        return [(i, dict(frm=s.j, kind=kind, d=d, start=start, sig=s.sign("again", E, i, kind, d, start))) for i, kind, d in due] if s.net.on("asks again") else []

    def seeks(s):
        """Requests on a timer, to the dealers of which it holds fewer than a few untaken dealings. Without the second rule it asks only if it holds none."""
        have, top, start = [s.mem["held"][d]["h"]["dealer"] for d in s.untaken()], FEW if s.keeps("asks below a few") else 1, s.announce()["nonce"]
        return [(i, dict(frm=s.j, kind="batch", d=None, start=start, sig=s.sign("again", E, i, "batch", None, start))) for i in range(1, s.N + 1) if i != s.j and have.count(i) < top] if s.keeps("asks on a timer") else []

    @step("frm", "kind", "d", "start", "sig")
    def redeal(s, frm, kind, d, start, sig):
        s.need(request_signed=s.valid(s.K[frm - 1], sig, "again", E, s.j, kind, d, start))
        once = not s.keeps("answers each time")      # without the rule a request counts once, as other messages do
        if frm == s.j or once and sig in s.mem["seen"]:
            raise Refused("held")
        s.mem["seen"] |= {sig} if once else set()
        return [s.hand(x, frm) for x, y in s.mem["dealt"].items() if not y.get("old") and (x in s.untaken() and y["h"]["kind"] == kind if d is None else x == d)]

    @step("d")
    def wants(s, d):
        """After its receipt a party asks the dealer for the list on this digest."""
        if d not in s.mem["held"] or not s.keeps("asks for the list"):
            raise Refused("held")
        start = s.announce()["nonce"]
        return dict(frm=s.j, d=d, start=start, sig=s.sign("list again", E, d, start))

    @step("frm", "d", "start", "sig")
    def relist(s, frm, d, start, sig):
        s.need(request_signed=s.valid(s.K[frm - 1], sig, "list again", E, d, start))
        x = s.mem["dealt"].get(d, {}).get("listed")
        return x and dict(list=x["list"], sig=x["sigs"][frm], frags=x["frags"][frm], outside=x["outside"])

    def hand(s, d, l, h=None):
        x = s.mem["dealt"][d]
        h = h or x["h"]
        body = [x["keys"][l][0]] + [p[l - 1] + int(o in s.lie.get("parts", ())) for o, p in x["parts"].items()] + list(x["padded"][l] + s.lie.get("off", {}).get(l, 0))
        paths = {o: leaves(p) for o, p in x["parts"].items()}
        return s.net.show(dict(h=h, sig=s.lie.get("header") or s.sign("header", name_of(s.net, h)), paths=paths, msg=s.send(l, ("deal", d), body, True, paths)))

    def passes(s, h, l, key, padded):
        """The tests of a receipt on key and points at place l. It gives the points."""
        pts = padded - pad(s.net, key, len(padded)) * int(s.net.on("pads"))
        s.need(key_hash=l == h["dealer"] or H("key", key) == h["hk"][l - 1], points_hash=l == h["dealer"] or H("digest", padded, None, ("padded",)) == h["hp"][l - 1],
               combination_degree=len(h["comb"]) == s.f + 1, combination_value=same(score(s.net, weighed(s, h, s.P["mask"]), pts, s.P), value(h["comb"], l)))
        return pts

    def untaken(s): return set(s.mem["held"]) - {x["d"] for b in s.mem["batch"].values() for x in b["take"]}

    def room(s, h): return sum([s.mem["held"][x]["h"][k] for k in ("dealer", "kind")] == [h["dealer"], h["kind"]] for x in s.untaken()) < FEW

    def reborn(s, files):
        """A restart. Files give back headers, keys and points, which pass their tests again, and no parts, fragments or lists. The mask stands for an ideal key step."""
        old, loose = s.mem, s.untaken()
        s.start(s.K, s.log, old["mask"])
        for d, x in old["held"].items() if files else ():
            if d not in loose or s.net.on("files keep untaken"):
                if x["key"] is not None:
                    s.passes(x["h"], s.j, x["key"], x["padded"])
                s.mem["held"][d] = dict(x, parts={}, paths={})
        s.mem["dealt"] = {d: dict(x, list=None, listed=None, old=True) for d, x in old["dealt"].items() if files}

    @step("h", "sig", "paths", "msg")
    def receipt(s, h, sig, paths, msg):
        d, i = name_of(s.net, h), h["dealer"]
        if d in s.mem["held"]:
            raise Refused("held")
        fresh, room = h["drop"] == s.mem["drop"], s.room(h)
        note = lambda: s.mem["waiting"].setdefault((i, h["kind"], None if s.keeps("notes the dealer") else d), s.mem["at"])      # dealer and kind only, and without the rule each header
        if not fresh and not s.net.on("header waits") or not room and not s.net.on("cap waits"):
            s.mem["seen"].add((("deal", d), i))      # the message counts as the first of its name
        try:
            s.need(header_signed=s.valid(s.K[i - 1], sig, "header", d), receipt_epoch=h["epoch"] == E, receipt_kind=h["kind"] == "batch")
        except Refused:
            s.keeps("refused with no note") or note()
            raise
        if not (fresh and room):
            note()
        s.need(receipt_drop=fresh, few_dealings=room)
        s.mem["waiting"].pop((i, h["kind"], d), None)
        body = s.take(i, ("deal", d), msg, True, paths)
        parts = dict(zip([l for l in range(1, s.N + 1) if l != i], body[1:s.N]))
        s.need(parts_meet=all(root(paths[l]) == h["roots"][l - 1] and paths[l][s.j - 1] == H("leaf", p) for l, p in parts.items()))
        s.mem["held"][d] = dict(h=h, pts=s.passes(h, s.j, body[0], body[s.N:]), key=body[0], padded=body[s.N:], parts=parts, paths=paths, sig=sig)
        return s.sign("receipt", E, d)

    @step("d", "sigs")
    def enlist(s, d, sigs):
        x, gave = s.mem["dealt"][d], s.signers(s.K, sigs, "receipt", E, d)
        s.need(receipts=len(gave) > 2 * s.f, one_list=x["list"] is None, list_of_this_process=not x.get("old"))
        frags = {l: encode(x["padded"][l], s.N, s.f) for l in x["padded"] if s.K[l - 1] not in gave}
        for l in s.lie.get("fragments", ()):
            frags[l] = [v + int(h in s.lie["fragments"][l]) for h, v in enumerate(frags[l], 1)]
        x["list"] = [(l, root(leaves(v))) for l, v in frags.items()]
        beside = {h: {l: (v[h - 1], leaves(v)) for l, v in frags.items()} for h in range(1, s.N + 1)}
        signed = {h: s.sign("list", E, d, s.pairs(x["list"], v)) for h, v in beside.items()}      # one signature, under the rule
        x["listed"] = dict(list=x["list"], sig=signed[s.j], sigs=signed, frags=beside, outside=[v for v in sigs if v[0] in gave] if s.corrupt or s.keeps("receipts with a list") else [])
        return s.net.show(x["listed"])

    def pairs(s, list, frags):
        """The body of a list, which its signature covers. Without the rule it is the message as sent, with the fragments."""
        return list if s.net.on("pairs only") else (list, H(frags))

    def spends(s, signed, *name):
        """Without the rule a signed object spends its name once its signature has passed."""
        if signed and not s.corrupt and not s.keeps("name after the tests"):
            if name in s.mem["seen"]:
                raise Refused("first of its name")
            s.mem["seen"].add(name)

    @step("d", "list", "sig", "frags", "outside?")
    def second(s, d, list, sig, frags, outside=()):
        h = s.mem["held"][d]["h"]
        if h["dealer"] == s.j and not (s.corrupt or s.keeps("own fragment")):
            raise Refused("held")
        body = s.pairs(list, frags)
        if d in s.mem["lists"] and s.mem["lists"][d][0] != body and s.keeps("second list found"):
            s.twice_dealt(h=h, one=s.mem["lists"][d], two=(body, sig))
        under = {(l, r): frags.get((l, r), frags.get(l)) for l, r in list}      # a list that repeats a position comes with a fragment for each root
        signed, gave = s.valid(s.K[h["dealer"] - 1], sig, "list", E, d, body), s.signers(s.K, outside, "receipt", E, d)
        s.spends(signed, "list", d)
        s.need(list_signed=signed, first_list=d not in s.mem["lists"], positions_once=distinct([l for l, _ in list]),
               fragments=all(x and root(x[1]) == r and x[1][s.j - 1] == H("leaf", x[0]) for (_, r), x in under.items()), receipts_beside=all(vk in gave for l, vk in enumerate(s.K, 1) if l not in dict(list)))
        s.mem["lists"][d], s.mem["frags"][d] = (body, sig), {l: x for (l, _), x in under.items() if x}
        s.mem.setdefault("outside", {})[d] = [*outside]      # receipts that came beside the list
        return dict(sig=s.sign("second", E, d, list), frags=s.mem["frags"][d])

    @step("h", "list", "first", "second")
    def finished(s, h, list, first, second):
        d = name_of(s.net, h)
        gave, owed = s.signers(s.K, first + [v for v in s.mem.get("outside", {}).get(d, ()) if v not in first], "receipt", E, d), {l for l, _ in list}
        s.need(header_read=h["epoch"] == E and h["kind"] == "batch")
        s.need(empty_list=len(gave) < s.N or not list or len(s.signers(s.K, second, "second", E, d, list)) > 2 * s.f, second_receipts=len(gave) == s.N or len(s.signers(s.K, second, "second", E, d, list)) > 2 * s.f, outside_receipts=all(s.K[l - 1] in gave for l in range(1, s.N + 1) if l not in owed))
        return s.sign("finished", E, *said(s.net, dict(h, d=d, list=list)))

    @step("frm", "d", "owner", "start", "sig")
    def give(s, frm, d, owner, start, sig):
        s.need(request_signed=s.valid(s.K[frm - 1], sig, "part", E, d, owner, start), to_owner=owner == frm)
        x = s.mem["held"][d]
        head = (x["h"], x.get("sig") or s.lie.get("header") or s.sign("header", d)) if s.keeps("header with a part") else (None, None)
        beside = dict(h=head[0], head=head[1], signed=s.mem["lists"].get(d, (0, None))[1] if s.keeps("list with a part") else None)
        return dict(beside, path=x["paths"][owner], msg=s.send(frm, ("part", d, owner, start), [x["parts"][owner]], True, x["paths"][owner]))

    def finds(s, i, *values):
        """A finding on place i. Each value is a message on which others can find the same, and it is passed on once."""
        s.mem["found"].add(i)
        s.mem["evidence"] |= {H(x): x for x in values if H(x) not in s.mem["evidence"]}

    def tells(s):
        out, s.mem["evidence"] = [x for x in s.mem["evidence"].values() if x], dict.fromkeys(s.mem["evidence"])
        return out if s.keeps("pass on") else []

    def tried(s, frm, obj, msg, path):
        try:
            return s.take(frm, obj, msg, True, path)
        except Refused as e:
            s.net.refused.append((s.name, "take", e.args[0]))

    def recorded(s, d):
        for x in (x for b in s.mem["batch"].values() for x in b["take"] if x["d"] == d):
            return x
        raise Refused("held")

    def passed(s, xs, r):
        """The first f + 1 holders whose values pass at their leaves under this root."""
        good = {j: (v, path) for j, (v, path) in xs if 1 <= j <= s.N and root(path) == r and (path[j - 1] == H("leaf", v) if s.net.on("own leaf") else H("leaf", v) in path)}
        return [*good.items()][:s.f + 1]

    def rerun(s, h, l, list, signed, parts, frags, at):
        """The test of a late party at place l. at names the root of its fragments. It gives key and points, or the name of the test that failed."""
        s.need(list_of_the_dealer=s.valid(s.K[h["dealer"] - 1], signed, "list", E, name_of(s.net, h), list), root_position=(l, at) in list)
        p, q = s.passed(parts, h["roots"][l - 1]), s.passed(frags, at)
        s.need(holders=len(p) > s.f and len(q) > s.f)
        key, padded = read({j: x[0] for j, x in p}), rebuild({j: x[0] for j, x in q}, s.P["size"])
        if not s.net.on("no state in a rebuild") and not (h["drop"] == s.mem["drop"] and s.room(h)):
            return "state"      # all tests of a receipt, with the drop and the count
        try:
            return key, padded, s.passes(h, l, key, padded)
        except Refused as e:
            return e.args[0]

    @step("d", "start", "parts", "frags", "list?")
    def late(s, d, start, parts, frags, list=None):
        """The signed header and the signature on the list come beside the parts. They are tested before a part is taken. Parts that pass at their leaves are kept until enough have come."""
        list = s.recorded(d)["list"] if s.keeps("recorded list") or list is None else list
        if not (h := next((m["h"] for _, m in parts if m["h"] and name_of(s.net, m["h"]) == d), None)):
            raise Refused("held")
        signed = max((m["signed"] for _, m in parts), key=lambda x: s.valid(s.K[h["dealer"] - 1], x, "list", E, d, list))
        s.need(header_of_the_dealer=any(s.valid(s.K[h["dealer"] - 1], m["head"], "header", d) for _, m in parts), list_of_the_dealer=s.valid(s.K[h["dealer"] - 1], signed, "list", E, d, list))
        new = [(j, (x[0], m["path"])) for j, m in parts if (x := s.tried(j, ("part", d, s.j, start), m["msg"], m["path"])) is not None]
        at, r, kept = dict(list).get(s.j), h["roots"][s.j - 1], s.mem.setdefault("parts", {}).setdefault(d, {})
        lax = not s.keeps("valid leaves") and not all(s.passed([x], r) for x in new)      # without the rule a part off its leaf makes it complain
        parts = [*kept.items(), *new]
        kept.update(x for x in new if s.passed([x], r))
        out = "leaf" if lax else s.rerun(h, s.j, list, signed, parts, frags, at)
        if isinstance(out, str):
            s.mem["found"].add(h["dealer"])
            if s.keeps("these only") and not lax:
                parts, frags = s.passed(parts, r), s.passed(frags, at)
            if d not in (said := s.mem.setdefault("complaints", {})):      # one complaint for a dealing
                c = dict(h=h, l=s.j, signed=signed, parts=parts, frags=frags, at=dict(list)[s.j])
                said[d] = dict(c, frm=s.j, sig=s.sign("complaint", E, c))
            return s.net.show(said[d])
        s.mem["held"][d] = dict(h=h, key=out[0], padded=out[1], pts=out[2], parts={}, paths={})

    def repeats(s):
        """Complaints go again on a timer, until a read record identifies the dealer and f + 1 helpers have passed, or a read drop or finding ends the batch."""
        ended = {x["d"] for b in s.mem["batch"].values() if b["end"] == "ended" for x in b["take"]}
        helped = s.mem["held"] if s.keeps("until f + 1 help") else {d for d, x in s.mem.get("aid", {}).items() if x}      # without the rule one helper counts
        done = lambda d, c: d in ended or c["h"]["dealer"] in s.mem["named"] and (d in helped or not s.keeps("again after the record"))
        return [c for d, c in s.mem.get("complaints", {}).items() if not done(d, c)] if s.keeps("complaint again") else []

    @step("frm", "h", "l", "signed", "parts", "frags", "at", "sig")
    def help(s, frm, h, l, signed, parts, frags, at, sig):
        """It takes the first complaint of a signer on a dealing that passes all tests. The same body draws the same help again, in place of a request for it."""
        d, body = name_of(s.net, h), dict(h=h, l=l, signed=signed, parts=parts, frags=frags, at=at)
        s.need(complaint_signed=l == frm and s.valid(s.K[frm - 1], sig, "complaint", E, body))
        failed = isinstance(s.rerun(h, l, s.recorded(d)["list"], signed, parts, frags, at), str)
        s.need(failed_again=failed, first_complaint=lambda: s.mem.setdefault("heeded", {}).setdefault((d, frm), H(body)) == H(body))
        s.finds(h["dealer"], ("help", dict(frm=frm, h=h, l=l, signed=signed, parts=parts, frags=frags, at=at, sig=sig)))
        x = s.mem["held"].get(d)
        return x and x["key"] and s.send(frm, ("help", d), [x["key"], *x["padded"]], True)

    @step("h", "helps")
    def helped(s, h, helps):
        """Help that has passed is kept, and helpers count over all messages that came."""
        d = name_of(s.net, h)
        if d not in s.mem.get("complaints", ()):      # no step waits for it
            raise Refused("held")
        s.recorded(d)
        pts = s.mem.setdefault("aid", {}).setdefault(d, {})
        for j, m in helps:
            try:
                s.need(not_the_dealer=j != h["dealer"])
                body = s.take(j, ("help", d), m, True)
                pts[j] = s.passes(h, j, body[0], body[1:]) if s.net.on("help tested") else body[1:] - pad(s.net, body[0], s.P["size"])
            except Refused as e:
                s.net.refused.append((s.name, "helped", e.args[0]))
        s.need(helpers=len(pts) > s.f)
        own = read(dict([*pts.items()][:s.f + 1]), s.j)
        own[s.P["zero"][0]:] = Lin(0)
        s.mem["held"][d] = dict(h=h, key=None, padded=None, pts=own, parts={}, paths={}, helped=True)
        return True


def extract(net, P, f, N, dealers, pts):
    """Places all values of a batch. pts holds one vector for each dealer, in order of position."""
    C = cauchy(f + 1, dealers)
    rows = lambda R: [sum(C[k][i] * p[r] for i, p in enumerate(pts)) for r in R for k in range(f + 1)]
    num, hid, n = rows(P["num"]), rows(P["hid"]), 2 * f + 1
    zero = rows(P["zero"]) if net.on("extract zeros") else [pts[(r + k) % len(pts)][r] for r in P["zero"] for k in range(f + 1)]
    cut = lambda a, b: hid[a:a + b]
    return dict(a=num[:n], al=num[n], r=hid[0], x=cut(1, 2), l=cut(3, n), be=hid[n + 3], ll=cut(n + 4, 2 * n + 1), coin=dict(zip(("audit", "signs", "check"), cut(3 * n + 5, 3))),
                salt=cut(3 * n + 8, N * N), zero=zero, piece={i: p[P["piece"]:P["mask"]] for i, p in zip(dealers, pts)})


def factors(net, v, replies, f):
    """The two factors of each checked product, those of the masking triple last, and the signs."""
    g = [a * pow(pow(const(o) or 1, (PRIME + 1) // 4, PRIME), -1, PRIME) for a, o in zip(v["a"], replies[0])]
    mask = int(net.on("check mask"))
    return v["a"] + g + [v["al"] * mask], v["a"] + [v["r"]] * len(g) + [v["be"] * mask], g


def products(net, v, level, replies, f):
    """A party's points of the values that a level opens."""
    if level == 1:
        return [times(a, a) for a in v["a"]]
    X, Y, g = factors(net, v, replies, f)
    if level == 2:
        return [times(a, v["r"]) - l for a, l in zip(g, v["l"])]
    m = len(X)
    F1, F2 = dict(enumerate(X, 1)), dict(enumerate(Y, 1))
    return [times(read(F1, t), read(F2, t)) - l for t, l in zip(range(m, 2 * m), v["ll"])]


def ends(net, v, replies, f, z):
    X, Y, g = factors(net, v, replies, f)
    Z = list(replies[0][:len(g)]) + [o + l for o, l in zip(replies[1], v["l"])] + [o + l for o, l in zip(replies[2], v["ll"])]
    return [read(dict(enumerate(F, 1)), z) for F in (X, Y, Z)]


def vectors(net, v, level, replies, f, N, j):
    """What party j owes each collector at a level: vector and salt."""
    n, vals, out = 2 * f + 1, products(net, v, level, replies, f), {}
    cols, first, zeros = [vals[i:i + n] for i in range(0, len(vals), n)], (0, 1, 2)[level - 1], f - (not net.on("f zeros"))
    for k in range(1, N + 1):
        body = vec([value(c, k) + value(v["zero"][(first + i) * f:(first + i) * f + zeros], k) for i, c in enumerate(cols)])
        salt = v["salt"][(j - 1) * N + (k - 1 if net.on("salt for one pair") else 0)] if net.on("salt") else None
        out[k] = body, salt
    return out


def bare(r): return dict(r, named=[(j, roots, None) for j, roots, _ in r["named"]])
def squares(xs): return all(pow(const(x) or 0, (PRIME - 1) // 2, PRIME) == 1 for x in xs)
def leaf(body, salt, k): return H("digest", body, salt, (k,))
def columns(results): return list(np.array(coefficients(results), object).T.flatten())


class Member(Dealings):
    """Steps 2 and 3 of section 3, with a link and two releases that stand for steps 4 and 5."""

    @step("kind", "body")
    def read(s, kind, body):
        at = s.mem["at"]
        if not same(s.log.recs[at:at + 1], [(kind, body)]):
            raise Refused("read")
        s.mem["at"] += 1
        if kind == "take":
            s.mem["batch"][H("batch", at, body)] = dict(take=sorted(body, key=lambda x: x["dealer"]), roots={}, replies={}, own={}, results={}, twice={}, passed=set(), vectors={}, lists={}, end=None, named=set(s.mem["named"]), old=at < s.mem["began"])
        elif kind == "drop":
            s.mem["drop"] = dropped(at, body)
            for b in s.mem["batch"].values():
                b["end"] = b["end"] or "ended"
            for d in s.untaken() if s.net.on("drop ends dealings") else ():
                if s.mem["held"][d]["h"]["drop"] == body["before"]:      # after a rejoin the log is read again, and later dealings stay
                    [s.mem[k].pop(d, None) for k in ("held", "dealt", "lists", "frags")]
        elif kind == "identify":
            s.mem["named"].add(body)
            for b in s.mem["batch"].values():
                if body in {x["dealer"] for x in b["take"]} and s.net.on("identify ends"):
                    b["end"] = b["end"] or "ended"
        elif kind == "reply":
            s.mem["batch"][body["batch"]]["roots"][body["level"]] = body["root"]
        else:
            s.mem["batch"][body["batch"]]["end"] = kind
        return True

    def timer(s): return s.sign("drop", E, dict(before=s.mem["drop"]))

    def mine(s, B):
        """Refuses a list, result, root or verdict on a batch that began before this start. The toy on blocks plays this rule."""
        if s.mem["batch"][B]["old"]:
            raise Refused("held")

    def values(s, B):
        b, held = s.mem["batch"][B], s.mem["held"]
        mine = lambda x: held.get(x["d"]) if s.net.on("recorded header") or s.corrupt else next((y for y in held.values() if y["h"]["dealer"] == x["dealer"]), None)
        if "v" not in b:
            if not all(mine(x) for x in b["take"]):
                raise Refused("held")
            b["v"] = extract(s.net, s.P, s.f, s.N, [x["dealer"] for x in b["take"]], [mine(x)["pts"] for x in b["take"]])
            b["helped"] = any(mine(x).get("helped") for x in b["take"])
        return b["v"]

    def below(s, B, level):
        b = s.mem["batch"][B]
        if any(l not in b["replies"] for l in range(1, level)) or b["end"] in ("abort", "ended"):
            raise Refused("held")
        return [b["replies"][l] for l in range(1, level)]

    @step("B", "level", "reply")
    def adopt(s, B, level, reply):
        s.shut(B)
        b = s.mem["batch"][B]
        s.need(recorded_reply=b["roots"].get(level) == H("reply", reply))
        if level == 1 and s.net.on("squares") and not squares(reply):      # the reply is not stored, so no vector is formed on it
            s.mine(B)
            return s.verdict("abort", B)
        b["replies"].setdefault(level, reply)
        return True

    def verdict(s, kind, B):
        """A place that has signed the abort may still sign the commit. Without the rule it signs one verdict."""
        if s.mem["batch"][B].setdefault("verdict", kind) != kind and not (s.corrupt or s.keeps("goes on")):
            raise Refused("held")
        return kind, s.sign(kind, E, dict(batch=B))

    def tagged(s, B, level): return (B, level) if s.net.on("names of lists") else (B,)

    @step("B", "level")
    def owe(s, B, level):
        v, b = s.values(B), s.mem["batch"][B]
        s.mine(B)
        s.need(helped_sends_none=not b["helped"], signs_once=("list", B, level) not in s.mem["signed"])
        out = vectors(s.net, v, level, s.below(B, level), s.f, s.N, s.j)
        for k, (col, by) in s.lie.get("vector", {}).get(level, {}).items():
            out[k] = out[k][0] + vec([by * (i == col) for i in range(len(out[k][0]))]), out[k][1]
        roots = [s.net.digest(*out[k], k) for k in out]
        for k, by in s.lie.get("loose", {}).items():
            out[k] = out[k][0] + by, out[k][1]
        s.mem["signed"]["list", B, level] = roots
        for k, (body, salt) in out.items():
            s.mem["sent"][("vector", B, level), k] = [*body, salt or 0]
        sig = s.sign("vectors", E, *s.tagged(B, level), roots)
        s.mem["batch"][B]["vectors"].setdefault(level, {})[s.j] = out[s.j][0], roots, sig
        return dict(roots=roots, sig=sig, msgs={k: s.send(k, ("vector", B, level), s.mem["sent"][("vector", B, level), k], True) for k in out if k != s.j})

    @step("B", "level", "frm", "roots", "sig", "msg")
    def collect(s, B, level, frm, roots, sig, msg):
        s.shut(B)
        b = s.mem["batch"][B]
        s.need(vectors_signed=s.valid(s.K[frm - 1], sig, "vectors", E, *s.tagged(B, level), roots), ignored=frm not in b["named"], first_vectors=lambda: b["lists"].setdefault((level, frm), roots) == roots)
        body = s.take(frm, ("vector", B, level), msg, True)
        s.need(leaf_of_vector=leaf(body[:-1], body[-1] if s.net.on("salt") else None, s.j) == roots[s.j - 1])
        b["vectors"].setdefault(level, {})[frm] = body[:-1], roots, sig
        return True

    @step("B", "level", "senders")
    def result(s, B, level, senders):
        got = s.mem["batch"][B]["vectors"].get(level, {})
        s.mine(B)
        s.need(senders=len(set(senders) & set(got)) == len(senders) == 2 * s.f + 1, signs_once=("result", B, level) not in s.mem["signed"])
        s.mem["signed"]["result", B, level] = r = s.told(B, level, read({j: got[j][0] for j in senders}), [(j, *got[j][1:]) for j in senders])
        return r

    @step("frm", "B", "level", "start", "sig")
    def retell(s, frm, B, level, start, sig):
        """The answer to a request for its result."""
        s.need(request_signed=s.valid(s.K[frm - 1], sig, "again", E, ("result", B, level), None, start), released=("result", B, level) in s.mem["signed"])
        r = s.mem["signed"]["result", B, level]
        return r if s.keeps("lists with an answer") else bare(r)

    def cites(s, named): return [x[:2] if s.net.on("lists by digest") else x[0] for x in named]      # position and list, or without the rule the position only
    def told(s, B, level, val, named): return s.net.show(dict(frm=s.j, val=val, named=named, sig=s.sign("result", E, *s.tagged(B, level), val, s.cites(named))))
    def vouched(s, B, level, r): return 1 <= r["frm"] <= s.N and s.valid(s.K[r["frm"] - 1], r["sig"], "result", E, *s.tagged(B, level), r["val"], s.cites(r["named"]))

    def filled(s, B, level, r):
        """A result may come bare, with no signatures on the lists that it names. The place adds those that it holds as a collector."""
        own = s.mem["batch"][B]["vectors"].get(level, {})
        return dict(r, named=[(j, roots, sig or (own[j][2] if j in own and own[j][1] == roots else None)) for j, roots, sig in r["named"]])

    def counts(s, B, level, r):
        named = s.mem["batch"][B]["named"]
        s.need(ignored=r["frm"] not in named, lists_of_ignored=not named & {x[0] for x in r["named"]}, result_signed=s.vouched(B, level, r),
               named_lists=len({j for j, roots, sig in r["named"] if 1 <= j <= s.N and s.valid(s.K[j - 1], sig, "vectors", E, *s.tagged(B, level), roots)}) == len(r["named"]) == 2 * s.f + 1)

    @step("B", "level", "r")
    def hear(s, B, level, r):
        """A result. It gives a signature on a root or on the abort, or nothing. A second result that differs marks its signer as found, and is kept.
        A third body is neither kept nor passed on, and draws the abort if it lies off the own reply."""
        s.shut(B)
        if level in s.mem["batch"][B]["own"] and not (s.corrupt or s.keeps("open after the count")):
            raise Refused("held")
        r = s.filled(B, level, r)
        s.mine(B), s.spends(s.vouched(B, level, r), "result", r["sig"]), s.counts(B, level, r)
        b = s.mem["batch"][B]
        got, heard = b["results"].setdefault(level, {}), b.setdefault("heard", {}).setdefault((level, r["frm"]), set())
        body = H(r["val"], s.cites(r["named"]))
        if len(heard | {body}) > 2 and s.keeps("no third result"):
            if level in b["own"] and s.off(B, level, r) and s.keeps("third result tested"):
                return s.alarm(B, level)
            raise Refused("no third result")
        heard.add(body)
        if r["frm"] in got:
            if not s.net.on("second result"):
                raise Refused("first of its name")
            if not same(*((x["val"], [y[:2] for y in x["named"]]) for x in (r, got[r["frm"]]))):
                s.finds(r["frm"], *(("hear", dict(B=B, level=level, r=x)) for x in (got[r["frm"]], r)))
                if s.keeps("second kept"):
                    b["twice"].setdefault(level, {}).setdefault(r["frm"], r)
        got.setdefault(r["frm"], r)
        if level not in b["own"] and len(got) > 2 * s.f:
            b["base"] = b.get("base", {}) | {level: {k: x["val"] for k, x in got.items()}}
            b["own"][level] = columns(b["base"][level])
            return "reply", s.sign("reply", E, dict(batch=B, level=level, root=H("reply", b["own"][level]))), b["own"][level]
        if level in b["own"] and s.off(B, level, r):
            return s.alarm(B, level, r)

    def results(s, B, level): return [r for k in ("results", "twice") for r in s.mem["batch"][B][k].get(level, {}).values()]
    def off(s, B, level, r): return not same(read(s.mem["batch"][B]["base"][level], r["frm"]), r["val"])

    def alarm(s, B, level, *heard):
        """The signature on the abort, with the off results that it holds or has just heard and those of its own reply. Each leaves here once, and urges sends it again."""
        b = s.mem["batch"][B]
        off = [r for r in (*s.results(B, level), *heard) if s.off(B, level, r)] if s.keeps("pass off results") else []
        own = [b["results"][level][k] for k in b["base"][level]] if s.keeps("pass own results") else []
        out = [r for x, r in {H(level, r): r for r in off + own}.items() if x not in b["passed"]]
        b["passed"] |= {H(level, r) for r in out}
        signed, out = s.verdict("abort", B), [(level, r if s.keeps("lists beside results") else bare(r)) for r in out]
        b.setdefault("urged", []).extend(out)
        return *signed, out

    def urges(s, B):
        """The results of an abort go again on a timer, until a read record ends the batch."""
        b = s.mem["batch"][B]
        return b.get("urged", []) if not b["end"] and s.keeps("abort again") else []

    @step("B", "level")
    def compare(s, B, level):
        b = s.mem["batch"][B]
        if level in b["own"] and (b["roots"].get(level, H("reply", b["own"][level])) != H("reply", b["own"][level]) or any(s.off(B, level, r) for r in s.results(B, level))):
            return s.alarm(B, level)

    def spare(s, B):
        coin = s.mem["got"].get(("coin", B, "audit")) if s.net.on("audit coin") else [x["d"] for x in s.mem["batch"][B]["take"]]
        if coin is None:
            raise Refused("held")
        return {x["dealer"]: number(coin, x["dealer"]) % PIECES for x in s.mem["batch"][B]["take"]}

    def makers(s, B, k):
        """The pieces that nonce k sums, as (dealer, index)."""
        spare, count = s.spare(B), max(3, s.f + 1) if s.net.on("makers") else s.f
        serve = lambda i: [x for x in range(PIECES) if x != spare[i]][k] if s.net.on("spare pieces") or k else spare[i]      # without the rule nonce 0 sums opened pieces
        return [(i, serve(i)) for i in list(spare)[:count]]

    def form(s, obj):
        """Its point of a decoding."""
        kind, B, *more = obj
        v, got = s.values(B), s.mem["got"]
        if kind == "coin":
            return [v["coin"][more[0]]]
        if kind == "audit":
            return [x for i, k in s.spare(B).items() for x in v["piece"][i][3 * k:3 * k + 3]]
        if kind == "move":
            return [v["x"][more[0]] - sum(v["piece"][i][3 * k + 1] for i, k in s.makers(B, more[0]))]
        if kind == "ends":
            return ends(s.net, v, s.below(B, 4), s.f, number(got["coin", B, "check"][0]))
        if kind == "link":
            return [v["r"] - s.mem["mask"][0]]
        return [sum(v["piece"][i][3 * k + 2] for i, k in s.makers(B, more[0])) + got["move", B, more[0]][0] + number(obj) * s.mem["mask"][1]]

    @step("obj")
    def open(s, obj):
        kind, B, *more = obj
        b, got = s.mem["batch"][B], s.mem["got"]
        s.need(signs_coin=obj != ("coin", B, "signs") or 1 in b["roots"], check_coin=obj != ("coin", B, "check") or LEVELS in b["roots"], after_audits=kind != "move" or b.get("audited"),
               after_commit=kind not in ("link", "z") or b["end"] == "commit")
        if obj in s.mem["own"] or (kind == "ends" and ("coin", B, "check") not in got) or (kind == "z" and ("move", B, *more) not in got):
            raise Refused("held")
        body = s.form(obj)      # a refusal here closes nothing
        s.mem["own"][obj] = True
        return s.release(obj, body)

    @step("B")
    def audit(s, B):
        got = s.mem["got"].get(("audit", B))
        if got is None:
            raise Refused("held")
        miss = [i for (i, _), t in zip(s.spare(B).items(), got.reshape(-1, 3)) if not same([t[1], t[2]], [grown(s.net, t[0])] * 2)] if s.net.on("audit") else []
        s.mem["found"] |= set(miss)
        s.mem["batch"][B]["audited"] = not miss
        return not miss

    @step("B")
    def check(s, B):
        got, b = s.mem["got"].get(("ends", B)), s.mem["batch"][B]
        if got is None:
            raise Refused("held")
        s.mine(B), s.need(verdict_after_audits=b.get("audited"))
        return s.verdict("commit" if not s.net.on("check") or (const(got[0]) is not None and same(times(got[0], got[1]), got[2])) else "abort", B)

    @step("B", "more?")
    def publish(s, B, more=()):
        b = s.mem["batch"][B]
        s.need(read_abort=b["end"] == "abort")
        ds = [x["d"] for x in b["take"]] + ([] if s.net.on("own dealings") else more)
        mine = lambda x, d: dict(key=x["key"], padded=x["padded"], parts={l: (p, x["paths"][l]) for l, p in x["parts"].items()} if s.net.on("parts in a replay") else {}, frags=s.mem["frags"].get(d, {}))
        held = [(l, r if s.net.on("lists in a replay") else bare(r)) for l in b["results"] for r in s.results(B, l)] if s.net.on("results in a replay") else []
        lists = [(l, j, roots, sig) for l, got in b["vectors"].items() for j, (_, roots, sig) in got.items()] if s.net.on("lists in a replay") else []
        return s.net.show({d: mine(s.mem["held"][d], d) for d in ds if d in s.mem["held"]} | dict(results=held, lists=lists))

    @step("i")
    def accuse(s, i):
        if i not in s.mem["found"]:
            raise Refused("held")
        return s.sign("identify", E, i)

    @step("frm", "B", "one", "two")
    def twice(s, frm, B, one, two):
        """Two signed lists of vectors, each as (level, roots, signature)."""
        s.shut(B)
        if one[0] not in range(1, LEVELS + 1):
            raise Refused("held")
        s.need(both_signed_by_the_sender=all(s.valid(s.K[frm - 1], sig, "vectors", E, *s.tagged(B, one[0]), roots) for _, roots, sig in (one, two)), bodies_differ=one[1] != two[1],
               one_pair=(pair := ("two vectors", B, one[0], frm)) not in s.mem["seen"])
        s.mem["seen"].add(pair)
        s.finds(frm, ("twice", dict(frm=frm, B=B, one=one, two=two)))

    @step("h", "one", "two")
    def twice_dealt(s, h, one, two):
        """Two signed lists on one dealing, each as (list, signature)."""
        s.need(both_signed_by_the_dealer=all(s.valid(s.K[h["dealer"] - 1], sig, "list", E, name_of(s.net, h), x) for x, sig in (one, two)), bodies_differ=one[0] != two[0],
               one_other_list=(pair := ("two lists", name_of(s.net, h))) not in s.mem["seen"])
        s.mem["seen"].add(pair)
        s.finds(h["dealer"], ("twice_dealt", dict(h=h, one=one, two=two)))

    def dealt(s, x, h, pubs):
        """The replay of one dealing, on pairs of a place and its values. It gives the points of all places and the places that proved true, or None if the dealer is false."""
        P, f, N, meets = s.P, s.f, s.N, s.net.on("replay meets")
        keys, padded, others = {}, {}, [l for l in range(1, N + 1) if l != h["dealer"]]
        for l in others:
            own = [p for j, p in pubs if j == l]
            parts = {j: p["parts"][l][0] for j, p in pubs if 0 < j <= N and l in p["parts"] and (not meets or root(p["parts"][l][1]) == h["roots"][l - 1] and p["parts"][l][1][j - 1] == H("leaf", p["parts"][l][0]))}
            frags = {j: p["frags"][l][0] for j, p in pubs if 0 < j <= N and l in p["frags"] and (l, root(p["frags"][l][1])) in x["list"] and p["frags"][l][1][j - 1] == H("leaf", p["frags"][l][0])}
            made = read(dict([*parts.items()][:f + 1])) if len(parts) > f else None
            sound = made is not None and H("key", made) == h["hk"][l - 1]
            if made is not None and s.net.on("key from parts") and not (sound and fits(parts, f)):
                return None      # some f + 1 valid parts give a key that misses the header
            if shown := [p["key"] for p in own if p["key"] is not None and (not meets or H("key", p["key"]) == h["hk"][l - 1])]:
                keys[l] = shown[0]
            elif sound:
                keys[l] = made
            if shown := [p["padded"] for p in own if p["padded"] is not None and (not meets or H("digest", p["padded"], None, ("padded",)) == h["hp"][l - 1])]:
                padded[l] = shown[0]
            elif len(frags) > f:
                padded[l] = rebuild(dict([*frags.items()][:f + 1]), P["size"])
        cover = lambda l: pad(s.net, keys[l], P["size"]) * int(s.net.on("pads"))
        pts, z = {l: padded[l] - cover(l) for l in keys if l in padded}, P["zero"][0]
        if len(pts) < 2 * f:
            raise Refused("held")
        vals, zeros = {l: p[:z] for l, p in [*pts.items()][:f + 1]}, {0: vec([0] * (P["size"] - z))} | {l: p[z:] for l, p in [*pts.items()][:2 * f]}
        every = {l: np.concatenate([read(vals, l), read(zeros, l)]) for l in range(1, N + 1)}
        if any(H("digest", every[l] + cover(l), None, ("padded",)) != h["hp"][l - 1] for l in keys):
            return None
        return every, set(keys) | {h["dealer"]}

    @step("B", "headers", "pubs")
    def replay(s, B, headers, pubs):
        """pubs holds pairs of a place and its values. The replay runs on all that came so far. After a finding, new or not, it gives these values, with the lists and results on which it found, to pass them on."""
        s.shut(B, "abort")
        b, before = s.mem["batch"][B], s.mem["found"]
        seen = b.setdefault("pubs", {})
        seen.update({H(j, p): (j, p) for j, p in pubs})
        s.mem["found"], b["why"] = (now := set()), dict(results=[], lists=[])
        try:
            s.judge(B, headers, list(seen.values()))
        finally:
            s.mem["found"] = before | now
        return list(seen.values()) + [(s.j, b["why"])] if now and s.keeps("pass on") else []

    def judge(s, B, headers, pubs):
        """Results come from its own memory and from what all publish. Lists come from what all publish and from the results that name them."""
        b, f, N = s.mem["batch"][B], s.f, s.N
        results = [(l, r) for l in b["results"] for r in s.results(B, l)] + [(l, s.filled(B, l, r)) for _, p in pubs for l, r in p.get("results", ())]
        results = list({H(l, r): (l, r) for l, r in results}.values())
        lists = [x for _, p in pubs for x in p.get("lists", ())] + [(l, *x) for l, r in results for x in r["named"]]
        lists = list({(l, j, H(roots), sig): (j, l, roots, sig) for l, j, roots, sig in lists}.values())
        s.need(read_abort=b["end"] == "abort", recorded_header=all(name_of(s.net, headers[x["d"]]) == x["d"] for x in b["take"]))
        signed = [(j, l) for j, l, roots, sig in lists if s.valid(s.K[j - 1], sig, "vectors", E, *s.tagged(B, l), roots)]
        if s.net.on("two lists in a replay"):
            s.mem["found"] |= {j for j, l in signed if signed.count((j, l)) > 1}
            b["why"]["lists"] += [(l, j, roots, sig) for j, l, roots, sig in lists if signed.count((j, l)) > 1]
        if s.net.on("two results in a replay"):
            valid = [(l, r) for l, r in results if s.vouched(B, l, r)]
            two = [(l, r) for l, r in valid if len({x["sig"] for k, x in valid if (k, x["frm"]) == (l, r["frm"])}) > 1]
            s.mem["found"].update(r["frm"] for _, r in two), b["why"]["results"].extend(two)
        done, dealers = [s.dealt(x, headers[x["d"]], [(j, p[x["d"]]) for j, p in pubs if x["d"] in p]) for x in b["take"]], [x["dealer"] for x in b["take"]]
        if None in done:
            return s.mem["found"].update(i for i, x in zip(dealers, done) if x is None)
        v = {j: extract(s.net, s.P, f, N, dealers, [every[j] for every, _ in done]) for j in range(1, N + 1)}
        proved, replies, true = set.intersection(*(p for _, p in done)), dict(b["replies"]), {}
        if not s.net.on("replay on recorded replies"):
            for level in replies:
                replies[level] = list(read({j: vec(products(s.net, v[j], level, [replies[l] for l in range(1, level)], f)) for j in range(1, 2 * f + 2)}))
        owed = functools.cache(lambda j, level: vectors(s.net, v[j], level, [replies[l] for l in range(1, level)], f, N, j))
        for j, level, roots, sig in lists:
            if all(l in replies for l in range(1, level)) and s.valid(s.K[j - 1], sig, "vectors", E, *s.tagged(B, level), roots) and (j in proved or not s.net.on("sender proved")):
                true[j, level, H(roots)] = roots == [leaf(*x, k) for k, x in owed(j, level).items()]
                if not true[j, level, H(roots)] and s.keeps("finding on a sender"):
                    s.mem["found"].add(j), b["why"]["lists"].append((level, j, roots, sig))
        for level, r in results:
            try:
                s.counts(B, level, r)
            except Refused as e:
                s.net.refused.append((s.name, "replay", e.args[0]))
                continue
            if all(true.get((j, level, H(roots))) for j, roots, _ in r["named"]) or not s.net.on("lists proved"):
                senders = [j for j, _, _ in r["named"]]
                if not same(r["val"], read({j: owed(j, level)[r["frm"]][0] for j in senders})):
                    s.mem["found"].add(r["frm"]), b["why"]["results"].append((level, r))


class Run:
    """The network. It carries messages between members, and each play bends it."""

    def __init__(R, net, N, C):
        R.net, R.N, R.f, R.C = net, N, (N - 1) // 3, sorted(C)
        R.m = dict(enumerate(machines(net, N, C, Member), 1))
        R.K, R.log, R.all, R.good = committee(R.m.values()), Log(net, "log"), list(R.m), [j for j in R.m if j not in C]
        R.log.start(R.K)
        R.key, M = net.secret(1)[0], list(net.stream(net.rng.bytes(32), R.f + 1, "M"))
        gap = net.show(R.key - M[0])
        for j, p in R.m.items():
            p.start(R.K, R.log, (value(M, j), gap + value(M, j)))
            if p.corrupt:
                net.show(p.mem["mask"])
        R.first, R.second, R.list, R.frags, R.sent, R.results, R.votes, R.silent, R.h, R.reply, R.signed, R.lists, R.owed = {}, {}, {}, {}, {}, {}, {}, set(), {}, {}, {}, {}, []

    def live(R, who=None): return [j for j in (R.all if who is None else who) if j not in R.silent]

    def link(R, skip=()):
        for i in R.all:
            for j in R.all:
                if i != j and (i, j) not in skip:
                    R.join(i, j)
        return R

    def offer(R, a, b): return R.m[b].offer(peer=a, start=R.m[a].mem.get("start") or R.m[a].announce())

    def join(R, a, b):
        """A channel from a to b."""
        return (k := R.offer(a, b)) and (c := R.m[a].accept(peer=b, **k)) and R.m[b].finish(peer=a, **c)

    def restart(R, y, files=False):
        """Place y restarts, opens new channels and reads the log again."""
        R.m[y].reborn(files)
        for i in R.all:
            for a, b in ((i, y), (y, i)) if i != y else ():
                R.m[b].mem["frm"].pop(a, None)
                R.join(a, b)
        R.news([y])

    def drop(R, to=None): return R.put("drop", dict(before=R.log.drop), [(R.K[j - 1], R.m[j].timer()) for j in R.good], to)

    def deal(R, i, to=None, seconds=None, d=None):
        """Dealer i deals to the places in to. Lists, fragments and second receipts follow."""
        d = d or R.m[i].deal()
        R.h[d], R.first[d] = R.m[i].mem["dealt"][d]["h"], [(R.K[i - 1], sig) for sig in [R.m[i].own(d=d)] if sig]
        for l in R.live(to):
            if l != i and (sig := R.m[l].receipt(**R.m[i].hand(d, l))):
                R.first[d].append((R.K[l - 1], sig))
        return R.spread(d, seconds)

    def spread(R, d, seconds=None, x=None):
        """x is a list that the dealer signed before."""
        R.list[d], R.second[d], R.frags[d] = [], [], {}
        if len(R.first[d]) < R.N and (x := x or R.m[R.h[d]["dealer"]].enlist(d=d, sigs=R.first[d])):
            R.list[d], R.signed[d], R.lists[d] = x["list"], x["sig"], x
            for l in R.live(seconds):
                if d in R.m[l].mem["held"] and (y := R.m[l].second(d=d, list=x["list"], sig=x["sigs"][l], frags=x["frags"][l], outside=x["outside"])):
                    R.second[d].append((R.K[l - 1], y["sig"]))
                    R.frags[d][l] = y["frags"]
        return d

    def ask(R):
        """Places ask again for dealings that they did not take, first after a read record and then on a timer."""
        for l, timer in [(l, timer) for timer in (False, True) for l in R.live()]:
            for i, x in R.m[l].seeks() if timer else R.m[l].asks():
                for m in (i not in R.silent and R.m[i].redeal(**x)) or ():
                    if sig := R.m[l].receipt(**m):
                        R.first[d := name_of(R.net, m["h"])].append((R.K[l - 1], sig))
                        R.fetch(d, l) if R.list[d] else R.spread(d)

    def fetch(R, d, l):
        """Place l gave its receipt after the list was signed. It asks for the list and its fragments."""
        if (q := R.m[l].wants(d=d)) and (x := R.m[R.h[d]["dealer"]].relist(**q)) and (y := R.m[l].second(d=d, **x)):
            R.second[d].append((R.K[l - 1], y["sig"]))
            R.frags[d][l] = y["frags"]

    def put(R, kind, body, sigs, to=None):
        ok = R.log.put(kind=kind, body=body, sigs=[x for x in sigs if x[1]])
        R.news(to)
        return ok

    def news(R, to=None):
        for j in R.all if to is None else to:
            for kind, body in R.log.recs[R.m[j].mem["at"]:]:
                R.m[j].read(kind=kind, body=body)

    def take(R, ds, said=None, drop=False, to=None):
        """With drop the record claims the last drop of the state for each dealing. The places in to read it at once."""
        sigs = [(R.K[j - 1], R.m[j].finished(h=R.h[d], list=R.list[d], first=R.first[d], second=R.second[d])) for d in ds for j in R.all]
        body = [dict(d=d, list=R.list[d], dealer=(said or {}).get(d, R.h[d]["dealer"]), drop=R.log.drop if drop else R.h[d]["drop"]) for d in ds]
        B = H("batch", len(R.log.recs), body)
        return B if R.put("take", body, sigs, to) else None

    def mend(R, d, l, order=None, first=None):
        """Place l rebuilds its points, or complains and is helped. first gives changed copies of the messages, which come before them."""
        p = R.m[l]
        asked = [(j, R.m[j].give(frm=l, d=d, owner=l, start=b"s", sig=p.sign("part", E, d, l, b"s"))) for j in R.live() if j != l and l in R.m[j].mem["held"].get(d, dict(parts={}))["parts"]]
        late = lambda change: p.late(d=d, start=b"s", parts=[(j, change(m)) for j, m in asked if m], frags=[(j, x[l]) for j, x in R.frags[d].items() if l in x])
        c = first and late(first) or late(dict)
        if c:
            p.helped(h=c["h"], helps=[(j, m) for j in order or R.live() if j != l and (m := R.m[j].help(**c))])
        return c

    def batch(R, dealers=None):
        ds = [R.deal(i) for i in dealers or R.live()[:2 * R.f + 1]]
        B = R.take(ds)
        for d in ds if B else ():
            [R.mend(d, l) for l in R.live() if d not in R.m[l].mem["held"]]
        return B

    def decode(R, obj, who=None, to=None, bend=None):
        for j in R.live(who):
            for k, m in (R.m[j].open(obj=obj) or {}).items():
                if k in R.live(to):
                    R.m[k].point(frm=j, obj=obj, msg=bend(j, k, m) if bend else m)

    def vote(R, B, j, x, level=None):
        if isinstance(x, tuple):
            R.votes.setdefault((x[0], B, level if x[0] == "reply" else None, x[0] == "reply" and H("reply", x[2])), []).append((R.K[j - 1], x[1]))
            if x[0] == "reply":
                R.reply[H("reply", x[2])] = x[2]
            elif j in R.good:
                R.owed += [("hear", dict(B=B, level=l, r=r)) for y in x[2:] for l, r in y]

    def relay(R):
        """Results and values of findings that honest places pass on come to all. The network may hold them back until an abort or a finding is counted."""
        while True:
            R.owed += [x for j in R.live(R.good) for x in R.m[j].tells()]
            if not R.owed:
                return
            kind, m = R.owed.pop(0)
            for j in R.live(R.good):
                x = getattr(R.m[j], kind)(**m)
                if kind == "hear":
                    R.vote(m["B"], j, x, m["level"])

    def level(R, B, level, late=(), collectors=None, record=True, senders=None):
        """One level. Collectors use no vector of the places in late while others suffice."""
        for j in R.live(senders):
            if x := R.m[j].owe(B=B, level=level):
                R.sent[B, level, j] = x
                [R.m[k].collect(B=B, level=level, frm=j, roots=x["roots"], sig=x["sig"], msg=m) for k, m in x["msgs"].items() if k not in R.silent]
        for k in R.live(collectors):
            have = sorted(R.m[k].mem["batch"][B]["vectors"].get(level, {}), key=lambda j: (j in late, j not in R.C, j))
            if r := R.m[k].result(B=B, level=level, senders=have[:2 * R.f + 1]):
                R.results[B, level, k] = r
        return R.fix(B, level) if record else None

    def fix(R, B, level, bend=lambda j, k, r: r):
        for j in R.live():
            for (b, l, k), r in list(R.results.items()):
                if (b, l) == (B, level) and (x := bend(j, k, r)):
                    R.vote(B, j, R.m[j].hear(B=B, level=level, r=x), level)
        for (kind, b, l, r), sigs in list(R.votes.items()):
            if (kind, b, l) == ("reply", B, level) and R.put("reply", dict(batch=B, level=level, root=r), sigs):
                for j in R.live():
                    R.vote(B, j, R.m[j].compare(B=B, level=level)), R.vote(B, j, R.m[j].adopt(B=B, level=level, reply=R.reply[r]))
                return True

    def end(R, B, kind, to=None):
        if kind == "abort":
            R.relay()
        sigs = R.votes.get((kind, B, None, False), []) + [(R.K[c - 1], R.m[c].verdict(kind, B)[1]) for c in R.live(R.C)]
        return R.put(kind, dict(batch=B), sigs, to)

    def audit(R, B):
        R.decode(("coin", B, "audit")), R.decode(("audit", B))
        ok = [R.m[j].audit(B=B) for j in R.live()]
        R.decode(("move", B, 0)), R.decode(("move", B, 1))
        return all(ok)

    def checks(R, B, bend=None):
        R.decode(("coin", B, "check")), R.decode(("ends", B), bend=bend)
        [R.vote(B, j, R.m[j].check(B=B)) for j in R.live(R.good)]

    def through(R, B, late=(), start=1):
        """Audit, levels and check, up to the votes on the verdict."""
        if start == 1:
            R.audit(B)
        ok = all(R.level(B, l, late) and (l > 1 or R.decode(("coin", B, "signs")) or True) for l in range(start, LEVELS + 1))
        if ok:
            R.checks(B)
        return ok

    def use(R, B):
        """The commit, the link and both releases. True if each live honest place decoded all three."""
        objs = ("link", B), ("z", B, 0), ("z", B, 1)
        return bool(R.end(B, "commit") and [R.decode(o) for o in objs] and all(o in R.m[j].mem["got"] for o in objs for j in R.live(R.good)))

    def replay(R, B, strip=lambda j, p: p, who=None, more=lambda j: []):
        """more gives values that only place j is shown. What finders pass on comes to all, until a record names a party or nothing new comes."""
        pubs = [(j, strip(j, p)) for j in R.live(who) if (p := R.m[j].publish(B=B))]
        before, given, passed = set(R.log.named), {H(x) for x in pubs}, [x for j in R.live(R.good) for x in R.m[j].replay(B=B, headers=R.h, pubs=more(j) + pubs) or ()]
        while R.name() == before and (new := {H(x): x for x in passed if H(x) not in given}):
            given |= set(new)
            passed = [x for j in R.live(R.good) for x in R.m[j].replay(B=B, headers=R.h, pubs=list(new.values())) or ()]
        return R.name()

    def name(R):
        """Records that identify. It gives the places that the log names."""
        R.relay()
        for i in R.all:
            sigs = [(R.K[j - 1], R.m[j].accuse(i=i)) for j in R.live(R.good)] + [(R.K[c - 1], R.m[c].sign("identify", E, i)) for c in R.live(R.C) if i not in R.C]
            if i not in R.log.named:
                R.put("identify", i, sigs)
        return R.log.named

    def framed(R): return bool(R.name() - set(R.C))

    def falls(R):
        [R.m[c].expose() for c in R.C]
        return R.net.falls()
