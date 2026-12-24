"""The parties of proved_passage_inputs.py (proofs/simplex-lists.md, section 10).

The chain is that of _lists_chain.py, with labels in the bodies of turns and rule 1 of specs/proved-lists.md. The tests of Table E and their order are played as code.
Signatures, hashes, Register and both aggregates are ideal. A key that Register refuses stands for a key with a short matrix, and gives a true turn the label of zeros.
Of the records of Simplex's engine a node keeps the newest notarization and finalization of the running epoch, and older ones count as pruned. Each test that a play drops has a name, and the other tests refuse as "base".
"""
import _lists_chain as chain
from _lists_chain import *

ZEROS, BOUND, A, B, C = bytes(64), 2, "v01", "v02", "v03"
def rest(b): return Hx(b"data", b"\2" + H(b["items"], b["next"], b["payload"]))
def body(label, r): return Hx(b"data", b"\0" + label + r)
def head(b): return u(b["height"]) + b["parent"] + b["dom"] + (D(b["next"]) if b["next"] else NONE) + body(b["label"], rest(b))
chain.head = head      # the nodes and the network of the base read this form of header


class Ideal(Net):
    """Registration and the two aggregates. A proof exists only if each signature passed, and the form on entries binds no count of repeats (specs/unregistered-keys.md, section 8)."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.short, n.lists, n.proofs = set(), {}, set()

    def register(n, K):
        keys = tuple(pk for _, pk in K)
        if len(set(keys)) < len(keys) or set(keys) & n.short:
            return ZEROS, None
        text = u(len(keys), 4) + flow(116, "description", keys)
        n.lists[text] = keys
        return flow(64, "label", text), text

    def name(n, *x): return flow(48, "proof", *x)
    def each(n, text, pairs): return n.name("each", text, pairs)
    def any(n, entries): return n.name("any", sorted(set(entries)))

    def prove(n, name, entries, sigs):
        if all(n.valid(pk, s, mu(pk, m)) for (pk, m), s in zip(entries, sigs, strict=True)):
            n.proofs.add(name)
        return name


def size(text): return num(text[:4])
def wide(N): return (N + 7) // 8
def bitmap(N, who): return sum(1 << j for j in who).to_bytes(wide(N), "little")
def bits(N, claim): return [j for j in range(8 * wide(N)) if claim[2 + j // 8] >> j % 8 & 1]
def pairs(dom, who, bod, ctx=b""): return [(j, framed(ctx, message(dom, j, bod))) for j in who]
def said(h, proof, length=L): return vote(2, height(h) // length, proof[1], proof[2], digest(h)) if proof[0] == "fin" else attest(h)


def check_claim(net, text, dom, bod, least, claim):
    N = size(text)
    if len(claim) < 2 + wide(N) or num(claim[:2]) != N:
        return False
    who, proof = bits(N, claim), claim[2 + wide(N):]
    return 1 <= least <= len(who) and who[-1] < N and proof in net.proofs and proof == net.each(text, pairs(dom, who, bod))


def claim_on(net, K, dom, bod, lst):
    text, who = net.register(K)[1], [j for j, _ in lst]
    ps = pairs(dom, who, bod)
    return u(len(K), 2) + bitmap(len(K), who) + net.prove(net.each(text, ps), [(K[j][1], m) for j, m in ps], [s for _, s in lst])


def any_on(net, K, dom, bod, lst, N=None, marks=None, ctx=b""):
    es = [(K[j][1], m) for j, m in pairs(dom, [j for j, _ in lst], bod, ctx)]
    return u(N or len(K), 2) + bitmap(len(K), marks or [j for j, _ in lst]) + net.prove(net.any(es), es, [s for _, s in lst])


class Voter(Node):
    """A node on a chain with labels. It keeps lists, and may store claims in their place. A lax node runs a chain that tests no label above its start."""

    lax, evidence = False, False

    def launch(s, block, R):
        """The operator names this block as a launch. A node that refuses it does not start."""
        true = block["label"] == s.net.register(block["next"])[0] != ZEROS
        try:
            s.need(the_label_of_a_launch=true) if block["height"] else base(true)
        except Refused as e:
            return s.net.refused.append((s.name, "launch", e.args[0]))
        super().launch(block, R)
        s.d.update(kept={}, claims={}, heads={}, offered=set(), engine={})      # kept is the archive of lists

    def test(s, st, up, block):
        out = super().test(st, up, block)
        base(bool(block["next"]) == bool(block["label"]))
        if block["next"] and not s.lax:
            s.need(rule_one=block["label"] == s.net.register(block["next"])[0])
        return out

    def accept(s, dom, block, proof):
        if super().accept(dom=dom, block=block, proof=proof):
            h = s.d["heads"][digest(head(block))] = head(block)
            s.d["kept"].setdefault((digest(h), proof[0]), proof)      # the archive keeps the first list of a kind
            if proof[0] == "fin" and h == s.top():
                s.d["engine"]["fin"] = height(h) // L, proof
            return True

    def finalize(s, **m):
        out = super().finalize(**m)
        if out:
            s.d["engine"]["not"] = m["epoch"], ("not", m["view"], m["pview"], m["lst"])
        return out

    def enter(s, header, K, lst):
        if super().enter(header=header, K=K, lst=lst):
            s.d["kept"][digest(header), "att"], s.d["heads"][digest(header)] = ("att", lst), header
            return True

    @step("header")
    def abroad(s, header):
        """The game lets a member attest any header of another domain."""
        base(domain(header) != s.d["dom"])
        return s.signs(s.d["dom"], attest(header))

    @step("message")
    def other(s, message):
        """Another protocol, under its own context string (Table B)."""
        return s.place(s.d["dom"])[1], sign(s.net, s.keys["run"], message, b"other")

    @step("header", "proof", "description?")
    def store(s, header, proof, description=None):
        dom, at = domain(header), (digest(header), proof[0])
        if not s.keeps("a result is a stored claim"):
            s.d["offered"].add(at)
        base(dom in s.d["terms"] and proof[0] in ("fin", "att"))
        K = s.d["terms"][dom][1]
        s.need(a_final_header=header in s.d["taken"][dom])
        text = description if description and not s.keeps("its own description") else s.net.register(K)[1]
        base(text)
        least = quorum(K) if s.keeps("T at the store") else 1
        s.need(the_turn_carries_the_label=s.d["blocks"][dom]["label"] == flow(64, "label", text), the_claim_is_checked=lambda: check_claim(s.net, text, dom, said(header, proof), least, proof[-1]))
        s.d["claims"][at] = proof
        return True

    @step()
    def prune(s):
        """It drops lists from its archive."""
        top = height(s.top())
        for at in list(s.d["kept"]):
            h = s.d["heads"][at[0]]
            end = [height(x) for x in s.d["taken"][domain(h)] if is_turn(x) and domain(h) != s.d["dom"]]
            ended = any(last(height(x)) and height(x) // L == height(h) // L for x in s.d["taken"][domain(h)])
            stay = [at not in s.d["claims"] and s.keeps("a claim is stored"), not ended and s.keeps("the running epoch stays"), last(height(h)) and s.keeps("last heights stay"),
                    s.evidence and not (end and top - end[0] > BOUND) and s.keeps("evidence stays")]
            if not any(stay):
                proof = s.d["kept"].pop(at)
                if not s.keeps("the engine keeps its record") and s.d["engine"].get("fin") == (height(h) // L, proof):
                    del s.d["engine"]["fin"]
        return True

    @step()
    def resend(s):
        """At a timeout the engine of the running epoch sends the best certificate in hand again (specs/commonware-interface.md, section 1)."""
        held = [x for kind in ("fin", "not") for e, x in [s.d["engine"].get(kind, (None, None))] if e == (height(s.top()) + 1) // L]
        base(held)
        return max(held, key=lambda x: x[1])      # of one view, the finalization

    @step("digest", "kind", "interval")
    def prove(s, digest, kind, interval):
        """Member (h + m) mod N proves after m intervals with no result. The interval comes from its own timer."""
        at = digest, kind
        base(at in s.d["kept"])
        h, proof = s.d["heads"][digest], s.d["kept"][at]
        K = s.d["terms"][domain(h)][1]
        base([n for n, _ in K].index(s.name) == (height(h) + interval) % len(K) and at not in s.d["claims" if s.keeps("a result is a stored claim") else "offered"])
        return proof[:-1] + (claim_on(s.net, K, domain(h), said(h, proof), proof[-1]),)

    @step("digest", "kind")
    def serve(s, digest, kind):
        """It serves from its archive and its claims, and not from the records of the engine."""
        return s.d["kept"].get((digest, kind)), s.d["claims"].get((digest, kind))


class Both(Reader):
    """The client on proofs and on lists. d is its record, disk its store, and out what it has handed on."""

    def __init__(s, net, name, turn, opening=None, K=None, word=True, label=None):
        super().__init__(net, name)
        assert word or not opening
        s.d = dict(first=turn, L=L, word=word, proofs=None, lists=None, entered=[], took=[], term=[])
        if opening:      # label comes from its source, and the opening is a message
            s.label = label
            s.begin(opening=opening)
        else:
            s.d["lists"] = s.start(turn, K, L)
        s.out = []
        s.took(turn)

    @step("opening")
    def begin(s, opening):
        s.need(the_label_of_its_source=opening[0] == s.label)
        s.d["proofs"] = s.open(s.d["first"], *opening, s.d["L"])

    def open(s, turn, label, r, text, length):
        base(is_turn(turn) and label != ZEROS and body(label, r) == turn[152:] and text in s.net.lists and flow(64, "label", text) == label and 1 <= size(text) <= 1024)
        return dict(h=height(turn), at=height(turn), dom=digest(turn), text=text, L=length)

    def start(s, turn, K, length):
        base(length >= 2 and 1 <= len(K) <= 1024 and len(dict(K)) == len(K) and is_turn(turn) and D(K) == names(turn))
        return dict(h=height(turn), at=height(turn), dom=digest(turn), K=K, L=length)

    def took(s, h, write=True, term=None):
        """term is the domain in which a step was taken, and nothing for a turn. An older header has that of the header above it."""
        if h:
            s.d["took"].append(h)
            s.d["term"].append(term)
        if write:
            s.disk = copy.deepcopy(s.d)
        s.out += [h] if h else []
        return True

    def restart(s):
        s.d = copy.deepcopy(s.disk)
        for x in (s.d["proofs"], s.d["lists"]):
            if x and not s.keeps("the height is kept"):      # a start takes the height of the turn
                x["h"] = x["at"]

    def shown(s, h, proof, turn=False):
        p = s.d["proofs"]
        base(p and len(h) == 200 and domain(h) == p["dom"])
        N = size(p["text"])
        least = N - (N - 1) // 3 if turn or proof[0] == "fin" else proof[1]
        base(least > (N - 1) // 3 and check_claim(s.net, p["text"], p["dom"], said(h, proof, p["L"]), least, proof[-1]))
        return p

    @step("header", "proof")
    def take(s, header, proof):
        p = s.shown(header, proof)
        base(height(header) > p["h"] and not is_turn(header))
        p["h"] = height(header)
        return s.took(header, s.keeps("a step is stored first"), p["dom"])

    @step("header", "claim", "opening")
    def turn(s, header, claim, opening):
        p = s.shown(header, ("att", claim), True)
        base(header != s.d["first"])
        s.d["proofs"] = s.open(header, *opening, p["L"])
        return s.took(header, s.keeps("a turn is stored first"))

    @step("header", "proof")
    def list_step(s, header, proof):
        x = s.d["lists"]
        base(x and len(header) == 200 and domain(header) == x["dom"] and height(header) > x["h"] and not is_turn(header))
        base(check(s.net, x["K"], x["dom"], said(header, proof, x["L"]), quorum(x["K"]), proof[3]) if proof[0] == "fin" else s.passes(x["K"], x["dom"], header, proof))
        x["h"] = height(header)
        return s.took(header, s.keeps("a step is stored first"), x["dom"])

    @step("header", "lst", "K")
    def list_turn(s, header, lst, K):
        x = s.d["lists"]
        base(x and header != s.d["first"] and s.passes(x["K"], x["dom"], header, ("att", lst), quorum(x["K"])))
        s.d["lists"] = s.start(header, K, x["L"])
        s.d["entered"].append(header)
        return s.took(header, s.keeps("a turn is stored first"))

    @step("header", "label", "rest", "claim", "K", "description?", "length?")
    def passage(s, header, label, rest, claim, K, description=None, length=None):
        d, p = s.d, s.d["proofs"]
        base(p and (len(header), len(label), len(rest)) == (200, 64, 48) and header != d["first"])
        if not s.keeps("tests before the end"):
            d["proofs"] = None
        text = description if description and not s.keeps("the description of the record") else p["text"]
        f = (size(text) - 1) // 3
        least = size(text) - f if s.keeps("T at the passage") else f + 1
        s.need(it_names_the_domain=domain(header) == p["dom"], the_label_is_zeros=label == ZEROS, the_body_opens=body(label, rest) == header[152:],
               a_claim_at_the_passage=lambda: check_claim(s.net, text, p["dom"], attest(header), least, claim))
        d["lists"] = s.start(header, K, length if length and not s.keeps("L of the record") else d["L"])
        d["proofs"] = None if s.keeps("the passage ends proofs") else p
        if not s.keeps("the first turn stays"):
            d["first"] = header
        return s.took(header, s.keeps("the passage is stored first"))

    @step("turn", "opening", "length?")
    def back(s, turn, opening, length=None):
        d, x = s.d, s.d["lists"]
        base(x and turn in d["took"])
        if not s.keeps("tests before the end"):
            d["lists"] = None
        s.need(the_word_on_rule_one=d["word"], the_newest_turn=digest(turn) == x["dom"], entered_by_Turn=turn in d["entered"])
        d["proofs"] = s.open(turn, *opening, length if length and not s.keeps("L of the record") else d["L"])
        if s.keeps("the height is kept"):
            d["proofs"]["h"] = x["h"]
        d["lists"] = None if s.keeps("the return ends lists") else x
        if not s.keeps("the first turn stays"):
            d["first"] = turn
        return s.took(None, s.keeps("the return is stored first"))

    @step("header")
    def older(s, header):
        above = [t for x, t in zip(s.d["took"], s.d["term"]) if parent(x) == digest(header) and x != s.d["first"]]
        base(len(header) == 200 and above)
        hand = [None] + [x["dom"] for x in (s.d["proofs"], s.d["lists"]) if x]
        s.need(from_a_turn_or_the_term_in_hand=any(t in hand for t in above), the_first_turn_is_taken_once=header != s.d["first"])
        return s.took(header, term=min(above, key=lambda t: hand.index(t) if t in hand else len(hand)))


class Keyed(Client):
    """The client on lists with a claim of the form for unregistered keys in the place of each list."""

    def claimed(s, h, proof, turn, keys=None, body=None, context=None, who=None):
        K, claim = s.K, proof[-1]
        base(len(h) == 200 and domain(h) == s.dom and len(claim) >= 2 + wide(len(K)))
        N, marks = num(claim[:2]), bits(len(K), claim)
        s.need(N_is_that_of_K=N == len(K), no_bit_from_N_on=all(j < len(K) for j in marks))
        N = len(K) if s.keeps("the count from K") else N
        f = (N - 1) // 3
        count = N - f if turn or proof[0] == "fin" else proof[1]
        base(f < count <= N - f)
        s.need(enough_bits=len(marks) >= count)
        who = who if who and not s.keeps("one entry for each bit") else marks
        keys = keys if keys and not s.keeps("keys from K") else [pk for _, pk in K]
        bod = body if body and not s.keeps("the body is formed") else said(h, proof)
        ctx = context if context and not s.keeps("the empty context") else b""
        held = [j for j in who if j < len(keys)]
        s.need(a_key_for_each_bit=held == who)      # with this test dropped, the client skips a bit for which it holds no key
        es = [(keys[j], m) for j, m in pairs(s.dom, held, bod, ctx)]
        base(es and claim[2 + wide(len(K)):] in s.net.proofs and claim[2 + wide(len(K)):] == s.net.any(es))

    @step("header", "proof", "keys?", "body?", "context?", "who?")
    def take(s, header, proof, **copies):
        s.claimed(header, proof, False, **copies)
        base(height(header) > s.h and not is_turn(header))
        s.h = height(header)
        s.took.append(header)
        return True

    @step("header", "claim", "K")
    def turn(s, header, claim, K):
        s.claimed(header, ("att", claim), True)
        base(D(K) == names(header))
        s.h, s.K, s.dom = height(header), K, digest(header)
        s.took.append(header)
        return True


class Labelled(World):
    """The network. short makes one post of the term a key that Register refuses, and lie is a false label for the launch or the next turn."""

    short, above_genesis = False, False

    def __init__(w, net, N=4, bad=(0,), lie=None):
        w.lie = lie
        super().__init__(net, N, bad, make=Voter)
        w.lie = None

    def block(w, up, items=(), nxt=None, payload=(), **more):
        p = up and head(up)
        b = dict(height=height(p) + 1 if p else 0, parent=digest(p) if p else NONE, dom=(digest(p) if is_turn(p) else domain(p)) if p else NONE, items=tuple(items), next=nxt, payload=payload,
                 label=(w.lie or w.net.register(nxt)[0]) if nxt else b"")
        if up is None and w.above_genesis:      # a start at a turn whose parent field the launcher picks: a rival of the first block above the start
            w.below = head(dict(b, height=L, next=None, label=b""))
            w.heads[digest(w.below)] = w.below
            b.update(height=L - 1, parent=digest(w.below))
        b.update(more)
        w.heads[digest(head(b))] = head(b)
        return b

    def posts(w, who=None):
        out = super().posts(who)
        if w.short:
            w.net.short.add(out[-1][2])
        return out

    def opening(w, b): return b["label"], rest(b), w.net.register(b["next"])[1]

    def off(w, h):
        """The judge: no links join the header to the newest one that honest nodes have taken as final, or to the launch if there is none."""
        x, y = sorted((h, head(w.path[-1])), key=height)
        while y and height(y) > height(x):
            up = w.heads.get(parent(y))
            y = up if up and follows(up, y) else None
        return x != y

    def client(w): return Both(w.net, "client", w.z, w.opening(w.genesis), label=w.net.register(w.genesis["next"])[0])
    def fin_claim(w, K, b): p = w.fins[digest(head(b))]; return p[:3] + (claim_on(w.net, K, b["dom"], said(head(b), p), p[3]),)

    def epoch(w, short=False, late=False, lie=None):
        """A term of one epoch. If late, A and B pass the turn, C lags, and its old key is read. It gives the turn, the old committee and the list."""
        w.short, K = short, w.K
        ok = w.grow(w.posts())
        while ok and not last(w.path[-1]["height"]):
            w.lie = lie
            ok = w.grow()
        w.lie = None
        if not ok:
            return None
        lst = w.turn(enter=[A, B] if late else None)
        if late:
            w.net.tell(w.n[C].keys["run"])
        return w.path[-1], K, lst

    def known(w, K, dom, bod, count): return w.gather(K, dom, bod, [], None, count)

    def across(w, c, t, **more):
        b, K, lst = t
        return c.passage(**{**dict(header=head(b), label=b["label"], rest=rest(b), claim=claim_on(w.net, K, b["dom"], attest(head(b)), lst), K=b["next"]), **more})


class Above(Labelled): above_genesis = True
