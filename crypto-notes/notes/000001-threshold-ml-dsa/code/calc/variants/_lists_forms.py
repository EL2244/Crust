"""Parties for Tables A to C of proofs/simplex-lists.md, on top of the base in _lists_chain.py. Each test that a play drops has a name, and most other tests refuse as base."""
from _lists_chain import *

ZERO, BOUND, QUIET = bytes(32), 2, 2      # QUIET is W on a chain with signed seeds


class Varve:
    """Ideal seeds, with no session. A table is a random string. A node that holds it adds a field to its notarize and nullify votes, tests the fields of others and opens the seed of a view with a row.
    Fields are a record of the votes that carry one, and each vote under a key that the adversary knows can carry one. A broken service gives the seed that the adversary sets."""

    def __init__(v, net): v.net, v.key, v.forced, v.fields = net, net.rng.bytes(32), None, set()
    def passes(v, root, K, lst): return all((root, x) in v.fields or v.net.sks.get(K[i][1]) in v.net.close() for i, x in lst)
    def true(v, root, e, view): return v.net.F(v.key, root, e, view)

    def open(v, root, e, view):
        v.net.tell(v.true(root, e, view))
        return v.forced or v.true(root, e, view)


class Seeded:
    def finalized(s, K, dom, h, proof):
        (_, v, pv, lst, seed), more, e = proof[:5], dict(proof[5:]), height(h) // L
        if more.get("kind") == 2:
            s.need(kind_two_is_refused=False)
            return check(s.net, K, dom, vote(2, e, v, pv, digest(h)), quorum(K), lst)
        if "seeds" in more:      # one seed for each vote, and the reader keeps the one of them that the sender names
            s.need(one_seed_in_a_list=False)
            return len(lst) == len(more["seeds"]) == quorum(K) and seed in more["seeds"] and rising([i for i, _ in lst]) and all(len(x) == 32 and check(s.net, K, dom, vote(11, e, v, pv, digest(h), x), 1, (y,)) for x, y in zip(more["seeds"], lst))
        return len(seed) == 32 and check(s.net, K, dom, vote(11, e, v, pv, digest(h), seed), quorum(K), lst)


class Member(Node):
    """A node with the duties of Table B. service is the copy of the running key that another protocol holds, and app holds what its application computed."""

    context = b"service"      # the string of the other protocol

    def __init__(s, net, name, **k):
        super().__init__(net, name, **k)
        s.service, s.filed, s.app, s.note_ = [], [], {}, dict(reached=-1, drawn=None)      # note_ lies in the key store
        s.id_sk, net.__dict__.setdefault("ids", {})[name] = net.pair("sig")

    def settle(s, turn, K):
        s.d["reached"], stays = s.note_["reached"], s.note_["drawn"] == digest(turn) and s.keys.pop("next", None)
        super().settle(turn, K)
        s.keys.update({"next": stays} if stays else {})
        s.note_["reached"] = s.d["reached"]
        s.service += [x for x in [s.keys.get("run")] if x and x not in s.service]
        if not s.keeps("a service stores no key"):
            s.filed = list(dict.fromkeys(s.filed + s.service))

    def erased(s, sk, rule="services erase"):
        if s.keeps(rule):
            s.service, s.filed = [x for x in s.service if x != sk], [x for x in s.filed if x != sk]

    def wipe(s):
        """The key store is lost, and the process starts again."""
        s.keys, s.note_, s.service = {}, dict(reached=-1, drawn=None), []

    def lose(s, early=True):
        """The erasure of the rule on restarts. The process starts again, and the service takes the key before the test that erases it, or finds none after it. A play that needs the empty chain store calls launch or walk next."""
        s.service = [s.keys["run"]] if early else []
        s.erased(s.keys.pop("run"), "a restart erases at services")

    def secrets(s): return [x for x in s.keys.values() if x] + s.service + s.filed

    @step("seed")
    def install(s, seed):
        base(not s.keys)
        s.keys["offer"] = seed
        return True

    @step("seed?")
    def post(s, seed=None):
        s.need(posts_are_fresh=seed is None)
        if seed:
            s.keys["next"] = seed
        s.note_["drawn"] = s.d["dom"]
        return Node.post(s)

    @step("seed?")
    def offer(s, seed=None):
        s.need(offers_are_fresh=seed is None)
        s.keys["offer"] = seed or s.draw()
        return public(s.keys["offer"])

    @step("dom")
    def confirm(s, dom):
        base("offer" in s.keys and len(dom) == 48)
        s.need(the_domain_of_a_word=dom == s.d["dom"])
        word = (s.name, public(s.keys["offer"]), dom)
        return word + (s.net.sign(s.id_sk, "word", word),)

    @step()
    def withdraw(s):
        word = (s.name, public(s.keys.pop("offer")), s.d["dom"])
        return word + (s.net.sign(s.id_sk, "withdrawn", word),)

    @step("number", "entries")
    def approve(s, number, entries):
        """Approve of the rules of terms. Node and operator both test the number and running keys, and one name drops such a test at both."""
        st = s.newest()
        base((not st["change"] or number > st["change"][0]) and all(pk == public(s.keys.get("offer") or b"") for n, pk in entries if pk and n == s.name))
        s.need(a_bound_on_the_number=number <= height(s.top()) + 1, no_running_key_elsewhere=all(a == n for n, pk in entries for a, b in st["K"] if b == pk))
        return s.signs(s.d["dom"], b"\6" + change_digest(number, entries)) + (s.d["dom"],)

    @step("header")
    def engine(s, header):
        """The aggregation engine, set to attest."""
        s.need(the_engine_attests_final_headers=header in s.d["taken"][s.d["dom"]])
        return s.signs(s.d["dom"], attest(header))

    @step("purpose", "height", "body?")
    def item(s, purpose, height, body=None):
        if body is None or s.keeps("the kind is formed"):
            base((purpose, height) in s.app)
            body = item_body(s, purpose, height, s.app[purpose, height])
        return s.signs(s.d["dom"], body)

    @step("message", "context?", "framed?", "mu?")
    def other(s, message, context=None, framed=None, mu=None):
        base(s.service)
        sk = s.service[-1]
        if mu and not s.keeps("no mu"):
            return s.net.sign(sk, mu)
        if framed and not s.keeps("no framed message"):
            return s.net.sign(sk, H("mu", public(sk), framed))
        context = s.context if context is None or s.keeps("the context is fixed") else context
        s.need(the_context_is_not_empty=context != b"")
        return sign(s.net, sk, message, context)


def item_body(s, purpose, n, value):
    name = purpose.encode().ljust(16 if s.keeps("the purpose has a fixed width") else 0, b"\0")
    return b"\4" + u(n) + Hx(b"data", (name if s.keeps("the purpose is hashed") else b"") + value)


class Operator(Party):
    """It reads the public state of its node, tests a change, and lets the approval leave."""

    def __init__(s, node):
        super().__init__(node.net, "operator of " + node.name)
        s.node, s.tested, s.seen, s.dead = node, {}, {}, set()

    @step("word")
    def hear(s, word):
        base(s.net.valid(s.net.ids.get(word[0]), word[3], "withdrawn", tuple(word[:3])))
        s.dead.add(tuple(word[:3]))

    @step("number", "entries", "words")
    def review(s, number, entries, words):
        st = s.node.newest()
        said = [x[:3] for x in words if s.net.valid(s.net.ids.get(x[0]), x[3], "word", tuple(x[:3]))]
        for n, pk in [x for x in entries if x[1]]:
            terms = [d for a, b, d in said if (a, b) == (n, pk)]
            s.need(the_owner_confirms=bool(terms), a_word_of_this_term=not terms or st["dom"] in terms, not_withdrawn=(n, pk, st["dom"]) not in s.dead, no_running_key_elsewhere=all(a == n for a, b in st["K"] if b == pk))
        base(not st["change"] or number > st["change"][0])
        s.need(a_bound_on_the_number=number <= height(s.node.top()) + 1)
        s.tested[number, entries], s.seen[number, entries] = st["dom"], set(s.dead)
        return True

    @step("number", "entries")
    def release(s, number, entries):
        base((number, entries) in s.tested)
        out = s.node.approve(number=number, entries=entries)
        base(out)
        s.need(the_tested_domain=out[2] == s.tested[number, entries], not_withdrawn_since=not any((n, pk, out[2]) in s.dead - s.seen[number, entries] for n, pk in entries))
        return out


class Installer(Party):
    kept = ()

    @step("seed?")
    def hand(s, seed=None):
        s.need(first_keys_are_fresh=seed is None)
        sk = seed or s.net.pair("sig")[0]
        s.kept = () if s.keeps("the installer keeps no copy") else (sk,)
        return sk


class Host(Party):
    """It runs one node, keeps a backup and can put it back."""

    def __init__(s, net, node):
        super().__init__(net, "host of " + node.name)
        s.node = node

    def backup(s): s.copy = copy.deepcopy((s.node.d,) + (({}, dict(reached=-1, drawn=None)) if s.keeps("no backup of keys") else (s.node.keys, s.node.note_)))
    def restore(s): (s.node.d, s.node.keys, s.node.note_), s.node.service = copy.deepcopy(s.copy), []


class SeedNode(Seeded, Member):
    def __init__(s, net, name, varve=None, start=0, rows=9, **k):
        super().__init__(net, name, **k)
        s.varve, s.tables, s.owed, s.start, s.rows = varve, {}, set(), start, rows      # the height of the launch and the plan, which is here the last row, come from the operator

    def launch(s, block, R):
        """A start on an empty chain store, with no table."""
        s.tables, s.owed = {}, set()
        super().launch(block, R)

    def plan(s, told): return s.rows if s.keeps("the plan comes from the start") else told

    def root(s, dom, e, view):
        """The first final block of the epoch before that names a root fixes the table. It gives the root if the view has a row. No vote leaves without the blocks and the table."""
        s.place(dom)
        at, found = [digest(h) for h in s.d["taken"][dom] | {s.d["terms"][dom][0]} if height(h) == e * L - 1], None
        for _ in range(max(s.start + 1, e * L - QUIET), e * L):
            b = s.d["blocks"].get(at[0]) if at else None
            s.need(it_holds_the_epoch_before=b)
            if not b:
                break
            at, found = [b["parent"]], b["payload"][1:] if b["payload"][:1] == ("root",) else found
        if found:
            s.need(it_waits_for_the_table=found[0] in s.tables)
            return found[0] if view <= s.plan(found[1]) else None

    @step("block")
    def below(s, block):
        base(any(b["parent"] == digest(head(block)) for b in s.d["blocks"].values()))
        s.d["blocks"][digest(head(block))] = block

    @step("dom", "view", "pview", "block", "up", "skips", "shown")
    def notarize(s, **m):
        b = m["block"]
        quiet, named = b["height"] % L >= L - QUIET, b["payload"][:1] == ("root",)
        base(not (quiet and b["items"]) and (quiet or not named))
        s.need(the_root_is_signed=lambda: not named or s.certified(m["dom"], m["up"], b), the_voter_holds_the_table=not named or b["payload"][1] in s.tables)
        dom, e, pview, shown = m["dom"], b["height"] // L, m["pview"], m["shown"]
        root = s.root(dom, e, m["view"])
        [s.fields(dom, e, pview + 1 + j, x) for j, x in enumerate(m["skips"])]
        if pview and shown and shown[0] == "not":
            s.fields(dom, e, pview, shown[2])
        return s.sent(root, Node.notarize(s, **m))

    @step("dom", "epoch", "view")
    def nullify(s, dom, epoch, view): return s.sent(s.root(dom, epoch, view), s.cast(dom, 1, epoch, view))

    def sent(s, root, out):
        if out and root in s.tables:
            s.varve.fields.add((root, out[1]))
        return out

    def fields(s, dom, e, view, lst):
        """The test of fields on a list of notarize or nullify votes, which only a holder of the table can make."""
        root, K = s.root(dom, e, view), s.d["terms"][dom][1]
        s.need(no_vote_is_taken_untested=not root or root in s.tables)
        base(root not in s.tables or lst and all(0 <= i < len(K) for i, _ in lst) and s.varve.passes(root, K, lst))

    def notarized(s, dom, e, view, pview, p, lst):
        super().notarized(dom, e, view, pview, p, lst)
        s.fields(dom, e, view, lst)

    @step("table")
    def fetch(s, table): s.tables[H("root", table)] = table

    @step()
    def serve(s): return [s.tables[x] for x in s.owed]

    @step("root", "told")
    def certify(s, root, told):
        """A member of the next committee that holds the table signs its root with chain, epoch and plan under its long-term key. It then owes the table to all."""
        e, st = (height(s.top()) + 1) // L, s.newest()
        base(root in s.tables and s.name in dict(next_committee(st, e, s.d["R"]) or st["K"]))
        s.owed.add(root)
        return s.name, s.net.sign(s.id_sk, "root", s.d["dom"], e + 1, s.plan(told), root)

    def certified(s, dom, up, b):
        """T members of the next committee have signed the root for this chain, epoch and plan."""
        base(digest(up) in s.d["state"])
        e, st, (_, root, told, sigs) = b["height"] // L, s.d["state"][digest(up)], b["payload"]
        K = next_committee(st, e, s.d["R"]) or st["K"]
        return len({n for n, x in sigs if n in dict(K) and s.net.valid(s.net.ids.get(n), x, "root", dom, e + 1, s.plan(told), root)}) >= quorum(K)

    def clash(s, a, b):
        as_two = lambda x: (2,) + x[1:] if x[0] == 11 and s.keeps("eleven in the journal") else x
        return super().clash(as_two(a), as_two(b))

    @step("dom", "epoch", "view", "pview", "payload", "lst", "seed?", "opening?")
    def finalize(s, dom, epoch, view, pview, payload, lst, seed=None, opening=None):
        s.notarized(dom, epoch, view, pview, payload, lst)
        root, at = s.root(dom, epoch, view), view
        if seed is None or s.keeps("the seed is formed"):
            if opening and not s.keeps("the seed of this view"):
                s.notarized(dom, epoch, *opening)
                at = opening[0]
            s.need(zeros_only_with_no_row=not root or root in s.tables)
            seed = s.varve.open(root, epoch, at) if root in s.tables else ZERO
        return s.cast(dom, 11, epoch, view, pview, payload, seed) + (seed,)

    @step("dom", "epoch", "view", "pview", "payload", "lst")
    def plain(s, dom, epoch, view, pview, payload, lst):
        """A call for kind 2, which signs through the journal or past it."""
        s.need(no_kind_two_is_signed=False)
        s.notarized(dom, epoch, view, pview, payload, lst)
        return s.cast(dom, 2, epoch, view, pview, payload) if s.keeps("kind two in the journal") else s.signs(dom, vote(2, epoch, view, pview, payload))

    @step("epoch", "view", "pview", "payload", "votes")
    def collect(s, epoch, view, pview, payload, votes):
        dom, filed, seen = s.d["dom"], {}, set()
        K = s.d["terms"][dom][1]
        for i, sig, seed in votes:
            if i not in seen and len(seed) == 32 and check(s.net, K, dom, vote(11, epoch, view, pview, payload, seed), 1, ((i, sig),)):
                seen.add(i)
                filed.setdefault(seed if s.keeps("votes are filed under the seed") else None, []).append((i, sig, seed))
        full = [sorted(x)[:quorum(K)] for x in filed.values() if len(x) >= quorum(K)]
        base(full)
        return "fin", view, pview, tuple(x[:2] for x in full[0]), full[0][-1][2]


class Walker(Client):
    """A client that also reads older headers, items and evidence. terms holds what it has entered, with the height at which each term ended."""

    kind = 2

    def __init__(s, net, name, turn, K, purpose="roots", lasting=False):
        super().__init__(net, name, turn, K)
        s.terms, s.purpose, s.lasting = {s.dom: [K, None]}, purpose, lasting

    def enter(s, header, proof, K):
        old = s.dom
        if s.turn(header=header, proof=proof, K=K):
            s.terms[old][1], s.terms[s.dom] = height(header), [K, None]
            return True

    def term(s, dom, turn, K, rule):
        if dom not in s.terms:
            s.need(**{rule: False})
            base(turn and digest(turn) == dom and D(K) == names(turn))
        return s.terms.get(dom, [K, None])

    @step("header")
    def older(s, header):
        above = [x for x in s.took if parent(x) == digest(header)]
        s.need(parent_digest=bool(above), none_below_the_first_turn=not above or any(x != s.took[0] for x in above))
        s.took.append(header)
        return True

    @step("dom", "height", "value", "lst", "turn?", "K?")
    def item(s, dom, height, value, lst, turn=None, K=None):
        K, end = s.term(dom, turn, K, "the reader's term")
        s.need(a_count_above_f=len(lst) > faults(K), T_for_a_term_that_it_left=end is None or len(lst) == quorum(K), T_against_leaks=not s.lasting or len(lst) == quorum(K))
        base(check(s.net, K, dom, item_body(s, s.purpose, height, value), len(lst), lst))
        return True

    @step("dom", "index", "a", "b", "turn?", "K?")
    def accuse(s, dom, index, a, b, turn=None, K=None):
        """A vote is (kind, epoch, view, parent view, payload, seed, signature). It gives the identity that it names."""
        K, end = s.term(dom, turn, K, "the judge's term")
        base(0 <= index < len(K) and all(x[0] in (0, 1, s.kind) for x in (a, b)))
        s.need(widths=all(x[0] == 1 or (len(x[4]), len(x[5])) == (48, 32 * (x[0] == 11)) for x in (a, b)))
        kind = lambda x: 2 if x[0] == 11 and s.keeps("eleven at the judge") else x[0]
        cut = 5 if s.keeps("the conflict ignores seeds") else 6
        base(a[1:3] == b[1:3] and (kind(a) == kind(b) and kind(a) in (0, 2) and a[3:cut] != b[3:cut] or {kind(a), kind(b)} == {1, 2}))
        s.need(reports_are_checked=lambda: all(check(s.net, K, dom, vote(*x[:6]), 1, ((index, x[6]),)) for x in (a, b)), evidence_in_time=end is None or s.h - end <= BOUND)
        return K[index][0]


class SeedWalker(Seeded, Walker):
    kind = 11

    @step("header", "proof")
    def read(s, header, proof):
        base(proof[0] == "fin" and s.passes(s.K, s.dom, header, proof))
        at = (height(header) // L, proof[1]) if s.keeps("filed under the view") else height(header)
        s.__dict__.setdefault("seeds", {})[at] = None if ("kind", 2) in proof[5:] or proof[4] == ZERO and s.keeps("zeros are no seed") else proof[4]
        s.took.append(header)
        return True


def reads(ctx, m): return m[5:] if ctx == b"headers" and m[:5] == b"final" and len(m) == 53 else None


class Group:
    """An ideal threshold scheme. T parts of one committee give a signature, and more than f shares of one committee give the key."""

    def __init__(g, net): g.net, g.key, g.coms = net, net.rng.bytes(32), []
    def valid(g, ctx, m, sig): return sig == flow(32, "group", g.key, ctx, m)
    def fallen(g): return any(sum(x in g.net.close() for x in c.values()) > faults(c) for c in g.coms)

    def combine(g, ctx, m, parts):
        known = g.net.close()
        if g.fallen() or any(sum(x in known or flow(32, "part", x, ctx, m) in parts for x in c.values()) >= quorum(c) for c in g.coms):
            return flow(32, "group", g.key, ctx, m)


class GroupNode(Member):
    def launch(s, block, R):
        s.__dict__.setdefault("genesis", head(block))
        super().launch(block, R)

    def note(s, dom, h):
        if s.d["terms"][dom][0] in s.d["entered"] or not s.keeps("a mark needs an entered term"):
            s.d["entered"].add(h)

    def accept(s, **m):
        ok = super().accept(**m)
        if ok and m["proof"][0] == "att" and not s.keeps("a mark needs T"):
            s.note(m["dom"], head(m["block"]))
        return ok

    @step("digest")
    def held(s, digest):
        terms = [d for d, (z, _) in s.d["terms"].items() if z in s.d["entered"] or not s.keeps("held in an entered term")]
        return s.genesis, digest, digest in {Hx(b"header", h) for h in s.d["entered"].union(*(s.d["taken"][d] for d in terms))}

    @step()
    def turns(s): return s.genesis, {h for h in s.d["entered"] if is_turn(h)}, {h for x in s.d["taken"].values() for h in x if is_turn(h)}

    def restart(s):
        if not s.keeps("a start gives no mark"):
            s.d["entered"].add(s.d["terms"][s.d["dom"]][0])

    def walk(s, block, source):
        """A start on an empty chain store, from a turn that the operator takes from an honest node. The node keeps the genesis that its operator gave."""
        for rule, ok in (("the first turn is marked", head(block) in source.d["entered"]), ("marked on this launch", source.genesis == s.genesis)):
            if s.keeps(rule) and not ok:
                return s.net.refused.append((s.name, "walk", rule))
        s.launch(block, s.d["R"])
        return True


class Signer(Party):
    def __init__(s, node, genesis, late, since):
        super().__init__(node.net, "signer of " + node.name, node.corrupt)
        s.node, s.genesis, s.late, s.runs, s.names = node, genesis, late, {}, set()
        s.since, s.agreed, s.used = since if s.keeps("the height of the description") else height(node.top()), 0, {}      # stored with the share
        s.share = s.fresh() if s.corrupt or s.keeps("keys apart") else s.net.F(node.keys.get("run") or node.keys["offer"], "share")

    def restart(s):
        s.runs.clear()
        if not s.keeps("names outlast a restart"):
            s.names.clear()

    def test(s, d, answer):
        if d is not None:
            genesis, about, held = answer if answer and not s.keeps("its own node") else s.node.held(digest=d)
            base(about == d)
            s.need(the_genesis_in_an_answer=genesis == s.genesis, the_header_is_held=held)

    @step("run", "context", "message", "digest?", "answer?")
    def start(s, run, context, message, digest=None, answer=None):
        s.need(a_name_starts_once=run not in s.names)
        form = lambda pair: digest if digest and not s.keeps("the digest is formed") else reads(*pair)
        d = form(s.used.get(run, (context, message)) if s.keeps("the signed pair") else (context, message))
        if not s.late:
            s.test(d, answer)
        s.names.add(run)
        first = s.used.setdefault(run, (context, message))      # the scheme stores its run under the name
        if s.keeps("the pair of the run"):      # the test stays on the pair of the command that started the run, also after a restart
            s.runs.setdefault(run, first + (form(first),))
        else:
            s.runs[run] = (context, message, d)
        return True

    @step("run", "path", "context?", "message?")
    def release(s, run, path, context=None, message=None):
        """The last message, by the plain path or after a dispute."""
        s.need(a_run_has_a_command=run in s.runs)
        ctx, m, d = s.runs.get(run, (context, message, None))
        if s.late and (path == "plain" or s.keeps("a test at each release")):
            s.test(reads(context, message) if message and d and not s.keeps("the pair of the run") else d, None)
        s.runs.pop(run, None)
        return flow(32, "part", s.share, *s.used.get(run, (ctx, m)))

    @step("turn", "K")
    def move(s, turn, K):
        genesis, marked, taken = s.node.turns()
        base(turn in marked | taken)
        s.need(genesis_at_a_move=genesis == s.genesis, the_committee_of_the_turn=D(K) == names(turn), a_move_follows_a_marked_turn=turn in marked, the_newest_turn=all(height(h) <= height(turn) for h in marked), a_move_goes_up=s.since <= height(turn))
        base(height(turn) >= s.agreed)
        s.agreed = height(turn)
        return True


class KeyClient(Party):
    def __init__(s, net, group):
        super().__init__(net, "client")
        s.group, s.took = group, []

    @step("header", "context", "message", "sig", "digest?")
    def take(s, header, context, message, sig, digest=None):
        d = digest if digest and not s.keeps("the client forms the digest") else Hx(b"header", header)
        base(len(header) == 200 and message[-48:] == d and s.group.valid(context, message, sig))
        s.need(one_function=reads(context, message) == d)
        s.took.append(header)
        return True

    @step("header")
    def older(s, header):
        above = [x for x in s.took if parent(x) == Hx(b"header", header)]
        s.need(parent_digest_at_the_key=bool(above))
        base(not above or any(height(x) > 0 for x in above))
        s.took.append(header)
        return True
