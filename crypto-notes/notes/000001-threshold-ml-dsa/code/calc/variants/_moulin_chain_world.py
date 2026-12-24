"""A chain, its places and the steps that a coordinator or the network drives, for moulin_chain_inputs.py."""
from _moulin_chain_people import *


class World:
    """plan names the voters of each epoch by strings of validators, and after names next committees that differ from the next voters. A digit after a string gives another list with the same names. A capital letter is a filler."""

    def __init__(w, net, plan, launch=1, step=0, after=None, chain=b"one", share=None, lines=None, carry=None):
        w.net, w.I, w.game = net, share.I if share else Ideal(net), Party(net, "game")
        w.machine, w.keys, w.vote, w.lists, w.p, w.op, w.chain = share.machine if share else defaultdict(dict), {}, {}, dict(lines or {}), {}, {}, chain
        w.plan = [(v, (after or {}).get(e, (plan + plan[-1:])[e + 1])) for e, v in enumerate(plan)]
        for k in sorted({x for pair in w.plan for x in pair} - set(w.lists)):
            w.lists[k] = tuple(w.line(k, x) for x in sorted(k.rstrip("0123456789"), key=str.lower))
        w.copies = set(carry or ())
        for (k, x), old in (carry or {}).items():      # the line of x in k shows the keys of the place old
            w.keys[k, x] = w.keys[old]
            w.lists[k] = tuple((x, w.keys[k, x].ek, w.keys[k, x].lk, l[3]) if l[0] == x else l for l in w.lists[k])
        w.blocks = [w.block(0, b"", *w.plan[0])]
        w.setting = dict(chain=chain, gen=H(w.blocks[0]), launch=launch, step=step)
        w.sid = H(w.setting)
        for h in range(1, E * len(plan)):
            w.blocks.append(w.block(h, H(w.blocks[-1]), *(w.plan[min((h + 1) // E, len(plan) - 1)] if h % E == E - 1 else ())))
        for (k, x), keys in w.keys.items():
            keys.sid = w.sid
            w.p[k, x] = Place(net, w.I, w.setting, keys, w.machine[x])
            w.op[k, x] = Operator(w.p[k, x])

    def line(w, k, x, theirs=False):
        sk, vk = w.net.pair("sig")
        w.vote[vk] = sk
        if x.isupper():
            return x.lower(), None, None, vk
        keys = Keys(w.net, x)
        if theirs:
            w.net.tell(keys.dk, keys.sk, sk)
        w.keys[k, x] = keys
        return x, keys.ek, keys.lk, vk

    def strangers(w, names="wxyz"):
        """A list of the adversary's own."""
        lines = tuple(w.line("own " + names, x, True) for x in names)
        for x in names:
            w.p["own " + names, x] = p = Place(w.net, w.I, w.setting, w.keys["own " + names, x], {})
            p.corrupt, p.desc, p.i = True, (p.sid, lines), names.index(x) + 1
        w.lists["own " + names] = lines
        return "own " + names

    def rewrite(w, h, **fields):
        w.blocks[h].update(fields)
        for y in range(h + 1, len(w.blocks)):
            w.blocks[y]["parent"] = H(w.blocks[y - 1])

    def block(w, h, parent, voters=None, nxt=None, body=b""): return dict(height=h, parent=parent, body=body, voters=voters and w.lists[voters], next=nxt and w.lists[nxt])
    def desc(w, k): return w.sid, w.lists[k]
    def of(w, k, xs=None): return [p for (k2, x), p in sorted(w.p.items()) if k2 == k and (xs is None or x in xs)]
    def signed(w, b, lines, who, kind="finalize"): return tuple((l[0], w.net.sign(w.vote[l[3]], kind, w.setting["gen"], b["height"], H(b))) for l in lines if l[0] in who)

    def see(w, h, places=None, skip=()):
        """Nodes hand over all last blocks up to h, and the block at h. Places take their lists."""
        for (k, x), p in sorted(w.p.items()):
            if (places is None or p in places) and not k.startswith("own"):
                [p.from_node(block=w.blocks[y]) for y in [0, *range(E - 1, h, E), h] if y not in p.view and y not in skip]
                p.take_list()
                if p.desc and p.view and not p.gone:
                    p.erase()

    def fall(w, k, x):
        """The adversary takes a place, within (V)."""
        p, lines = w.p[k, x], w.lists[k]
        late = k in {y for pair in w.plan[1:] for y in pair}
        bounded = 4 <= len(lines) and (late or w.game.keeps("the bound on lists of genesis"))
        if bounded and sum(y[0] == k for y in w.copies) * w.game.keeps("a copy counts as fallen") + sum(q.corrupt for q in w.of(k)) >= sizes(lines)[1]:
            return None
        p.corrupt = True
        if (k, x) in w.op:
            w.op[k, x].corrupt = True
        w.net.tell(p.keys.dk, p.keys.sk, w.vote[[l[3] for l in lines if l[0] == x][0]])
        w.net.show([[y.get("row"), y.get("point")] for d in (p.disk, p.ram, p.shares) for y in d.values()])
        return p

    def run(w, kind, old, S, new=None, S2="", name=None, pk=None, lead="c", fake=None, write=True, as_old=None, as_new=None):
        """A run that a coordinator drives. as_old and as_new put other descriptions into the invitation. It gives the task and the nonces, or None."""
        inv = dict(kind=kind, old=as_old or w.desc(old), new=as_new or (new and w.desc(new)), name=name, lead=lead)
        who = [(p, "old") for p in w.of(old, S)] + [(p, "new") for p in w.of(new, S2)]
        nc = {(p, side): p.invite(inv=inv, side=side) for p, side in who if not p.corrupt}
        idx = lambda side, xs: tuple(j + 1 for j, l in enumerate(inv[side][1]) if l[0] in xs) if xs else ()
        task = dict(inv=inv, S=idx("old", S), S2=idx("new", S2), pk=pk, nonces=tuple(filter(None, nc.values())) + (w.net.rng.bytes(32),))
        [p.task(nonce=n, task=task) for (p, _), n in nc.items() if n]
        out = w.I.finish(task, fake)
        if out is None:
            return None
        for p, side in who:
            if p.corrupt and kind == "move" and side == "new" and p.i in out:
                p.disk[H(out[p.i]["sheet"])] = out[p.i]
            elif not p.corrupt and kind != "batch":
                p.result(nonce=nc[p, side])
                write and p.write()
        return task, nc, out

    def keygen(w, k, S=None, S2=None, lead="c", write=True):
        """A key generation and the resharing from k to itself. It gives the name and the public key."""
        names = "".join(l[0] for l in w.lists[k] if l[1])
        g = w.run("keygen", k, S or names, lead=lead)
        if g:
            x = next(iter(g[2].values()))
            return w.move(k, S or names, k, S2 or names, x["name"], x["pk"], lead=lead, write=write), x["pk"]
        return None, None

    def move(w, old, S, new, S2, name, pk, **more):
        r = w.run("move", old, S, new, S2, name, pk, **more)
        return r and H(next(iter(r[2].values()))["sheet"])

    def holder(w, ek): return [p for p in w.p.values() if p.keys.ek == ek]

    def asks(w, places, only=None, lie=None, mute=(), hold=False):
        """One round of requests. lie(asker, holder, request) gives the answer of a fallen holder, whose own code answers if it gives None."""
        sent = [(p, K, l, p.ask(K, j + 1)) for p in places if p.desc and not p.keys.gone and not p.corrupt
                for K in p.askable() if only is None or K in map(w.desc, only) for j, l in enumerate(K[1]) if l[1] and l[1] != p.keys.ek]
        got = [(p, lie and q.corrupt and lie(p, q, m) or q.answer(**m)) for p, K, l, m in sent for q in w.holder(l[1]) if q not in mute and (q.corrupt or q.desc == K)]
        return got if hold else w.hand(got)

    def hand(w, got): [(p.take(**a), p.write()) for p, a in got if a], [p.round_ends() for p, _ in got]

    def claim(w, q, asker, m, claims, sheets=None, cells=None):
        return answered(w.net, q.keys, m["req"], asker.keys.ek, dict(claims=tuple(claims), sheets=sheets or {}, cells=cells or {}), m["asker"])

    def launch(w, k, S2=None, only=None):
        """The first key, with names and entries by all honest operators."""
        w.see(w.setting["launch"] * E)
        w.name, w.pk = w.keygen(k, S2=S2)
        w.asks(w.of(k), only)
        names = [w.op[k, p.name].name_key(tr=tr_of(w.pk)) for p in w.of(k)]
        [w.op[k, p.name].on_names(tr=tr_of(w.pk), names=tuple(names)) for p in w.of(k)]
        return w

    def join(w, k, frm, only=None):
        """The operators of k take tr from the words of frm."""
        w.asks(w.of(k), only)
        words = tuple(filter(None, (w.op[frm, p.name].word() for p in w.of(frm))))
        [w.op[k, p.name].on_words(tr=tr_of(w.pk), words=words, K=w.desc(frm)) for p in w.of(k) if p.desc and not p.tr]

    def sign(w, k, S, name, h, M=None, **more):
        r = w.run("batch", k, S, name=name)
        if r:
            [p.approve(nonce=n, height=h, **(more or ({"M": M} if M else {}))) for (p, _), n in r[1].items()]
            return w.I.sign(r[0], M or framed(w.setting, h, H(w.blocks[h])))

    def honest(w): return [p for p in w.p.values() if not p.corrupt]
    def entered(w): return {p.tr for p in w.honest() if p.tr}
    def holds(w, p, n): return n in p.disk and not p.keys.gone and w.I.true(n, p.i, p.disk[n])
    def shows(w): return w.net.fixes() > 0
    def false_row(w): return any(not w.I.true(n, p.i, x) for p in w.honest() for n, x in p.disk.items())

    def lost(w):
        """No sharing of the key has f + 1 true rows at places that have not fallen and keep their keys."""
        rows = defaultdict(set)
        [rows[p.desc, n].add(p.i) for p in w.honest() for n, x in p.disk.items() if w.holds(p, n) and x["sheet"]["pk"] == w.pk]
        return not any(len(x) > sizes(K[1])[1] for (K, _), x in rows.items())

    def forged(w, pk, sig, M):
        """A valid signature under a key that an honest operator has entered, on a string that is no final block at a due height."""
        fine = {framed(w.setting, h, H(b)) for h, b in enumerate(w.blocks) if due(w.setting, h)}
        return bool(sig) and tr_of(pk) in w.entered() and w.net.valid(pk, sig, M) and M not in fine
