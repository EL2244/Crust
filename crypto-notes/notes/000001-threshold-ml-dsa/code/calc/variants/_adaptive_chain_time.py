"""Resharing, channels, files and the seed that is hashed forward (proofs/adaptive-gyre.md, Tables D and E), for adaptive_chain_inputs.py."""
from _adaptive_chain_launch import *
from _lasting_key_moves import FEW, Node, mask


class Mover(Node):
    """The resharing of lasting_key_moves.py, where a digest travels ahead of each commitment."""

    def ackstring(s, name, dealer, com): return name, dealer, H("digest", com)

    def key(s, name, dealer):
        if not s.keeps("new fresh decryption key") and name in s.blocks and not s.dropped(name):
            s.mem.setdefault(("dk", name, dealer), s.net.keypair(s.net.F(s.seed, "dk", name, dealer)))
        return super().key(name=name, dealer=dealer)

    def post(s, **m):
        box, old = [] if s.keeps("new fresh opening") else [s.net.F(s.seed, "opening", m["output"])], s.fresh
        s.fresh = lambda size=32: box.pop() if box else old(size)      # the first draw of the step is the opening
        try:
            return super().post(**m)
        finally:
            s.fresh = old

    def message(s, **m):
        old = s.net.prove
        s.net.prove = lambda rel, st, w, coins=None: old(rel, st, w, s.fresh() if s.keeps("new fresh coins of a proof") else s.net.F(s.seed, "coins", H(st)))
        try:
            return super().message(**m)
        finally:
            s.net.prove = old

    @step("name", "to", "ek", "sig")
    def send(s, name, to, ek, sig):
        d = s.held(s.mem.get(("deal", name)))
        j = s.held(d["new"].index(to) + 1 if to in d["new"] else None) - 1
        s.need(key_signed=lambda: s.valid(to, sig, "enc", *s.keystring(name, to, s.vk, ek)), key_once=lambda: (to, ek) not in d["sent"])
        d["sent"].add((to, ek))
        ct, com = s.net.seal(ek, x := s.fresh(), d["keys"][j]), d["masks"][j][2]
        if not s.keeps("new coins of a dealer go"):
            s.mem.setdefault(("left", 0), []).append(x)
        more = {} if s.keeps("new digest first") else dict(com=com)
        return s.net.show(dict(dealer=s.vk, ct=ct[:32], box=ct[32:], tie=H("digest", com), sig=s.sign("box", ek, name, to, ct, H("digest", com)), **more))

    @step("name", "dealer", "ct", "box", "tie", "sig", "com?")
    def ack(s, name, dealer, ct, box, tie, sig, com=None):
        dk, ek = s.held(s.mem.get(("dk", name, dealer)))
        keys = s.store.setdefault("keys", {})
        s.need(box_signed=lambda: s.valid(dealer, sig, "box", ek, name, s.vk, ct + box, tie), ack_after_drop=lambda: not s.dropped(name),
               few=lambda: sum(k[:2] == (name, dealer) and H("digest", k[2]) != tie for k in keys) < FEW)
        key = s.net.unseal(dk, ct + box)
        com = mask(s.net, key, name, dealer, s.vk)[2]
        s.need(key_gives=H("digest", com) == tie)
        keys[name, dealer, com] = key
        if not s.keeps("new secret of a newcomer goes"):
            s.mem.setdefault(("left", 0), []).append(s.net.decaps(dk, ct))
        return s.sign("ack", *s.ackstring(name, dealer, com))


def opens(n, st, w): return n.opens(st, *w)


class Keeper(Machine):
    """A validator of the robust form at small size: channels, one dealing an epoch, key step, two pools and files. Degrees are true, and the node gives the epoch.
    A dealing holds two rows for M, one row for each pool (its mask and f nonces) and the own mask. The last f places count as late, so their points also travel in the open under pad keys of degree f."""

    def held(s, x):
        if x is None:
            raise Refused("held")
        return x

    def coins(s, *label):
        if not s.keeps("new source keeps nothing"):
            s.mem["drawn"] = s.mem.get("drawn", 0) + 1
            return s.net.F(s.mem.setdefault("source", s.fresh()), s.mem["drawn"])
        return s.fresh() if s.keeps("new fresh coins" if label[0] == "coins" else "new fresh key seed") else s.net.F(s.seed, "coins", label)

    def box(s, what): return s.mem.setdefault(what, {})
    def where(s): return s.epoch, s.list[0], faults(s.list[0]), place(s.list[0], s.vk)

    @step("peer")
    def offer(s, peer):
        dk, ek = s.net.keypair(s.coins("key", peer, s.epoch))
        s.box("dk")[peer, s.epoch] = dk, ek
        return dict(ek=ek, sig=s.sign("key", s.vk, peer, s.epoch, ek))

    @step("peer", "ek", "sig")
    def accept(s, peer, ek, sig):
        s.need(key_signed=peer in s.list[0] and s.valid(peer, sig, "key", peer, s.vk, s.epoch, ek))
        ct, ss = s.net.encaps(ek, x := s.coins("coins", peer, s.epoch))
        s.box("chan")[peer, s.epoch] = s.net.F(ss, "channel", peer, s.vk, s.epoch)
        if not s.keeps("new coins go"):
            s.box("coins")[peer, s.epoch] = x
        if not s.keeps("new secret of a channel goes"):
            s.box("ss")[peer, s.epoch] = ss
        return s.net.show(dict(ct=ct, sig=s.sign("ct", peer, s.vk, s.epoch, ek, ct)))

    @step("peer", "ct", "sig")
    def finish(s, peer, ct, sig):
        dk, ek = s.held(s.box("dk").get((peer, s.epoch)))
        s.need(ct_signed=s.valid(peer, sig, "ct", s.vk, peer, s.epoch, ek, ct))
        s.box("chan")[peer, s.epoch] = s.net.F(s.net.decaps(dk, ct), "channel", s.vk, peer, s.epoch)
        if not s.keeps("new secret of a channel goes"):
            s.box("ss")[peer, s.epoch] = s.net.decaps(dk, ct)
        del s.mem["dk"][peer, s.epoch]      # dk holds only keys that have opened nothing
        if not s.keeps("new decapsulation key goes"):
            s.box("used")[ek] = dk
        return True

    def pad(s, peer, count, name): return s.net.stream(s.net.F(s.held(s.box("chan").get((peer, s.epoch))), "pad"), count, name)
    def tag(s, peer, name, body): return H(s.net.F(s.held(s.box("chan").get((peer, s.epoch))), "tag"), name, body)

    def seal(s, to, what, body):
        name = s.epoch, what, s.vk, to
        x = body + s.pad(to, len(body), name)
        return s.net.show(dict(frm=s.vk, what=what, body=x, tag=s.tag(to, name, x)))

    def unseal(s, frm, what, body, tag):
        name = s.epoch, what, frm, s.vk
        s.need(tagged=lambda: tag == s.tag(frm, name, body))
        return body - s.pad(frm, len(body), name)

    def write(s, what, body):
        nonce = H("public", s.fresh())
        s.store.setdefault("files", {})[s.epoch, what] = dict(nonce=nonce, box=body + s.net.stream(s.mem["file"][s.epoch], len(body), what, nonce))

    @step()
    def deal(s):
        """The start of this epoch with its file key, and the dealing."""
        e, K, f, me = s.where()
        fk, coef = s.draw(2 * f + 1, "file key"), [s.draw(5, "row") for _ in range(f + 1)]
        s.box("file")[e], s.box("own")[e] = s.net.keyof(fk[0], "file"), coef
        s.write("own", np.concatenate(coef))
        s.store.setdefault("parts", {})[e, s.vk] = value(fk, me)
        kp = {l: s.draw(f + 1, "pad key") for l in range(len(K) - f + 1, len(K) + 1)}
        s.box("pts")[e], s.box("pad parts")[e] = {me: value(coef, me)}, {me: [value(x, me) for x in kp.values()]}
        s.net.show([value(coef, l) + s.net.stream(s.net.keyof(x[0], "pad"), 5, "late") for l, x in kp.items() if l != me])
        return {vk: s.seal(vk, "deal", vec(list(value(coef, j)) + [value(x, j) for x in (fk, *kp.values())])) for j, vk in enumerate(K, 1) if j != me}

    @step("frm", "what", "body", "tag")
    def take(s, frm, what, body, tag):
        e, K, f, me = s.where()
        x = s.unseal(frm, "deal", body, tag)
        s.mem["pts"][e].setdefault(place(K, frm), x[:5]), s.store["parts"].setdefault((e, frm), x[5]), s.mem["pad parts"][e].setdefault(place(K, frm), x[6:])
        s.write(("pts", frm), x[:5])
        return True

    def rows(s):
        e, K, f, me = s.where()
        pts = s.mem["pts"][e]
        return [[sum(pts[i][r] * c for i, c in zip(range(1, 2 * f + 2), w)) for w in cauchy(f + 1, range(2 * f + 1))] for r in range(4)]

    @step()
    def serve(s):
        """Public points of the key step, the links and the responses of both pools, and the published value."""
        e, K, f, me = s.where()
        rows = s.rows()
        M, (p, q) = (rows[0] + rows[1])[:2 * f + 1], rows[2:]
        s.box("live")[e] = q[0]
        return s.net.show([[value(M, j) - x[4] for j, x in s.mem["pts"][e].items()], s.store["share"] - s.mem["own"][e][0][4], p[0] - M[0], q[0] - p[0],
                           [y + x[0] * number(e, i, k) for k, x in enumerate((p, q)) for i, y in enumerate(x[1:])]])

    @step("e", "asker", "sig")
    def give_back(s, e, asker, sig):
        s.need(asked=s.valid(asker, sig, "ask", e))
        return s.seal(asker, "back", vec([s.held(s.store["parts"].get((e, asker)))]))

    @step()
    def end(s):
        """The erasure at the end of an epoch. Its node then gives the next one."""
        e = s.epoch
        if not s.net.on("new channel from fresh keys"):
            s.mem["chan"] |= {(p, e + 1): s.net.F(k, "step") for (p, d), k in s.mem["chan"].items() if d == e}
        if s.keeps("new channels go"):
            s.mem["chan"] = {k: v for k, v in s.box("chan").items() if k[1] > e}
        if s.keeps("new waiting keys go"):
            s.mem["dk"] = {k: v for k, v in s.box("dk").items() if k[1] != e}
        for item, rule in (("own", "new dealings go"), ("file", "new file key goes"), ("pad parts", "new parts of pad keys go")):
            if s.keeps(rule):
                s.box(item).pop(e, None)
        s.box("pts").pop(e, None), s.box("live").pop(e, None)
        s.store["files"], s.store["parts"] = {}, {}
        s.epoch += 1


class Epochs:
    """One committee that keeps its seats. Each epoch has a new sharing of the key from one ideal dealer, so one pair key masks a whole share. The last places are revealed."""

    def __init__(w, n, N, C=(), revealed=0):
        w.n, w.ms, w.key, w.revealed = n, machines(n, N, C, Keeper), n.secret(1)[0], revealed
        w.K = committee(w.ms)
        for m in w.ms:
            m.list, m.epoch = [w.K], 1

    def link(w, a, b): return (x := a.offer(peer=b.vk)) and (y := b.accept(peer=a.vk, **w.n.show(x))) and a.finish(peer=b.vk, **y)

    def open(w, again=False):
        """With again, the output of the epoch before serves on."""
        n, ms = w.n, w.ms
        coef = [w.key] + list(n.stream(n.rng.bytes(32), quorum(w.K) - 1, "share"))
        for j, m in enumerate([] if again else ms, 1):
            share, pair, o, seed = value(coef, j), m.fresh(), m.fresh(), m.fresh()
            com, (dk, ek) = n.show(n.commit(share, o)), m.store.pop("next key", None) or n.keypair(m.fresh())
            n.show(n.seal(ek, n.rng.bytes(32), pair)[:32])
            n.show([share - n.stream(pair, 1, "mask")[0], n.prove(opens, com, (share, o), n.F(seed, "post"))] + [share] * (j > len(ms) - w.revealed))
            m.store |= {"share": share, "pair key": pair, "opening": o, "seed of a proof": seed, "decryption key": dk}
        if ms[0].epoch == 1 or n.on("new channel from fresh keys"):
            [w.link(a, b) for a, b in combinations(ms, 2)]
        sent = {m.vk: m.deal() for m in ms}
        return all([m.take(**x[m.vk]) for m in ms for vk, x in sent.items() if vk != m.vk]) and all([m.serve() for m in ms])

    def ahead(w): [m.store.update({"next key": w.n.keypair(m.fresh())}) for m in w.ms]      # as newcomers of the next epoch, all draw their encryption keys
    def close(w): [m.end() for m in w.ms]
    def memory(w, m): w.n.show(m.mem)
    def files(w, m): w.n.show([m.store["files"], m.store["parts"]])

    def falls(w):
        [m.expose() for m in w.ms if m.corrupt]
        return w.n.falls()


class Holder(Machine):
    """A validator of section 4 over an ideal engine, with a seed for each output. final holds the hashes of the records and outputs that its node calls final, as keys, and no step reads the values."""

    def __init__(s, *a):
        super().__init__(*a)
        s.final, s.store["e"], s.store["seed"] = {}, 1, s.fresh() if s.keeps("new first seed apart") else s.net.F(s.seed, "first")

    def held(s, x):
        if x is None:
            raise Refused("held")
        return x

    def seed_of(s, e):
        x = s.store["seed"]
        for i in range(s.store["e"], e):
            x = s.net.F(x, "next", s.net.chain, s.vk, i)
        return s.held(x if e >= s.store["e"] else None)

    def pad(s, e, *name): return s.net.stream(s.seed_of(e) if s.keeps("new seed of the new output") else s.store["seed"], 1, "pad", *name)[0]
    def vouched(s, out, cert): return out["maker"] in s.list and out["holders"] in s.list and len(s.signers(out["maker"], cert, "output", H(out))) > faults(out["maker"])

    def number(s, rec, out):
        """The number of the holders. Without the rule it comes from a height, which the log picks."""
        s.need(source=rec["out"] == (out and H(out)))
        return (out["e"] + 1 if out else 1) if s.keeps("new number from the output") else rec["first"] + 1

    @step("out", "cert")
    def load(s, out, cert):
        s.need(makers=lambda: s.vouched(out, cert))
        j = s.held(place(out["holders"], s.vk) if s.vk in out["holders"] else None)
        x = out["each"][j - 1]
        v = x[1] if x[0] == "open" else x[2] - s.pad(out["e"], out["sid"], j, x[1])
        s.need(share_opens=H("com", v) == out["coms"][j - 1])
        s.mem.setdefault("loaded", {})[out["e"], out["sid"]] = v
        return True

    @step("rec", "out", "cert", "point")
    def join(s, rec, out, cert, point):
        """point is a working point of the key, from the engine."""
        s.need(join_final=H(rec) in s.final, source=rec["out"] == (out and H(out)), makers=lambda: not out or s.vouched(out, cert))
        s.held(not out or s.load(out=out, cert=cert))
        s.mem.setdefault("sessions", {})[out["e"] if out else 0, H(rec)] = dict(out=out, point=point)
        return True

    def session(s, rec): return s.held(next((x for k, x in s.mem.get("sessions", {}).items() if k[1] == H(rec) and x["out"]), None))

    @step("rec", "peer")
    def offer(s, rec, peer):
        """A link between members, in a session on an output that this process has joined. Its keys are fresh and live in the memory of the session."""
        x = s.session(rec)
        s.held(peer in x["out"]["holders"] or None)
        dk, ek = s.net.keypair(s.fresh())
        x.setdefault("dk", {})[peer] = dk, ek
        return s.net.show(dict(ek=ek, sig=s.sign("key", H(rec), s.vk, peer, ek)))

    @step("rec", "peer", "ek", "sig")
    def accept(s, rec, peer, ek, sig):
        x = s.session(rec)
        s.need(key_signed=peer in x["out"]["holders"] and s.valid(peer, sig, "key", H(rec), peer, s.vk, ek))
        ct, ss = s.net.encaps(ek, s.fresh())
        x.setdefault("links", {})[peer] = s.net.F(ss, "link", H(rec), peer, s.vk)
        return s.net.show(dict(ct=ct, sig=s.sign("ct", H(rec), peer, s.vk, ek, ct)))

    @step("rec", "peer", "ct", "sig")
    def finish(s, rec, peer, ct, sig):
        x = s.session(rec)
        dk, ek = s.held(x.get("dk", {}).get(peer))
        s.need(ct_signed=s.valid(peer, sig, "ct", H(rec), s.vk, peer, ek, ct))
        x.setdefault("links", {})[peer] = s.net.F(s.net.decaps(dk, ct), "link", H(rec), s.vk, peer)
        del x["dk"][peer]
        return True

    @step("rec")
    def deal(s, rec):
        """The member deals its loaded share at degree f. Each point travels under a pad from its link."""
        x = s.session(rec)
        K = x["out"]["holders"]
        coef = [s.held(s.mem.get("loaded", {}).get((x["out"]["e"], x["out"]["sid"])))] + list(s.draw(faults(K), "deal"))
        return s.net.show({vk: value(coef, place(K, vk)) + s.net.stream(s.net.F(k, "pad"), 1, H(rec), s.vk, vk)[0] for vk, k in x.get("links", {}).items()})

    @step("rec", "to", "value")
    def give(s, rec, to, value):
        """value comes from the engine. The signature stands for the point of this member."""
        s.held(next((x for k, x in s.mem.get("sessions", {}).items() if k[1] == H(rec)), None))
        return s.vk, s.sign("give", H(rec), to, H(value))

    @step("rec", "out", "value", "gives")
    def acknowledge(s, rec, out, value, gives):
        K = out["holders"] if out else s.list[0]
        s.need(listed=K in s.list and rec["new"] in s.list and s.vk in rec["new"], decoded=lambda: len(s.signers(K, gives, "give", H(rec), s.vk, H(value))) > 2 * faults(K))
        e, j, nonce = s.number(rec, out), place(rec["new"], s.vk), H("public", s.fresh())
        s.need(new_session_not_ended=e >= s.store["e"])
        s.mem.setdefault("decoded", {})[out["e"] if out else 0, H(rec)] = value
        box = value + s.pad(e, H(rec), j, nonce)
        return s.net.show((j, nonce, box, s.sign("stored", H(rec), j, nonce, box)))

    @step("rec", "acks", "shown", "coms")
    def certify(s, rec, acks, shown, coms):
        """The echo of acknowledgements and the signature on the output. shown and coms come from the engine."""
        out = s.held(next((x for k, x in s.mem.get("sessions", {}).items() if k[1] == H(rec)), None))["out"]
        e, new = s.number(rec, out), rec["new"]
        s.need(acks=len({j for j, a, b, sig in acks if 1 <= j <= len(new) and s.valid(new[j - 1], sig, "stored", H(rec), j, a, b)}) == len(acks) >= quorum(new))
        each = {j: ("open", v) for j, v in shown.items()} | {j: ("box", a, b) for j, a, b, _ in acks}
        made = dict(sid=H(rec), e=e, maker=out["holders"] if out else s.list[0], holders=new, coms=coms, each=[each[j] for j in sorted(each)])
        return s.net.show((made, s.vk, s.sign("output", H(made))))

    def forward(s, e):
        s.need(new_rising=e > s.store["e"])
        old, s.store["seed"], s.store["e"] = s.store["seed"], s.seed_of(e), e
        if not s.keeps("new old seed goes"):
            s.store.setdefault("old", []).append(old)
        return True

    @step("out", "cert")
    def move(s, out, cert):
        s.need(new_output_signed=lambda: s.vouched(out, cert), new_output_final=lambda: H(out) in s.final)
        for item, rule in (("loaded", "new loaded shares go"), ("sessions", "new sessions end"), ("decoded", "new decoded shares go")):
            if s.keeps(rule):
                s.mem[item] = {k: v for k, v in s.mem.get(item, {}).items() if k[0] >= out["e"]}
        return s.forward(out["e"] + (s.vk not in out["holders"] and s.keeps("new others move further")))

    @step("e")
    def tick(s, e):
        """Its node enters a new epoch. No row lists this step."""
        s.need(new_move_on_an_output=False)
        return s.forward(e)

    def disk(s):
        """A read that shows all but the identity key."""
        s.net.tell(s.seed), s.net.show(s.store)


class Oracle:
    """Pads on byte strings. An entry of the oracle can be set until it is first read. A fixed function has no entry to set."""

    def __init__(o, n): o.n, o.table = n, {}
    def pad(o, rule, key, name): return o.table.setdefault((key, name), flow(32, "oracle", key, name)) if o.n.on(rule) else flow(32, "fixed", key, name)
    def set(o, key, name, x): o.table.setdefault((key, name), x)
