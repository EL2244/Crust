"""Nodes and clients for split_callers_inputs.py, with their steps and tests. They read messages, their own disk and the calls of the crates."""
from _inputs_kit import Party, step
from _split_callers_world import *


def on(net, rule):
    """A field of a string that signer and reader both form."""
    net.met.add(rule)
    return rule not in net.drop


def era_name(net, d): return H("era", d["chain"] if on(net, "name chain") else 0, (d["keys"], d["votes"]) if on(net, "name list") else 0, d["first"] if on(net, "name first") else 0, d["version"], B0)
def block(**k): return dict(parent=None, height=None, era=None, roots=[], choices=[], regs=[], sets=[], nonce=0) | k
def word(net, kind, slot, digest, place): return ("word", kind if on(net, "word kind") else 0, slot if on(net, "word slot") else 0, digest, place if on(net, "word place") else 0)
def faulty(keys): return (len(keys) - 1) // 3
def context(net, name): return name if on(net, "context") else ""


def string(net, who, kind, era, epoch, view, blk, place=None, token=None, seed=None):
    """The bytes that a vote key signs. who is vote or final."""
    if len(blk) != (0 if kind == 1 else 32) and on(net, "block length"):
        raise Refused("block length")
    part = dict(kind=bytes([kind]), era=era, epoch=epoch.to_bytes(8, "little"), view=view.to_bytes(8, "little"), block=blk)
    part |= dict(seed=seed) if kind == 2 else dict(place=place.to_bytes(2, "little"), token=b"".join(t.to_bytes(8, "little") for t in token))
    return b"".join(v for k, v in part.items() if on(net, "kind" if k == "kind" else who + " " + k))


class Node(Party):
    def __init__(s, net, name, ids, chain, build=1):
        super().__init__(net, name)
        s.ids, s.chain, s.build, s.named, s.fault = ids, chain, build, set(), None      # ids: the own secret keys by public key; chain: its name and the key of its operator
        s.disk = dict(at=0, eras={}, epoch=0, view=0, root={}, record={}, signed={}, choice={}, queue={}, key={}, files={}, share={}, own={}, whole={}, echo={}, ready={}, done={}, col={}, failed=set(), spurned=set(),
                      refused=set(), seed={}, final={}, sets={}, blocks={}, finals=set(), tip=None, began=-1, entered={0}, stop=-1, wanted=set(), noted={}, nullified=set(), plan=None)
        s.restart()

    def restart(s): s.points, s.mem = {}, dict(heard={}, files={}, signed={}, echo={}, ready={}, final={}, whole={}, blocks={}, stop=-1)
    def last(s, b): return b["height"] == s.disk["began"] + LEN if s.keeps("began") else b["height"] % LEN == LEN - 1
    def store(s, rule, what): return s.disk[what] if s.keeps(rule) else s.mem[what]
    def both(s, what): return s.mem[what] | s.disk[what]
    def halted(s): return max(s.mem["stop"], s.disk["stop"]) >= s.disk["epoch"]
    def note(s, epoch, digest, view): s.disk["noted"][epoch, digest] = max(view, s.disk["noted"].get((epoch, digest), 0))
    def prune(s): s.disk["noted"] = {k: v for k, v in s.disk["noted"].items() if k[0] >= s.disk["epoch"]}
    def lift(s): s.mem["stop"] = s.disk["stop"] = -1
    def sid(s, era, attempt): return H("sid", era, attempt, s.dsc(era)["keys"])

    def dsc(s, era):
        if era not in s.disk["eras"]:
            raise Refused("fields")
        return s.disk["eras"][era]

    def built(s, era):
        s.need(build=s.build == s.dsc(era)["version"])
        return s.dsc(era)

    # Finality, halts and committees.
    @step("at", "epoch", "block", "kind", "view?", "below?", "votes?", "size?")
    def see(s, at, epoch, block, kind, view=0, below=(), votes=None, size=None):
        """A finalization of this epoch makes the block final, with the blocks below it from the place at on."""
        s.need(final=kind == "final", order=at == s.disk["at"], block_epoch=epoch >= s.disk["epoch"], later_held=epoch <= s.disk["epoch"])
        s.note(epoch, H(block), view)
        return all([s.apply(b, votes, size) for b in (*below, block)])

    def apply(s, block, votes, size):
        d = s.disk
        good = lambda era, c: era in d["root"] and c["party"] in range(len(s.dsc(era)["keys"])) and s.net.valid(s.dsc(era)["keys"][c["party"]], c["sig"], "choice", d["root"][era][1], c["party"], c["helpers"])
        if not s.keeps("item alone") and not all(good(*x) for x in block["choices"]):
            raise Refused("item")
        d["at"], d["tip"], d["blocks"][H(block)] = d["at"] + 1, H(block), block
        d["finals"].add(H(block))
        if block["era"]:
            e = block["era"] | (dict(chain=s.chain[0]) if s.keeps("own chain") else {})
            d["plan"] = None
            if not s.keeps("place"):
                s.name = next((i for i, k in enumerate(e["keys"]) if k in s.ids), s.name)
            d["eras"][era_name(s.net, e)] = e | dict(votes=e["votes"] if s.keeps("list") or votes is None else votes, N=len(e["keys"]) if s.keeps("size") or size is None else size)
        for era, attempt, root, proof in block["roots"]:
            if era not in d["root"] or not s.keeps("first root"):
                if d["root"].get(era, ())[:2] != (attempt, root):
                    d["record"].pop(era, None)
                    d["key"] = {k: v for k, v in d["key"].items() if k[0] != era}
                d["root"][era] = attempt, root, proof
        for era, r in [x for x in block["choices"] if good(*x)] + block["regs"]:
            if era in d["record"] or era in d["root"] and s.keeps("wait record" if "kd" in r else "choices wait"):
                d["queue"].setdefault(era, []).append(r)
        for x in block["sets"]:
            if (x["era"], x["label"]) not in d["sets"] or not s.keeps("first set"):
                d["sets"][x["era"], x["label"]] = x["parties"]
        if s.last(block):
            s.enter(d["epoch"] + 1, block)
            if not s.keeps("stop lasts"):
                s.lift()
            if not s.keeps("keep noted"):
                s.prune()
        s.offer()
        return True

    def enter(s, epoch, block):
        s.disk |= dict(epoch=epoch, view=0, began=block["height"])
        s.disk["entered"].add(epoch)

    def offer(s):
        d = s.disk
        for era in d["record"]:
            for r in d["queue"].pop(era, []):
                if "kd" not in r:
                    if (era, r["party"]) not in d["choice"] or not s.keeps("first choice"):
                        d["choice"][era, r["party"]] = r["helpers"]
                elif s.net.registered(s.dsc(era)["keys"], d["root"][era][1], r):
                    d["key"].setdefault((era, r["party"]), r["kd"])

    @step("epoch", "sig")
    def stop(s, epoch, sig):
        """The operator stops this place for an epoch. It gives its notarization of the highest view in this epoch, or of the highest block if this reading is played."""
        s.need(operator=s.net.valid(s.chain[1], sig, "stop", epoch))
        at = s.disk if s.keeps("store stop") else s.mem
        at["stop"] = max(at["stop"], epoch) if s.keeps("highest stop") else epoch
        mine = [dict(epoch=e, view=v, digest=g, block=s.both("blocks").get(g)) for (e, g), v in s.disk["noted"].items() if e == epoch]
        return dict(place=s.name, epoch=epoch, best=highest(s, mine))

    @step("block", "epoch", "sig", "below?")
    def resume(s, block, epoch, sig, below=()):
        """The operator starts the chain again after a halt. below holds the blocks above the own last final one, up to the named one."""
        d, links = s.disk, [s.disk["tip"]] + [H(b) for b in below]
        s.need(operator=s.net.valid(s.chain[1], sig, "resume", H(block), epoch), start_block=links[-1] == H(block) and all(b["parent"] == g for b, g in zip(below, links)),
               epoch_once=epoch > d["epoch"] + sum((b["height"] - (d["began"] if s.keeps("began") else -1)) % LEN == 0 for b in below))
        [s.apply(b, None, None) for b in below]
        s.enter(epoch, block)
        s.prune()
        if not s.keeps("pair lifts"):
            s.lift()
        return True

    @step("plan")
    def told(s, plan):
        """The rule by which the chain fixes committees."""
        s.need(well_formed=all(len(k) == 32 for k in plan[0]))
        s.disk["plan"] = plan

    @step("digest")
    def serve_block(s, digest): return s.both("blocks").get(digest) if s.keeps("serve block") else None

    @step("epoch", "digest", "view?", "block?")
    def noted(s, epoch, digest, view=0, block=None):
        """A notarization that the engine has accepted, with the block if it has come."""
        s.note(epoch, digest, view)
        if block and H(block) == digest:
            s.disk["blocks"][digest] = block

    @step("era", "points")
    def join(s, era, points):
        """A process of the key session holds points of the pads while it runs."""
        s.points[era] = points

    @step("era", "attempt", "record")
    def sign_root(s, era, attempt, record):
        if not all(len(k) == 32 for k in s.built(era)["keys"]):
            raise Refused("base")
        root = H("root", record)
        s.points.pop(era, None)      # as the base
        s.store("store record", "signed")[root] = era, record
        return s.net.sign(s.ids[s.dsc(era)["keys"][s.name]], "root", s.sid(era, attempt), root)

    @step("root")
    def serve_record(s, root):
        """Until the era ends."""
        era, record = s.both("signed").get(root, (None, None))
        return record if era and not any(s.dsc(era)["first"] < e["first"] <= s.disk["epoch"] for e in s.disk["eras"].values()) else None

    def erase(s, era):
        if s.keeps("erase"):
            s.points.pop(era, None)

    @step("block", "data")
    def vote_block(s, block, data):
        d, e = s.disk, block["era"]
        s.need(stopped=not s.halted())
        if (era := s.era_of(d["epoch"])) not in list(d["eras"])[:1] + [None]:      # a vote carries the token of the loaded share, in each era after the first
            s.load(era)
        if (era, s.name) in d["key"]:      # in the first era, the blocks up to the own key stand for the start on trust
            s.erase(era)
        if not all(x["party"] in range(len(s.dsc(era)["keys"])) for era, x in block["choices"] + block["regs"]):
            raise Refused("fields")
        if s.keeps("proposed again") and (d["epoch"], H(block)) in d["noted"]:
            return True
        up, here, final = s.both("blocks").get(block["parent"]), (d["epoch"], block["parent"]) in d["noted"], block["parent"] in d["finals"]
        s.need(parent=up is not None or d["at"] == 0, parent_epoch=d["at"] == 0 or final or here, last_final=here or not final or block["parent"] == d["tip"],
               child_of_last=not (up and s.last(up) and H(up) not in d["finals"]), height=not up or block["height"] == up["height"] + 1)
        if e and d["eras"]:
            s.need(planned=(e["keys"], e["votes"], e["version"]) == d["plan"], first_epoch=e["first"] == d["epoch"] + LEAD)
        for era, attempt, root, proof in block["roots"]:
            s.need(signatures_in_block=proof is not None)
            s.need(voter_root=lambda: root in data and s.net.fetch(s.sid(era, attempt), s.dsc(era)["keys"], root, data[root][0], proof or data[root][1]))
        for x in block["sets"]:
            s.rows(x["era"], x["label"], x["parties"], data, "set")
        s.store("store block", "blocks")[H(block)] = block
        return True

    @step("era", "record", "proof?")
    def fetch(s, era, record, proof={}):
        if era not in s.disk["root"]:
            raise Refused("fields")
        attempt, root, held = s.disk["root"][era]
        s.disk["record"][era] = s.net.fetch(s.sid(era, attempt), s.dsc(era)["keys"], root, record, held or proof)
        s.offer()
        return True

    @step("era", "files")
    def choose(s, era, files):
        root = s.built(era) and s.disk["root"][era][1]
        pick = tuple(sorted(h for h, x in files.items() if s.net.sound(root, s.name, h, x))[:faulty(s.dsc(era)["keys"]) + 1])
        if era not in s.disk["record"] or len(pick) <= faulty(s.dsc(era)["keys"]):
            raise Refused("base")
        s.store("store files", "files").update({(root, h): files[h] for h in pick})
        return dict(party=s.name, helpers=pick, sig=s.net.sign(s.ids[s.dsc(era)["keys"][s.name]], "choice", root, s.name, pick))

    @step("era", "files")
    def register(s, era, files):
        if era not in s.disk["record"]:
            raise Refused("base")
        root = s.built(era) and s.disk["root"][era][1]
        have = files | {h: x for (r, h), x in s.both("files").items() if r == root}
        s.disk["share"][era], out = s.net.register(era, root, s.name, s.ids[s.dsc(era)["keys"][s.name]], s.disk["choice"].get((era, s.name), ()), have, build=s.build)
        return out

    def final_key(s, era, i):
        if s.keeps("key era"):
            return s.disk["key"].get((era, i))
        return next((v for k, v in s.disk["key"].items() if k[1] == i), None)

    def load(s, era):
        share = s.disk["share"].get(era)
        if share is None:
            raise Refused("fields")
        s.built(era)
        s.need(load=s.net.vk(era, s.name, share) == s.disk["key"].get((era, s.name)))
        return share

    # Coins, echoes and windows.
    @step("era", "label")
    def send(s, era, label):
        share, net = s.load(era), s.net
        if (era, label) not in s.disk["own"] or not s.keeps("stored window"):
            fresh = not s.keeps("coins")      # without the rule: fresh coins, and masks that hash the counter of the attempt
            kd = net.vk(era, s.name, share)
            w = net.make(era, s.name, share, label, search=s.build, coins=s.fresh() if fresh or s.fault == "coin" else None, masks=0 if fresh else None, spoil=s.fault == "digit")[0]
            s.need(own_test=lambda: net.accept(era, s.name, kd, label, w))
            s.disk["own"][era, label] = w, net.sign(s.ids[s.dsc(era)["keys"][s.name]], context(net, "window"), window_digest(era, s.name, label, kd, w)), kd
        w, sig, kd = s.disk["own"][era, label]
        return dict(era=era, sender=s.name, label=label, window=w, sig=sig, kd=kd)

    @step("era", "digest")
    def attest(s, era, digest):
        """Another use of the lasting key."""
        return s.net.sign(s.ids[s.dsc(era)["keys"][s.name]], context(s.net, "other"), digest)

    def say(s, kind, slot, digest): return dict(kind=kind, slot=slot, digest=digest, place=s.name, sig=s.net.sign(s.ids[s.dsc(slot[0])["keys"][s.name]], *word(s.net, kind, slot, digest, s.name)))

    @step("era", "sender", "label", "window", "sig", "kd?")
    def echo(s, era, sender, label, window, sig, kd=None):
        slot, key = (era, sender, label), s.final_key(era, sender) if s.keeps("echo key") or kd is None else kd
        if key is None and not s.keeps("hold echo"):      # dropped: a window that comes while no key is final is refused for good
            s.disk["spurned"].add(slot)
        if key is None or slot in s.disk["spurned"] or sender not in range(len(s.dsc(era)["keys"])) or label[0] > 1:
            raise Refused("held")
        g = window_digest(era, sender, label, key, window)
        s.need(window_signature=s.net.valid(s.dsc(era)["keys"][sender], sig, context(s.net, "window"), g), one_echo=s.both("echo").get(slot, g) == g)
        s.store("keep whole", "whole")[g] = dict(window=window, kd=kd)
        s.store("store echo", "echo")[slot] = g
        if not s.keeps("delivered"):
            s.disk["done"].setdefault(slot, g), s.column(slot)
        return s.say("echo", slot, g)

    @step("kind", "slot", "digest", "place", "sig")
    def hear(s, kind, slot, digest, place, sig):
        keys = s.dsc(slot[0])["keys"]
        f = faulty(keys)
        if place not in range(len(keys)) or kind not in ("echo", "ready"):
            raise Refused("fields")
        s.need(word_signature=s.net.valid(keys[place], sig, *word(s.net, kind, slot, digest, place)))
        got = s.mem["heard"].setdefault((kind, slot, digest), [])
        got += [place] * (place not in got or not s.keeps("word distinct"))
        count = lambda k: len(s.mem["heard"].get((k, slot, digest), ()))
        if count("ready") >= (quorum(len(keys)) if s.keeps("deliver count") else f + 1):
            s.disk["done"].setdefault(slot, digest), s.column(slot)
        if count("echo") >= (quorum(len(keys)) if s.keeps("echo count") else f + 1) or count("ready") >= (f + 1 if s.keeps("ready count") else 1):
            s.need(one_ready=s.both("ready").get(slot, digest) == digest)
            s.store("store ready", "ready")[slot] = digest
            return s.say("ready", slot, digest)

    @step("slot")
    def words(s, slot): return [s.say(k, slot, s.both(k)[slot]) for k in ("echo", "ready") if slot in s.both(k) and s.keeps("serve words")]

    @step()
    def ask(s):
        """The slots for which it asks all places: each place and label that is due and not delivered."""
        d = s.disk
        if not s.keeps("ask"):
            return sorted({x for _, x, _ in s.mem["heard"]} | set(s.both("echo")))
        due = {([k for k, y in d["eras"].items() if y["first"] <= e][-1], x) for e in range(max(0, d["epoch"] - 1), d["epoch"] + LEAD + 1) for x in (locate(e, 0)[0], (1, e, 0))} | d["wanted"]
        due |= {(s.era_of(d["epoch"]), (1, d["epoch"], k)) for k in range(1, (d["view"] + AHEAD - B0) // VIEWS + 1)}
        return [(era, i, x) for era, x in sorted(due) for i in range(len(d["eras"][era]["keys"])) if (era, i, x) not in d["done"]]

    @step()
    def ask_sender(s): return [x for x in s.ask() if x not in s.both("echo")] if s.keeps("ask sender") else []

    @step()
    def lacks(s):
        [s.column(slot) for slot in s.disk["done"]]
        return [(slot, g) for slot, g in s.disk["done"].items() if slot not in s.disk["col"] and slot not in s.disk["failed"]]

    @step("digest")
    def serve(s, digest): return s.both("whole").get(digest)

    @step("slot", "window", "kd?")
    def take(s, slot, window, kd=None):
        g, key = s.disk["done"].get(slot), s.final_key(slot[0], slot[1])
        if g is not None and key is None and not s.keeps("hold window"):      # dropped: bytes that come while no key is final fail the slot
            s.disk["failed"].add(slot)
        if g is None or key is None:
            raise Refused("held")
        s.need(bytes=window_digest(*slot, key if s.keeps("echo key") or kd is None else kd, window) == g)
        s.store("keep whole", "whole").setdefault(g, dict(window=window, kd=kd))
        s.column(slot)

    def column(s, slot):
        d, key = s.disk, s.final_key(slot[0], slot[1])
        if slot in d["col"] or slot in d["failed"]:
            return
        if key is not None and (x := s.both("whole").get(d["done"][slot])):
            if col := s.net.accept(slot[0], slot[1], key if s.keeps("final key") else x["kd"] or key, slot[2], x["window"]):
                d["col"][slot] = col
            else:
                d["failed"].add(slot)

    # Eras and stored rows.
    def era_of(s, epoch, copy=None):
        """The era whose span holds the epoch, or None while the epoch before has not ended."""
        if epoch not in s.disk["entered"] and s.keeps("epoch ended"):
            return None
        if not s.keeps("era of epoch") and copy in s.disk["eras"]:
            return copy
        return ([None] + [k for k, e in s.disk["eras"].items() if e["first"] <= epoch])[-1]

    def cols(s, era, label): return {i: c for (e, i, x), c in s.disk["col"].items() if (e, x) == (era, label)}

    @step("kind", "epoch", "view", "block")
    def vote(s, kind, epoch, view, block):
        s.need(stopped=not s.halted(), view=(epoch, view) == (s.disk["epoch"], s.disk["view"]))
        era = s.era_of(epoch)
        share, (label, p) = s.load(era), locate(epoch, view)
        s.erase(era)
        token = s.net.make(era, s.name, share, label)[1][p]
        if kind:
            s.disk["nullified"].add((epoch, view))
        return dict(kind=kind, epoch=epoch, view=view, block=block, place=s.name, token=token, sig=s.net.sign(s.vote_key(era), string(s.net, "vote", kind, era, epoch, view, block, s.name, token)))

    def vote_key(s, era): return next(s.ids[k] for k in (s.dsc(era)["votes"][s.name], *s.dsc(era)["votes"]) if k in s.ids)

    def signed(s, era, kind, epoch, view, block, place, token, sig):
        votes = s.dsc(era)["votes"]
        return place in range(len(votes)) and s.net.valid(votes[place], sig, string(s.net, "vote", kind, era, epoch, view, block, place, token))

    @step("kind", "epoch", "view", "block", "place", "token", "sig", "era?")
    def check(s, kind, epoch, view, block, place, token, sig, era=None):
        """True, hold, or False, which names the place."""
        if (era := s.era_of(epoch, era)) is None:
            return HOLD
        if kind > 1:
            raise Refused("fields")
        s.need(vote_signature=lambda: s.signed(era, kind, epoch, view, block, place, token, sig))
        out = s.net.check(s.cols(era, locate(epoch, view)[0]).get(place), era, place, epoch, view, token)
        if out == HOLD and s.keeps("hold vote") or out is True:
            return out
        s.named.add(place)
        return False

    @step("kind", "epoch", "view", "block", "votes")
    def assemble(s, kind, epoch, view, block, votes):
        good = {v["place"]: v for v in votes if s.check(**v) is True and (v["epoch"], v["view"]) == (epoch, view) and ((v["kind"], v["block"]) == (kind, block) or not s.keeps("one string"))}
        T = quorum(s.dsc(s.era_of(epoch))["N"])
        return certificate(kind, epoch, view, block, [good[i] for i in sorted(good)[:T]]) if len(good) >= T else None

    @step("kind", "epoch", "view", "block", "signers", "tokens", "sigs", "era?", "seed?")
    def read(s, kind, epoch, view, block, signers, tokens, sigs, era=None, seed=None):
        d, name = s.disk, H(kind, epoch, view, block, signers, tokens, sigs)
        if not s.keeps("enter view"):
            d["view"] = max(d["view"], view + 1)
        if name in d["refused"] or kind > 1 or len(sigs) != len(signers) or len(tokens) != len(signers):
            raise Refused("base")
        if (era := s.era_of(epoch, era)) is None:
            return HOLD
        s.need(cert_signatures=lambda: all(s.signed(era, kind, epoch, view, block, *x) for x in zip(signers, tokens, sigs)))
        out = s.net.verdict(era, s.dsc(era)["N"], epoch, view, signers, tokens, s.cols(era, locate(epoch, view)[0]))
        if out == HOLD and s.keeps("wanted"):
            d["wanted"].add((era, locate(epoch, view)[0]))
        if out == HOLD and not s.keeps("hold cert"):
            d["refused"].add(name)
        if out == HOLD and (s.keeps("own seed") or seed is None):
            return HOLD
        out = seed if out == HOLD else out
        d["seed"][epoch, view, block] = out
        if epoch == d["epoch"]:
            d["view"] = max(d["view"], view + 1)
        return out

    @step("epoch", "view", "block", "seed?")
    def finalize(s, epoch, view, block, seed=None):
        era, mine = s.era_of(epoch), s.disk["seed"].get((epoch, view, block))
        mine = mine if s.keeps("finalize seed") or seed is None else seed
        if mine is None or era is None or not block or (epoch, view) in s.disk["nullified"]:
            raise Refused("base")
        s.need(stopped=not s.halted(), finalize_epoch=epoch == s.disk["epoch"], finalize_once=s.both("final").get((epoch, view), (block, mine)) == (block, mine))
        s.erase(era)
        if s.keeps("note first"):
            s.note(epoch, block, view)
        s.store("journal", "final")[epoch, view] = block, mine
        return mine, s.net.sign(s.vote_key(era), string(s.net, "final", 2, era, epoch, view, block, seed=mine))

    @step()
    def expire(s):
        """Rows go when the epoch after the last one that their label serves has ended, and stored finalize votes go with them."""
        gone = lambda label: view_at(label, VIEWS - 1)[0] + 1 < s.disk["epoch"]
        s.disk["col"] = {k: v for k, v in s.disk["col"].items() if not gone(k[2])}
        s.disk["final"] = {k: v for k, v in s.disk["final"].items() if not gone(locate(*k)[0])}

    # Flags, pairs and restarts.
    def rows(s, era, label, parties, data, who):
        e, have = s.dsc(era), s.cols(era, label)
        s.need(**{who + "_count": len(parties) == quorum(e["N"]), who + "_distinct": rising(parties), who + "_rows": all(i in have for i in parties)})
        return [have[i]["low"] if i in have else data[i] for i in parties]

    @step("era", "label", "parties", "data", "gamma?")
    def flag(s, era, label, parties, data, gamma=None):
        """The components that this set flags."""
        N, lows = s.dsc(era)["N"], s.rows(era, label, parties, data, "flag")
        margin = (2 if s.keeps("margin") else 1) * (bound(N) if s.keeps("bound") or gamma is None else gamma)
        return [j for j in range(J) if any(near(sums(N, parties, lows, j), s.net.G, margin)[:4 if s.keeps("each coefficient") else 2])]

    @step("era", "label", "parties?")
    def act(s, era, label, parties=None):
        """What a rule that acts on a flag reads."""
        S = s.disk["sets"].get((era, label)) if s.keeps("named set") or parties is None else parties
        if S is None or not all(i in s.cols(era, label) for i in S):
            return HOLD
        N = s.dsc(era)["N"]
        return [j for j in range(J) if any(near(sums(N, S, [s.cols(era, label)[i]["low"] for i in S], j), s.net.G, 2 * bound(N)))]


def certificate(kind, epoch, view, blk, votes): return dict(kind=kind, epoch=epoch, view=view, block=blk, signers=tuple(v["place"] for v in votes), tokens=tuple(v["token"] for v in votes), sigs=tuple(v["sig"] for v in votes))


def highest(s, xs): return max(xs, key=lambda x: x["view"] if s.keeps("by view") else x["block"]["height"] if x["block"] else -1, default=None)


class Operator(Party):
    def __init__(s, net): super().__init__(net, "operator"); s.pairs = {}

    @step("block", "epoch", "stands", "tip", "below")
    def named(s, block, epoch, stands, tip, below):
        """The operators take the pair themselves. tip is the digest of their last final block, and below holds the blocks above it, up to the named one."""
        links = [tip] + [H(b) for b in below]
        s.need(pair_test=epoch > stands, pair_links=links[-1] == H(block) and all(b["parent"] == g for b, g in zip(below, links)))
        s.pairs[epoch] = block
        return True

    @step("stands")
    def hand(s, stands):
        """The next pair for a node that stands in this epoch."""
        left = sorted(e for e in s.pairs if e > stands)
        return left and (s.pairs[e := left[0 if s.keeps("pair order") else -1]], e)

    @step("journals", "epoch", "began", "tip", "T")
    def pair(s, journals, epoch, began, tip, T):
        """The block of a start, from the answers of stopped places, and whether the step is repeated for the next epoch. epoch, began and tip come from the chain as the operators read it."""
        journals = [x for x in journals if (x["epoch"] == epoch or not s.keeps("answer epoch")) and (not x["best"] or x["best"]["epoch"] == epoch or not s.keeps("start epoch"))]
        s.need(own_pair=epoch >= max(s.pairs, default=0), stops=len({x["place"] for x in journals} if s.keeps("answer distinct") else journals) >= T)
        best = highest(s, [x["best"] for x in journals if x["best"]])
        if best and H(best["block"]) != best["digest"]:
            raise Refused("held")
        b = best["block"] if best and s.keeps("highest") else tip
        return b, s.keeps("repeat") and b["height"] == began + LEN


class Client(Party):
    """It holds no rows. The eras and the epoch in progress come from its own chain."""

    def __init__(s, net, eras, epoch=0): super().__init__(net, "client"); s.eras, s.epoch = {era_name(net, e): e for e in eras}, epoch

    @step("epoch", "view", "block", "seed", "votes", "era?", "keys?")
    def take(s, epoch, view, block, seed, votes, era=None, keys=None):
        s.need(client_ended=epoch <= s.epoch)
        own = [k for k, e in s.eras.items() if e["first"] <= epoch][-1]
        era = own if s.keeps("client era") or era not in s.eras else era
        keys = s.eras[era]["votes"] if s.keeps("client list") or keys is None else keys
        places = [i for i, _ in votes]
        if len(seed) != 32 or not all(i in range(len(keys)) for i in places):
            raise Refused("fields")
        s.need(client_distinct=rising(places), client_count=len(places) >= quorum(len(keys)))
        if len(places) <= faulty(keys):      # with the count of T dropped, f + 1 votes serve
            raise Refused("few votes")
        s.need(client_signature=lambda: all(s.net.valid(keys[i], sig, string(s.net, "final", 2, era, epoch, view, block, seed=seed)) for i, sig in votes))
        return seed
