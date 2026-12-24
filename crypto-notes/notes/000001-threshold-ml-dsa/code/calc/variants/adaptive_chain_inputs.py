"""The group key on a chain under falls and late reads (proofs/adaptive-gyre.md, section 5): plays for the rules of Tables D and E that Table 8 lists, and for the limits in section 8.

Run:  python3 adaptive_chain_inputs.py   (about one minute)

Parties take messages, among 4 and 7. Key generation and resharing keep the steps and tests of lasting_key_tied.py and lasting_key_moves.py. Channels, key step, two pools and files of the robust form
run on one small model with true dealings and an ideal dealer of shares. Outputs and seeds of section 4 of specs/group-key.md run on another, with an ideal engine and no votes.
Values are linear forms over a small field, and the rank of the view decides what shows. Hashes, KEM, signatures, commitments and proofs are ideal, and known coins of a proof show its witness.
A fall in key generation shows a list of values. No simulator, sampler, lattice commitment or signature of ML-DSA runs.
A play reads messages, corrupt parties and what it is said to read. Where the gain is a lost simulation, the play asks for the event itself:
an erased mask or opening comes back at a fall, or the mask of a party that never falls shows beside its commitment.
"""
import sys

import lasting_key_moves as moves
import lasting_key_sessions as sessions
from _adaptive_chain_time import *

moves.Node = Mover
sizes = lambda play, *a, **k: [lambda n, N=N: play(n, N, *a, **k) for N in (4, 7)]


def picked(n, N, hears=True, h=1):
    """A picked run beside f - 1 cheaters. Without hears, the first party never reads the pick. Then party h falls."""
    ms, K = start(n, N, {2} if N == 7 else ())
    rec = next(r for num in range(CAP) if (r := record(lead(n, ms, K, num))))
    who = ms if hears else ms[1:]
    assert all(opened(n, who, rec, echoes(who, K, rec)))
    [m.fall() for m in bad(ms) + [ms[h - 1]]]
    return rec["fields"]["number"]


def back(n, N, hears=True, last=False): return n.knows(n.masks[picked(n, N, hears, h := quorum(range(N)) if last else 1), h][0])


def reopened(n, N):
    num = picked(n, N)
    n.settle()
    return n.opening[num, 1] in n.known


def pinned(n, N, how):
    """f cheaters, one of them the coordinator. The last honest member j of the set shows its seed, and the first one never falls. With sum, the check fails at all honest members."""
    ms, K = start(n, N, {2, 5} if N == 7 else {2}, True)
    j, old, nums = 3 if N == 4 else 4, {}, theirs(ms, K)
    last = 3 if "new round first" not in n.drop else 5      # the reply that the signed round answers
    if how in ("replay", "view"):
        num = nums.pop(0)
        out = lead(n, ms, K, num, stop=last + 1)
        old = dict(out[j]["entry"], **(dict(view=H_view(ms, num)) if how == "view" else {}))
    for num in nums:
        tag = ("key", num)

        def before(k, who, log):
            if how == "entry":      # after the commitments, j alone gets a reply that misses its own entry
                k == 6 and n.show(who[j].reply(**log[-1][j]))
                return k != 6
            if k == (6 if how == "late" else last) and how != "sum":
                x = n.show(who[j].exit(tag=tag))
                if x is None or how in ("late", "both"):
                    return how == "both"
                who[j] = g = ghost(n, ms, j, num, x["exit"], log)
                before.ghost = g

        def change(k, msgs):
            if how == "sum" and k == 5:
                msgs[2]["terms"] = msgs[2]["terms"] + vec([int(i == 4 * j) for i in range(len(msgs[2]["terms"]))])
            if k == last + 1 and (g := getattr(before, "ghost", None)):
                view = g.mem[tag].view
                e = {"key": dict(sig=g.sign(*g.said(view)), vk=g.own), "place": msgs[2]["entry"]}.get(how, old or dict(sig=n.rng.bytes(32)))
                msgs[j]["entry"] = g.mem[tag].sent["entry"] = e
            return msgs
        lead(n, ms, K, num, before, change)
        [m.fall() for m in bad(ms)]
        if n.shown.get((num, 1)) in n.known and n.knows(n.masks[num, 1][0]):
            return True


def H_view(ms, num): return ms[1].mem["key", num].view      # the view that the cheater at place 2 holds


def passed_off(n, N):
    """Signatures of the round stand in the record of a run that did not commit."""
    ms, K = start(n, N, {2, 5} if N == 7 else {2}, True)
    num = theirs(ms, K)[0]
    out = lead(n, ms, K, num, stop=4)
    x = dict(number=num, S=tuple(out), view=H_view(ms, num), shift=vec([1, 2]), keys={j: [H(j), H(j, 1)] for j in out})
    return bool(echoes(good(ms), K, dict(fields=x, sigs={j: m["entry"]["sig"] for j, m in out.items()})))


def found(n, N, how):
    """An honest coordinator at the signed round, where the cheater at place 2 is silent, signs falsely, or signs and sends nothing more. Honest parties count as silent, or the cheater is not found."""
    ms, K = start(n, N, {2}, True)
    S, came = tuple(range(1, quorum(K) + 1)), {}
    L = Lead(n, K, S, H((n.chain, K, S, K[0], 0, b"n")))

    def change(k, msgs):
        if k == 4 and how == "false":
            msgs[2] = dict(entry=dict(sig=n.rng.bytes(32)))
        came.update(msgs)
        return msgs

    def before(k, who, log):
        if k < 4:
            return True
        for rep in log:      # it forms the view from its own replies
            L.view = H(L.view, rep[1]["entries"], rep[1]["sums"])
        [L.take(j=j, sig=m["entry"]["sig"]) for j, m in came.items() if j != 2 or how != "silent"]
        return L.took == set(S)      # it replies only on signatures of all
    out = lead(n, ms, K, 0, before, change, stop=5)
    missing = [j for j, m in out.items() if L.took == set(S) and (m is None or j == 2 and how == "quiet")]
    silent = L.give_up(exits=[j for j in out if j != 2 and ms[j - 1].exit(tag=("key", 0))], missing=missing)
    return set(silent) - {2} if how == "silent" else 2 not in set(silent) | L.named


def junk(n, N):
    """No cheater. After the round of each run an outsider sends one frame on a wrong link, and all numbers are spent."""
    ms, K = start(n, N, (), True)
    tap = lambda k, who, log: who[1].reply(**dict(log[-1][1], link=n.rng.bytes(32))) if k == 5 else None
    return not any(record(lead(n, ms, K, num, tap)) for num in range(CAP))


def unnamed(n, N, signed=True):
    """The price: one false padded value ends the run after the round, and no honest seed shows. With no signed round the honest members exit."""
    ms, K = start(n, N, {2}, signed)
    tap = lambda k, msgs: {j: dict(m, terms=m["terms"] + vec([int(j == 2 and i == 4) for i in range(len(m["terms"]))])) if lists(msgs) else m for j, m in msgs.items()}
    ends = [lead(n, ms, K, num, change=tap) for num in range(4)]
    [m.fall() for m in bad(ms)]
    return "row degree" in {r[2] for r in n.refused} and not any(record(x) for x in ends) and not n.close() & set(n.seeds)


def shifted(n, N, signed):
    """A row of the base, since the steps of key generation are copied: the coordinator shifts each point, and the mask of the rows takes the shift back. A false key is stored."""
    ms, K = start(n, N, {2, 5} if N == 7 else {2}, signed)
    tap = lambda k, msgs: {j: dict(m, terms=m["terms"] + vec([0] * 4 + [j == 2, 0, 0, -(j == 2)] * quorum(K))) if lists(msgs) else m for j, m in msgs.items()}
    rec = next((r for num in theirs(ms, K) if (r := record(lead(n, ms, K, num, change=tap)))), None)
    return bool(rec) and any(opened(n, ms, rec, echoes(ms, K, rec))) and false(n, ms, K, rec)


def chosen(n, N):
    """The network holds back the acknowledgements of the honest newcomers whose commitments are least. All honest dealers of four resharings reveal these."""
    hits = []
    for _ in range(4):
        w = moves.Scene(n, N, 2)
        name_, new, f = digest(w.tip), w.K[1], faults(w.K[1])
        for d in good(w.K[0]):
            d.deal(name=name_)
            sent = {j: d.send(name=name_, to=x.vk, **x.key(name=name_, dealer=d.vk)) for j, x in enumerate(new, 1)}
            skip = sorted((j for j in sent if not new[j - 1].corrupt), key=lambda j: sent[j].get("com", sent[j]["tie"]))[:f]
            b = d.message(name=name_, acks=[(j, x.vk, x.ack(name=name_, **sent[j])) for j, x in enumerate(new, 1) if j not in skip])["body"]
            hits.append(set(skip) == set(sorted((j for j in sent if not new[j - 1].corrupt), key=lambda j: b["coms"][j - 1])[:f]))
    return all(hits)


def left(n, N, how):
    """Two resharings with f revealed places each, and all erase as the base asks. Then one memory or one seed of an old party is read beside f cheaters."""
    f = faults(range(N))
    w = moves.Scene(n, N, 3, revealed=f)
    for i in (0, 1):
        w.move(i, lambda d: moves.places(w.K[i + 1], good(w.K[i + 1]))[-f:])
    assert all(m.store.get("outputs") for m in good(w.K[2])) and not any(m.store.get("outputs") for m in good(w.K[0]) + good(w.K[1]))
    m = good(w.K[0])[f] if how == "dealer" else good(w.K[1])[0]
    n.show([m.seed, m.store] if how == "seed" else m.mem)
    return w.shows()


def ciphertexts(n, starts=6):
    w = moves.Scene(n, 4, 2)
    name_, d, x = digest(w.tip), w.K[0][0], w.K[1][0]
    k = x.key(name=name_, dealer=d.vk)
    for _ in range(starts):
        d.restart(), d.deal(name=name_), d.send(name=name_, to=x.vk, **x.key(name=name_, dealer=d.vk))
    return sum(ek == k["ek"] for ek, _ in n.kem)


def binds(n):
    """A challenger sends a true ciphertext and a uniform string, and at the fall it sets the pad to fit the body that it draws then.
    The reader takes the key from the ciphertext and the decapsulation key, and opens the string to another body."""
    o, (dk, ek), sent, body = Oracle(n), n.pair("kem"), n.rng.bytes(32), n.rng.bytes(32)
    ct, key_ = n.encaps(ek, n.rng.bytes(32))
    o.set(key_, "name", xor(sent, body))
    return xor(sent, o.pad("new oracle pad", n.decaps(dk, ct), "name")) != body


def files(n, N, more=0):
    """f parties fall, the files and parts of f others are read, and the shares of f further ones are revealed."""
    f = faults(range(N))
    w = Epochs(n, N, range(1, f + 1), f)
    run = [w.key] + list(n.stream(n.rng.bytes(32), f + 1, "run"))
    n.show([run[0] - run[1]] + [value(run[1:], j) for j in range(1, f + 1)])
    assert w.open()
    for j, m in list(enumerate(w.ms, 1))[f:2 * f + more]:
        m.store["stored run"] = value(run[1:], j)
        w.files(m)
        n.show([m.store[x] for x in ("share", "opening", "pair key", "decryption key", "seed of a proof", "stored run") if not n.on("new read " + x)] + [m.seed] * (not n.on("new read seed")))
        g = Keeper(n, "ghost", True)
        g.sk, g.vk, g.list, g.epoch = m.sk if not n.on("new read identity key") else g.sk, m.vk, m.list, 1
        [o.give_back(e=1, asker=g.vk, sig=g.sign("ask", 1)) for o in w.ms if o is not m and w.link(g, o)]
    return w.falls()


def spread(n, N, how="low", revealed=True, disks=False):
    """f + 1 reads of memory, one in each epoch, at the lowest places or the highest. With files, copies of their files from the first epoch stand beside the reads.
    With disks, no memory is read, and f + 1 disks are read at the end, without their identity keys. The lower end of a channel holds the KEM key, and the higher one encapsulates."""
    f = faults(range(N))
    w = Epochs(n, N, (), f * revealed)
    who = w.ms[:f + 1] if how != "high" else w.ms[:-f - 2:-1]
    for e, m in enumerate(who):
        assert w.open(how == "same" and e > 0)
        [w.files(x) for x in who if e == 0 and how == "files"]
        disks or w.memory(m)
        w.close()
    [(n.tell(m.seed), n.show(m.store)) for m in who if disks]
    return w.falls()


def linked(n, N, fewer=0):
    """f + 1 reads in one epoch, each of which shows one point of the mask of one pool."""
    w = Epochs(n, N)
    assert w.open()
    n.show([m.rows()[2 + (j > 0)][0] for j, m in enumerate(w.ms[:faults(w.K) + 1 - fewer])])
    return w.falls()


def early(n, N, fewer=0):
    """f reads show decryption keys of newcomers, one epoch ahead, and one read of memory falls in the epoch."""
    f = faults(range(N))
    w = Epochs(n, N, (), f)
    assert w.open()
    w.ahead(), n.show([m.store["next key"] for m in w.ms[:f - fewer]]), w.close()
    assert w.open()
    w.memory(w.ms[f])
    return w.falls()


class Log:
    """Four committees of section 4 (or one that stays), and the outputs that the chain holds. cheats names the committees with f cheaters."""

    def __init__(w, n, N, cheats="", revealed=False, stay=False):
        f = faults(range(N))
        w.n, w.f, w.shown, w.key, w.outs, w.made = n, f, f * revealed, n.secret(1)[0], [], []
        w.A, w.B, w.C, w.D = K = [machines(n, N, range(1, f * (x in cheats) + 1), Holder, x) for x in ("a" if stay else "abcd")] * (4 if stay else 1)
        w.all = list(dict.fromkeys(sum(K, [])))
        for m in w.all:
            m.list = [committee(x) for x in K]
        w.session(w.A, w.A)

    def open(w, old, new, src, first):
        n, f = w.n, w.f
        rec, work = dict(new=new and committee(new), out=src["out"] and H(src["out"]), first=first, salt=n.rng.bytes(32)), [w.key] + list(n.stream(n.rng.bytes(32), f, "work"))
        [m.final.update({H(rec): 0}) for m in w.all]
        return sum(bool(m.join(rec=rec, point=value(work, j), **src)) for j, m in enumerate(old, 1)) > 2 * f and rec

    def session(w, old, new, src=None, first=None, final=True):
        """A resharing. first is the epoch of the first height in its record."""
        n, K, src = w.n, committee(new), src or (w.outs or [dict(out=None, cert=[])])[-1]
        if not (rec := w.open(old, new, src, len(w.outs) if first is None else first)):
            return None
        coef = [w.key] + list(n.stream(n.rng.bytes(32), quorum(K) - 1, "share"))
        absent, w.last = range(len(K) - w.shown + 1, len(K) + 1), (rec, coef)
        acks = [a for j, m in enumerate(new, 1) if j not in absent and (a := m.acknowledge(rec=rec, out=src["out"], value=value(coef, j), gives=[g for o in old if (g := o.give(rec=rec, to=m.vk, value=value(coef, j)))]))]
        got = [x for m in old if not m.corrupt and (x := m.certify(rec=rec, acks=acks, shown={j: value(coef, j) for j in absent}, coms=[H("com", value(coef, j)) for j in range(1, len(K) + 1)]))]
        if len(got) <= w.f:
            return None
        w.made.append(x := dict(out=got[0][0], cert=[g[1:] for g in got]))
        return w.take(x) if final else x

    def take(w, x, true=True):
        w.outs += [x] * true
        [m.final.update({H(x["out"]): 0}) for m in w.all]
        return x

    def link(w, rec, a, b): return (x := a.offer(rec=rec, peer=b.vk)) and (y := b.accept(rec=rec, peer=a.vk, **x)) and a.finish(rec=rec, peer=b.vk, **y)
    def move(w, x): return [m.move(**x) for m in w.all if x]
    def chain(w, *K): return all((x := w.session(a, b)) and w.move(x) for a, b in zip(K, K[1:]))

    def lost(w):
        """After a restart of all, no output of a session, on the chain or beside it, loads at f + 1 honest holders. So none has T holders, also with the shares of f cheaters."""
        [m.restart() for m in w.all]
        return not any(sum(bool(m.load(**x)) for m in good(w.all)) > w.f for x in w.made)


def gone(n, N, how):
    w = Log(n, N, "abcd")
    if how == "false":
        out = dict(w.outs[0]["out"], e=2, sid=n.rng.bytes(32))
        w.move(w.take(dict(out=out, cert=[(m.vk, m.sign("output", H(out))) for m in bad(w.A)]), False))
    elif how == "clock":
        [m.tick(e=2) for m in w.all]
    elif how in ("aside", "called"):      # two true outputs from one source, of which the chain takes the second; with called, a false log first calls the other one final
        x, y = w.session(w.A, w.B, final=False), w.session(w.A, w.C, final=False)
        w.move(w.take(x, False) if how == "called" else x)
        w.move(w.take(y))
    else:
        w.chain(w.A, w.B)
        how == "again" and w.move(w.outs[0])
    return w.lost()


def late_(n, N, how="disk"):
    """The key has moved on, and f + 1 members of a past committee are read beside its f revealed shares."""
    w, x = Log(n, N, revealed=True), None
    how == "open" and w.open(w.A, None, w.outs[0], 1)      # a signing session that the log never ends
    for a, b in {"cut": [(w.A, w.B)], "far": [(w.A, w.B)], "hops": [(w.A, w.B)] + [(w.B, w.C), (w.C, w.B)] * 4}.get(how, []):      # sessions with no final output; hops needs a false log
        x = w.session(a, b, x, 50 * (how != "cut") or 1, False)
    assert w.chain(*{"cut": (w.A, w.C), "hops": (w.A, w.D, w.A, w.D)}.get(how, (w.A, w.B, w.C, w.D)))
    [m.expose() if how in ("open", "new") else m.disk() for m in (w.B if x or how == "new" else w.A)[:w.f + 1]]
    return n.falls()


def resent(n, N, how):
    """f + 1 honest members of the first committee lag. Beside its cheaters they give again, two outputs later. Then f + 1 newcomers are read, or one beside f cheaters among them."""
    w = Log(n, N, "a" if how == "many" else "ab", True)
    lag, src, read = good(w.A)[:w.f + 1], w.outs[0]["out"], good(w.B)[:w.f + 1 if how == "many" else 1]
    for a, b in ((w.A, w.B), (w.B, w.C), (w.C, w.D)):
        x = w.session(a, b)
        rec, coef = w.last if a is w.A else (rec, coef)
        [m.move(**x) for m in w.all if m not in lag]
    for m in read:
        v = value(coef, w.B.index(m) + 1)
        assert not m.acknowledge(rec=rec, out=src, value=v, gives=[o.give(rec=rec, to=m.vk, value=v) for o in bad(w.A) + lag])
    [m.expose() for m in read + bad(w.B) * (how == "one")]
    return n.falls()


def window(n, N, how="running"):
    """f + 1 sessions on one output, in which all members deal their shares on links. One member is read for each session, beside the f revealed shares, and the read shows
    the link keys that its memory holds for this session and nothing else. All restart after each read.
    With late nobody restarts and the reads come after the key has moved to the next committee, with fewer the last read is left out, and with idle nobody deals."""
    w, reads = Log(n, N, revealed=True, stay=how != "late"), []
    keys = lambda m, rec: n.show([x.get("links") for k, x in m.mem["sessions"].items() if k[1] == H(rec)])
    for m in w.A[:w.f + 1]:
        rec = w.open(w.A, None, w.outs[0], 1)
        assert rec and all(w.link(rec, a, b) for a, b in combinations(w.A, 2)) and (how == "idle" or all(a.deal(rec=rec) for a in w.A))
        reads.append((m, rec))
        how == "late" or how == "fewer" and m is w.A[w.f] or keys(m, rec)
        how == "late" or [x.restart() for x in w.A]
    if how == "late":
        assert w.chain(w.A, w.B)
        [keys(*x) for x in reads]
    return n.falls()


def framed(n, N, fewer=0):
    """On the toy of lasting_key_sessions.py, at ten parties and on a true chain. The committee before has N members. Its f cheaters and one late identity key sign a finding on an honest member."""
    n = sessions.Engine(N)
    w = sessions.Scene(n, 10, sizes=[N, 10, 4], true=True)
    A, B, _ = w.K
    n.taken.append(("output", w.out))
    h, late = B[0].vk, bad(A) + good(A)[:1 - fewer]
    failed = [(h, committee(A), b"s", [(m.vk, n.sign(m.sk, n.chain, "finding", (b"s", h))) for m in late])]
    for _ in range(6):
        r = sessions.signing(w, B, w.out, w.cert, list(range(2, quorum(B) + 2)), failed)
        r.agree("text", 1, w.blocks[1])
        if r.attempt() or not r.found:
            break
    return r.entered and w.shows()


def pending(n, N, again=False):
    """The network holds back all ciphertexts toward the f late places. One read falls in the first epoch, and one on each late place in a later epoch.
    With again, the late places hold a channel to an earlier start of each peer in this epoch."""
    f = faults(range(N))
    w = Epochs(n, N)
    ms, late = w.ms[:2 * f + 1], w.ms[2 * f + 1:]
    coef = [w.key] + list(n.stream(n.rng.bytes(32), 2 * f, "share"))
    [m.store.update(share=value(coef, j)) for j, m in enumerate(w.ms, 1)]
    if again:
        assert all(w.link(a, b) for a in late for b in ms)
        [b.restart() for b in ms]
    [w.link(a, b) for a, b in combinations(ms, 2)], [b.accept(peer=a.vk, **n.show(a.offer(peer=b.vk))) for a in late for b in ms]
    sent = {m.vk: m.deal() for m in ms}
    assert all(m.take(**x[m.vk]) for m in ms for vk, x in sent.items() if vk != m.vk) and all(m.serve() for m in ms)
    w.memory(ms[0]), w.close()
    for a in late:
        assert w.open()
        w.memory(a), w.close()
    return w.falls()


def stayers(n, N, fewer=0):
    """One disk is read in each of f + 1 epochs, of validators that stay."""
    w = Log(n, N, revealed=True, stay=True)
    for m in w.A[:w.f + 1 - fewer]:
        m.disk()
        assert w.chain(w.A, w.A)
    return n.falls()


def returned(n, N, how, fewer=0):
    """A false log reshares to the past committee, whose members run. f + 1 late reads show their disks with no identity key, or their identity keys alone."""
    w = Log(n, N, revealed=True)
    assert w.chain(w.A, w.B)
    past = list(w.A)
    for j, m in enumerate(w.A[:w.f + 1 - fewer]):
        if how == "disks":
            m.disk()
        else:
            past[j] = g = Holder(n, "ghost", True)
            g.sk, g.vk, g.list = m.sk, m.vk, m.list
    return bool(w.session(w.B, past, final=False)) and n.falls()


def honest_launch(N, signed):
    def run(n):
        ms, K = start(n, N, {2} if N == 7 else (), signed)
        rec = next(r for num in range(CAP) if (r := record(lead(n, ms, K, num))))
        outs = opened(n, ms, rec, echoes(ms, K, rec))
        [m.fall() for m in bad(ms) + ms[:1]]
        n.watch(key(n, rec, faults(K))[0])
        return all(outs) and len(set(outs)) == 1 and not false(n, ms, K, rec) and not n.falls()
    return run


def honest_move(N):
    def run(n):
        w = moves.Scene(n, N)
        w.move(0), w.move(1)
        return w.voted and all(m.store.get("outputs") for m in good(w.K[2])) and not (w.false() or w.lost() or w.shows())
    return run


def honest_seeds(N, stay):
    def run(n):
        w = Log(n, N, "abcd", stay=stay)
        for a, b in ((w.A, w.A), (w.A, w.B), (w.B, w.C), (w.C, w.A)):
            x = w.session(a, b)
            [m.restart() for m in w.all]
            if not (x and w.move(x)):
                return False
        [(m.disk(), m.expose()) for m in bad(w.all)]
        return all(m.load(**w.outs[-1]) for m in good(w.A)) and not w.lost() and not n.falls()
    return run


def honest_epochs(N):
    def run(n):
        w = Epochs(n, N, range(1, faults(range(N)) + 1), faults(range(N)))
        return all([w.open() and not w.close() for _ in range(3)]) and not n.refused and not w.falls()
    return run


TABLE = [("new oracle pad", "D, the pad is an output of the oracle: a string binds its body", [binds]),
         ("new fresh coins", "D, coins of a channel read fresh bytes: the key, from f + 1 late disks", sizes(spread, "high", False, True)),
         ("new fresh key seed", "D, the seed of the KEM key of a channel reads fresh bytes: the key, from f + 1 late disks", sizes(spread, "low", False, True)),
         ("new digest first", "D, a digest goes ahead of the commitment: revealed parties are picked on the commitments", sizes(chosen))]
TABLE += [("new " + r, "D, erasure, %s: the mask comes back at a fall" % r, sizes(back))
          for r in ("source forgets", "fresh bytes go", "open seed goes", "closed seed goes", "pair seeds go", "kem coins go", "plaintexts go", "pads go", "mask goes", "dealing goes", "engine shares go", "openings go", "two openings stored", "later seed apart")]
TABLE += [("new openings apart", "D, erasure, stored openings give no other: an opening under Com comes back", sizes(reopened)),
          ("new kem keys go", "D, erasure, kem keys go: the mask comes back at a fall", sizes(back, True, True)),
          ("new zeros go, new engine points go", "D, erasure, zeros and points go: the mask comes back at a fall", sizes(back)),
          ("new erase with the signature", "D, erasure in the act that signs: the mask comes back", sizes(back, False))]
TABLE += [("new " + r, "D, signed round, %s: a survivor's mask shows beside its commitment" % r, sum((sizes(pinned, how) for how in hows.split()), []))
          for r, hows in (("round first", "junk"), ("view signed", "replay"), ("own view", "view"), ("all sign", "junk"), ("own place", "place"), ("listed key", "key"), ("no exit after the round", "late"),
                          ("silent at a failure", "entry sum"), ("exit ends the run", "both"))]
TABLE += [("new signer owes no exit", "D, signed round, a signer owes no exit: honest parties count as silent", sizes(found, "silent")),
          ("new lead tests", "D, signed round, the coordinator tests signatures: a false one names nobody", sizes(found, "false")),
          ("new later silence counts", "D, signed round, later silence counts: a signer that stops is not found", sizes(found, "quiet")),
          ("new other refusals close nothing", "D, signed round, other refusals close nothing: an outsider spends all numbers", sizes(junk))]
TABLE += [("new read " + x, "files, a read shows no %s: the key" % x, sizes(files)) for x in ("share", "opening", "pair key", "decryption key", "seed of a proof", "stored run", "identity key")]
TABLE += [("new " + r, "E, %s: the key, from one late read" % r, sizes(left, how))
          for r, how in (("fresh decryption key", "seed"), ("fresh opening", "seed"), ("fresh coins of a proof", "seed"), ("coins of a dealer go", "dealer"), ("secret of a newcomer goes", "newcomer"))]
TABLE += [("new " + r, "E, %s: the key is lost" % r, sizes(gone, how)) for r, how in (("seed of the new output", "true"), ("output signed", "false"), ("output final", "aside"), ("move on an output", "clock"))]
TABLE += [("new " + r, "E, %s: the key, from late reads" % r, sum((sizes(late_, how) if how != "links" else sizes(window, "late") for how in hows), []))
          for r, hows in (("number from the output", ("far",)), ("others move further", ("cut",)), ("old seed goes", ("disk",)), ("first seed apart", ("disk",)), ("loaded shares go", ("open",)), ("sessions end", ("open", "links")),
                          ("decoded shares go", ("new",)))]
TABLE += [("new " + r, "E, %s: the key, from reads in different epochs" % r, sizes(spread, *a))
          for r, a in (("source keeps nothing", ()), ("channel from fresh keys", ()), ("channels go", ()), ("decapsulation key goes", ()), ("coins go", ("high", False)), ("secret of a channel goes", ()), ("dealings go", ()),
                       ("parts of pad keys go", ()))]
TABLE += [("new file key goes", "E, file key goes: the key, from reads in different epochs beside copies of files", sizes(spread, "files"))]
TABLE += [("new session not ended", "E, a give only for a session that has not ended: the key, from f + 1 late reads or from one beside f cheaters", sizes(resent, "many") + sizes(resent, "one"))]
TABLE += [("new waiting keys go", "E, waiting keys go: the key, from reads in different epochs", sizes(pending) + sizes(pending, True))]
IDLE = [("new round context", "a context of its own for the signed round", sizes(passed_off)), ("new engine points go", "the erasure of the engine's points alone", sizes(back)), ("new zeros go", "the erasure of zeros alone", sizes(back)),
        ("new read seed", "the seed outside a read of files", sizes(files)), ("new rising", "a rising number, since a lower seed is refused", sizes(gone, "again"))]
HONEST = [honest_launch(N, x) for N in (4, 7) for x in (False, True)] + [honest_move(4), honest_move(7)] + [honest_seeds(N, x) for N in (4, 7) for x in (False, True)] + [honest_epochs(4), honest_epochs(7)]

if __name__ == "__main__":
    ok = []
    check = lambda text, x: (print(("ok   " if x else "FAIL ") + text, flush=True), ok.append(x))
    controls(check, TABLE, IDLE, HONEST, Chain)
    check("count: six starts of a dealer put %d ciphertexts under one signed key" % (c := ciphertexts(Chain(0))), c == 6)
    under, without = ([p(Chain(i, drop)) for i, p in enumerate(sizes(shifted, False) + sizes(shifted, True))] for drop in ((), ("weights from the coin",)))
    check("base, each value of a row has a weight from the coin: a false key is stored: %d of 4, and %d under the rule" % (sum(without), sum(under)), all(without) and not any(under))
    for text, play, a in (("price: a false padded value ends the run after the signed round, and no seed shows", unnamed, ()), ("limit: files and parts of 2f + 1 read or fallen parties give the key", files, (1,)),
                          ("limit: one disk an epoch of validators that stay gives the key", stayers, ()), ("limit: points of two linked pools give the key", linked, ()),
                          ("limit: one output over several epochs gives the key", spread, ("same",)), ("limit: decryption keys from the epoch before give the key", early, ()),
                          ("limit: link keys of sessions on one output give the key", window, ()), ("limit: f + 1 identity keys of a past committee frame a member on a true chain and give the key", framed, ()),
                          ("limit: a false log reshares to a past committee, and late disks give the key", returned, ("disks",)), ("limit: the same, with late identity keys", returned, ("keys",)),
                          ("limit: a false log pushes numbers ahead, and late disks give the key", late_, ("hops",)),
                          ("limit: an output that only a false log calls final loses the key", gone, ("called",))):
        check(text, all(p(Chain(i)) for i, p in enumerate(sizes(play, *a))))
    check("control: f reads of link keys, or f + 1 where nobody has dealt, do not give the key", not any(p(Chain(i)) for i, p in enumerate(sizes(window, "fewer") + sizes(window, "idle"))))
    fewer = [p for play, a in ((stayers, ()), (linked, ()), (early, ()), (framed, ()), (returned, ("disks",)), (returned, ("keys",))) for p in sizes(play, *a, fewer=1)]
    check("control: with one read fewer, %d plays on disks, pools, decryption keys and identity keys do not give the key" % len(fewer), not any(p(Chain(i)) for i, p in enumerate(fewer)))
    check("control: with no signed round, the false padded value shows honest seeds", not any(p(Chain(i)) for i, p in enumerate(sizes(unnamed, False))))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(ok) else 1)
