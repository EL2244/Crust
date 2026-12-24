"""Yedoma run by outside servers (proofs/exact-outside.md): plays on the sentences beside the tables, on the parties of exact_outside_toy.py.

Run: python3 exact_outside_limits.py        (about one minute)
Each play runs with the act, the read or the fault that its line names, and again in the form that the end of its line names. All rules of Tables A to C hold in both runs, but in three lines, whose first run drops the rules that the control names.
Channels, MACs and runs are real, and encapsulations on given coins are those of code/rime/reference/fips.py. Set-up, key generation, batches and the links for reports are ideal.
Unless said, one of four servers and two of five signers are corrupt, and the threshold of the group is 3. Plays read true nonces to pick attempts and messages that sign.
"""
import importlib
import sys
from pathlib import Path

from _exact_outside_plays import *

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
fips = importlib.import_module("fips")

done = []
def both(where, text, play, without, rule=None):
    act, none = bool(play(Net(0, rule.split(", ") if rule else ()), True)), bool(play(Net(0), bool(rule)))
    done.append(act and not none); print("ok  " if done[-1] else "FAIL", f"{where}: {text}: {'yes' if act else 'no'}; {without}: {'yes' if none else 'no'}", flush=True)
def good(k, sig, M): return bool(sig) and verify(k.pk, sig, M)
def none(w, k, ak, a, M): return Lead(w, k, ak, a, mu_of(k.pk, M)).start().go().end().signature(honest=True) is None


# Section 1
@step("peer", "ch", "k")
def given(s, peer, ch, k):
    s.need(no_channel_is_dealt=False)
    s.chans[s.slot(peer)] = Box(ch=ch, k=k)
Node.given = given
def dealt_channels(n, act):      # a dealer hands a key to both ends of each channel of h0, h1 and h2, and keeps it
    w = four(n, bad=()); k = w.key(); twins = [twin(n, i, Signer) for i in w.h]
    for i, t in zip(w.h, twins):
        for v in w.v.values():
            c = dict(ch=n.rng.bytes(64), k=n.rng.bytes(32)); t.given(peer=v.ek, **c); i.given(peer=v.ek, **c); v.given(peer=i.ek, **c)
    return alone(w, k, twins, (2, 3, 4))
both("Channels", "with dealt channels and no corrupt server, the dealer signs a message that nobody approved", dealt_channels, "if no channel is dealt", "no channel is dealt")

def two_attempts(n, **o):
    w = four(n, **o); k = w.key(); b = w.batch(k); M = w.find(k, *b.atts); ak = w.ask(k, M, (b.last,) * 2)[0]
    return w, k, b, M, ak, lambda a: Lead(w, k, ak, a, mu_of(k.pk, M)).start()
def used(how):
    def play(n, act):      # the first run gives no signature, and the second attempt finds the ask used. The control makes the same move at check 1.
        w, k, b, M, ak, lead = two_attempts(n); r = lead(b.atts[0]).go(7 if act else 5)      # the messages of Verdict are out
        if how == "server": r.out[1]["out"] = {v: {W: RING[W].add(x, RING[W].up(RING[W].at(1))) for W, x in m.items()} for v, m in r.out[1]["out"].items()}
        if how == "lie": r.out[1]["out"] = r.out[1]["out"] | {2: {W: 0 * x for W, x in r.out[1]["out"][2].items()}}      # the sums toward server 2 lack a term
        if how != "stop": r.go()
        return r.end().signature(honest=True) is None and none(w, k, ak, b.atts[1], M)
    return play
for how, act in (("lie", "a false sum toward one server"), ("stop", "a stop"), ("server", "a lie of the corrupt server beside an honest coordinator")):
    both("Coordinator", f"at the last check {act} uses up the ask with no signature", used(how), "at check 1")
def crossed(n, act):      # two runs stand before the reply to Low. Server 2 gets that of the first run first, and servers 3 and 4 that of the second.
    w, k, b, M, ak, lead = two_attempts(n); runs = [lead(a).go(6) for a in b.atts]; told = []
    for r in runs:
        for x in r.out[1]["out"]: r.log[x["name"]] = add_up(Box(join=None, n=x["n"], ring=RING[x["ring"]], mod=None), [m["msg"] for t in r.out.values() for m in t["out"] if m["name"] == x["name"] and m["msg"] is not None])
        told.append({x["name"]: r.log[x["name"]] for x in r.out[1]["out"]})
    for i, who in ((0, (1, 2)), (1, (1, 3, 4)), (0, (3, 4)), (1, (2,))) if act else ((0, (1, 2, 3, 4)), (1, (1, 2, 3, 4))):
        for j in who: runs[i].out[j] = w.v[j].reply(run=runs[i].out[j]["run"], reply=told[i])
    return all(r.go().end().signature(honest=True) is None for r in runs) and all(w.v[j].books[b.last].asks[ak].state == "used" for j in (2, 3, 4))
both("Coordinator", "two runs side by side, with replies in crossed order, use up the ask with no signature", crossed, "with replies in one order")
def closed(n, act):      # the coordinator closes the ready attempts of a batch before any ask
    w = four(n); k = w.key(); s = scene(w, k)
    for v in w.v.values() if act else (): v.close_batch(last=s.b.last)
    ak = w.ask(k, s.M, s.G)[0]
    return bool(ak) and none(w, k, ak, s.a, s.M)
both("Coordinator", "ready attempts are closed with no ask, and a true ask on their batch then gives no signature", closed, "with no close")
def some(n, act):      # server 4 is not given the ask
    w = four(n); k = w.key(); s = scene(w, k); ak = w.ask(k, s.M, s.G, who=(1, 2, 3) if act else None)[0]
    return bool(ak) and none(w, k, ak, s.a, s.M)
both("Coordinator", "an ask is given to three servers of four, and a run on it gives no signature", some, "if all four have it")
def spent(n, act):      # each run on a first ask is stopped after Top
    w, k, b, M, ak, lead = two_attempts(n)
    for a in b.atts[:2 if act else 1]: lead(a).go(1).end()
    new = w.ask(k, M, (b.last,) * 2)[0]
    return bool(new) and all(none(w, k, new, a, M) for a in b.atts) and all(w.v[j].books[b.last].asks[ak].state == "open" for j in (2, 3, 4))
both("Coordinator", "one ask spends both attempts of its batch and stays open, and a second ask finds none", spent, "if it spends one")
def bound(how):
    def play(n, act):      # h0 approves once. Its MACs serve no take, it refuses a second ask on the kept approval, and a new approval signs.
        V1 = how == "silent" and act; w = four(n, **dict(variants=("V1",)) if V1 else {}); k = w.key(); s = scene(w, k); h, x = w.h, w.x; named = lambda I: I if V1 else None
        take = lambda I, replies, G=s.G: w.take(k, G, s.tk, s.mu, s.md, I, replies)
        if how == "G":
            G = (n.rng.bytes(64),) * 2 if act else s.G; I = (0, 1, 2)
            first = take(I, [w.yes(i, k, s.M, G, s.tk) for i in x[:2] + h[:1]], G); others = [w.yes(i, k, s.M, s.G, s.tk) for i in x[:2]]
        else:      # x1 is silent in the set (0, 1, 2), and h1 takes its place
            old = w.yes(h[0], k, s.M, s.G, s.tk, named((0, 1, 2))); I = (0, 3, 2); others = [w.yes(i, k, s.M, s.G, s.tk, named(I)) for i in (x[0], h[1])]
            first = take((0, 1, 2), [w.yes(x[0], k, s.M, s.G, s.tk, named((0, 1, 2))), ZERO, old]) or take(I, others + [old])
        if first or take(I, others + [w.yes(h[0], k, s.M, s.G, s.tk, named(I), word=False)]): return False
        return good(k, w.sign(k, take(I, others + [w.yes(h[0], k, s.M, s.G, s.tk, named(I))]), s.a, s.M), s.M)
    return play
both("Coordinator", "a false G binds a kept approval to an ask that no server takes, and only a new approval signs", bound("G"), "on the true G")
both("Coordinator", "under (V1) a silent cheater in I does the same", bound("silent"), "without (V1)")
def broken(n, act):      # h0 stores a new channel with server 2, and the MAC toward the server is held back
    w = four(n); k = w.key(); s = scene(w, k); w.channel(w.h[0], w.v[2], last=not act)
    if w.ask(k, s.M, s.G)[0]: return False
    w.channel(w.h[0], w.v[2])
    return good(k, w.sign(k, w.ask(k, s.M, s.G)[0], s.a, s.M), s.M)
both("Coordinator", "a run for a channel is broken off after one end has stored it, and asks fail until the ends make a new one", broken, "if the run ends")


# Section 4
def reused(n, act):      # all servers restart after a signature, and the same attempt then serves a true ask on another message
    w = four(n); k = w.key(); s = scene(w, k); runs = []
    for M in (s.M, w.find(k, s.a, word=b"next")):
        if not (ak := w.ask(k, M, s.G)[0]): return False
        r = Lead(w, k, ak, s.a, mu_of(k.pk, M)).start().go().end(); runs.append((np.concatenate([r.log["z", i] for i in range(4)]).reshape(5, 256), sample_in_ball(r.signature()[:48])))
        for v in w.v.values(): v.restart()
    (z, c), (z2, c2) = runs; s1 = intt(ntt(z - z2) * np.array([pow(int(t), -1, Q) for t in ntt(c - c2)]) % Q)
    return forge(w, k, centre(k.g.t1 * 2**13 + k.g.pub.t0 - k.g.mv(s1)))
both("Table 2", "batches and their ledgers come back after a restart, one attempt signs two approved messages, and these give the key and a forgery", reused, "if a restart drops batches and ledgers open at a pass only", "a restart drops batches, a ledger opens at a pass only")

def dropped(n, act):      # key generation passes at servers 1 and 2, and servers 3 and 4 restart before their pass. With the rule dropped one vouch serves, and the judge asks that f + 1 hold.
    w = four(n); p = w.profile(); w.give(p, w.x[:2] + w.h); g, salts = group(4, 1, 11), n.rng.bytes(64)
    name = {v.keygen(profile=tag(p), setup="own", salts=salts) for v in w.v.values()}.pop()
    kid = {w.v[j].made(name=name, points=flat(g.keys.mem[j]["key"]), pub=flat(g.pub)) for j in (1, 2)}.pop()
    for j in (3, 4): w.v[j].restart()
    k, i = Box(p=p, kid=kid, pk=g.pub.pk, g=g, v=w.v, seed=11, setup="own"), w.h[0]; proofs = [v.vouch(kid=kid, signer=i.ek) for v in w.v.values()]
    true = [x == i.mac(i.chans[c], "vouch", pf_of(n, p), kid, k.pk, c, i.ek) for c, x in zip(chans_of(p), proofs)]
    return true == [True, True, False, False] and holds(i, i.enrol(profile=tag(p), kid=kid, pk=k.pk, proofs=proofs), k.pk) and w.batch(k) is None
both("Further rules", "on f + 1 true vouches a signer stores a key that two honest servers have dropped, and no batch runs on it", dropped, "if all servers must vouch", "all servers vouch")

def servers(n, act):
    at = (1, 2) if act else (1,); w = four(n, bad=at); k = w.key()
    return forge(w, k, joined(k, at))
both("Limit 1", "two servers join their shares and sign with no approval", servers, "one server")

def read(what):
    def play(n, act):      # t names the key of h0
        w = four(n); k = w.key(); t = twin(n, w.h[0], Signer)
        if what == "key" and act: t.dk = w.h[0].dk
        for v in w.v.values(): w.channel(t, v)
        if what == "channels" and act: t.chans = copy.deepcopy(w.h[0].chans)
        return alone(w, k, w.x[:2] + [t], (0, 1, 2))
    return play
both("Limit 2", "a read of the channels of one honest signer gives a forgery", read("channels"), "with no read")
both("Limit 2", "a read of its ML-KEM key gives a forgery", read("key"), "with no read")
def read_server(n, act):      # twins of h0, h1 and h2 hold what server 2 stores for them
    w = four(n); k = w.key(); s = scene(w, k); twins = [twin(n, i, Signer) for i in w.h]
    for t in twins:
        for v in w.v.values(): w.channel(t, v)
        if act: t.chans[w.v[2].ek] = copy.deepcopy(w.v[2].chans[t.ek])
    return w.take(k, s.G, s.tk, s.mu, s.md, (2, 3, 4), [w.yes(t, k, s.M, s.G, s.tk) for t in twins], who=(2,)) is not None and not w.count(k, s.M)
both("Limit 2", "after a read of its channels an honest server takes an ask that nobody approved", read_server, "with no read")
def restored(what):
    def play(n, act):      # the store of h0 and of its application comes back as it stood after the word and before the first ask
        w = four(n); k = w.key(); b = w.batch(k); M = w.find(k, *b.atts); G, i = (b.last,) * 2, w.h[0]; w.word(i, k.entry, M); old = copy.deepcopy((i.chans, i.entries, i.words, i.bound))
        ask = lambda tk: w.take(k, G, tk, mu_of(k.pk, M), J("message", M), (0, 1, 2), [w.yes(x, k, M, G, tk, word=False) for x in w.x[:2] + [i]])
        if what == "channels":
            for v in w.v.values(): w.channel(i, v)
        else: one = w.sign(k, ask(n.rng.bytes(32)), b.atts[0], M)
        if act: i.chans, i.entries, i.words, i.bound = old; i.restart()
        if what == "twice": return w.twice(k, M, one, w.sign(k, ask(n.rng.bytes(32)), b.atts[1], M))
        if ask(tk := n.rng.bytes(32)): return False
        for v in w.v.values(): w.channel(i, v)
        return good(k, w.sign(k, ask(tk), b.atts[0], M), M)
    return play
both("Limit 2", "a restored signer holds older channels, and its ask is taken only after new ones are made", restored("channels"), "with no restore")
both("Limit 2", "an approval that comes back unbound gives a second signature", restored("twice"), "with no restore")

weak = lambda count: shake(b"%d" % count, 32)      # a source that anyone can run ahead
def coins(node, source, mix=None):
    """The node draws its coins from this source, and may hash them with a lasting secret, alone or with the name of the channel and both ends."""
    secret, at = node.net.rng.bytes(32), iter(range(10**6))
    def encaps(peer, ch):
        m = source(next(at))
        return fips.kem_encaps(peer, m if not mix else shake(secret + m + (ch + node.ek + peer if mix == "whole" else b""), 32))
    node.encaps = encaps
class Guess:
    """Stands for the secret key that a twin lacks. It tries a list of coins on the ciphertext."""
    def __init__(s, ek, tries): s.ek, s.tries = ek, tries
    def decapsulate(s, ct): return next((key for m in s.tries for key, c in [fips.kem_encaps(s.ek, m)] if c == ct), bytes(32))
def plays_servers(w, n, A, who, tries):      # twins of these servers make channels with h0, and vouch for a key of the adversary
    fake = {j: twin(n, w.v[j], Server) for j in who}
    for v in fake.values(): v.dk = Guess(v.ek, tries); w.channel(w.h[0], v)
    k = own_key(w, n, A, fake)
    return holds(w.h[0], w.enrol(w.h[0], A, k), k.pk)
def signer_coins(mix):
    def play(n, act):
        w = four(n, bad=()); A = w.profile(); coins(w.h[0], weak if act or mix else lambda _: n.rng.bytes(32), None if act else mix); w.give(A, w.x[:2] + w.h)
        return plays_servers(w, n, A, w.v, [weak(i) for i in range(8)])
    return play
both("Limit 2", "on predicted coins of a signer the adversary plays all four servers, none corrupt, and enrols its own key", signer_coins(None), "on fresh coins")
both("Limit 2", "the same move", signer_coins("whole"), "on predicted coins that are hashed with a lasting secret, the name and both ends")
def server_coins(who):
    def play(n, act):      # twins of h0, h1 and h2 make channels with the servers
        w = four(n, bad=tuple(j for j in (1,) if j not in who))
        for j in who: coins(w.v[j], weak if act else lambda _: n.rng.bytes(32))
        k = w.key(); twins = [twin(n, i, Signer) for i in w.h]
        for t in twins:
            t.dk = Guess(t.ek, [weak(i) for i in range(8)])
            for v in w.v.values(): w.channel(t, v)
        if len(who) > 1: return alone(w, k, twins, (2, 3, 4))
        s = scene(w, k)
        return w.take(k, s.G, s.tk, s.mu, s.md, (2, 3, 4), [w.yes(t, k, s.M, s.G, s.tk) for t in twins], who=who) is not None and not w.count(k, s.M)
    return play
both("Limit 2", "on predicted coins of one server the adversary forms its channels as all three honest signers, and the server takes an ask that nobody approved", server_coins((2,)), "on fresh coins")
both("Limit 2", "on predicted coins of the three honest servers this is a forgery", server_coins((2, 3, 4)), "on fresh coins")
def repeated_coins(n, act):      # the fresh bytes of h0 repeat. Server 1 decrypts the coins of its own ciphertext, and tries them as the other servers.
    w = four(n); A = w.profile(); i, v = w.h[0], w.v[1]; coins(i, lambda _: bytes(32), "alone" if act else "whole"); w.give(A, w.x[:2] + w.h)
    a, b = i.salt(peer=v.ek), v.salt(peer=i.ek); ct = i.named(peer=v.ek, salts=(a, b)); seed = v.dk.private_bytes_raw()
    s, u = fips.unpack(fips.kem_keygen(seed[:32], seed[32:])[1][:1536], 12).reshape(4, 256), fips._decompress(ct[:1408], 11).reshape(4, 256)
    m = fips._compress((fips._decompress(ct[1408:], 5) - fips._kem_ntt(sum(fips._kem_multiply(s[t], fips._kem_ntt(u[t])) for t in range(4)), fips._KNTT_INVERSE)) % 3329, 1)
    assert fips.kem_encaps(v.ek, m)[1] == ct
    return plays_servers(w, n, A, (2, 3, 4), [m])
both("Limit 2", "with a lasting secret alone and fresh bytes that repeat, one corrupt server reads the coins, plays the other three and enrols its own key", repeated_coins, "if the coins also hash the name and both ends")

def late(n, act):      # the MACs wait while three signatures are made on other batches, and the first batch of the ask is closed. The control also drops its ledger.
    w = four(n); k = w.key(); first, s = w.batch(k), scene(w, k); G = (first.last, s.b.last); replies = [w.yes(i, k, s.M, G, s.tk) for i in w.x[:2] + w.h[:1]]
    for _ in range(3):
        b = w.batch(k); M = w.find(k, b.atts[0], word=b"other")
        if not good(k, w.sign(k, w.ask(k, M, (b.last,) * 2)[0], b.atts[0], M), M): return False
    for v in w.v.values(): v.close_batch(last=first.last); act or v.forget(last=first.last)
    return good(k, w.sign(k, w.take(k, G, s.tk, s.mu, s.md, (0, 1, 2), replies), s.a, s.M), s.M)
both("Limits 3 and 4", "an ask on two batches that is held back over three other signatures still signs on its second batch", late, "once the ledger of its first batch is dropped")
def voided(n, act):      # one server of a fixed O restarts after the take
    w = four(n); k = w.key(); s = scene(w, k); ak, again = w.ask(k, s.M, s.G)
    if act: w.v[2].restart()
    return none(w, k, ak, s.a, s.M) and again(who=(2,)) is None
both("Limit 4", "a restart of one server voids the ask", voided, "with no restart")
def blamed(n, act):      # under (V2) the coordinator changes one bit in each MAC of h0
    w = four(n, variants=("V2",)); k = w.key(); s = scene(w, k); replies = [w.yes(i, k, s.M, s.G, s.tk) for i in w.x[:2] + w.h[:1]]
    if act: replies[2] = [bytes([x[0] ^ 1]) + x[1:] for x in replies[2]]
    return all(w.take(k, s.G, s.tk, s.mu, s.md, (0, 1, 2), replies, who=(j,)) is None for j in (2, 3, 4))
both("Limit 3", "under (V2) the coordinator makes the MAC of an honest signer fail at each honest server", blamed, "on the MACs as sent")
def guessed(n, act):      # server 1 tries a thousand messages against the mu in its ledger
    w = four(n); k = w.key(); b = w.batch(k); M = form(b"pay %d" % (777 if act else 7777)); ak = w.ask(k, M, (b.last,) * 2)[0]
    return [x for i in range(1000) for x in [form(b"pay %d" % i)] if mu_of(k.pk, x) == w.v[1].books[b.last].asks[ak].mu] == [M]
both("Limit 5", "a server finds the message among its guesses", guessed, "if the message is not among them")
def one_entry(n, act):      # x0, x1 and h0 report. Only h0 is enrolled, so the three honest signers cannot sign alone.
    w = four(n); k = w.key(enrol=not act); w.enrol(w.h[0], k.p, k) if act else None; out = Publisher(n, "publisher"); out.set(profile=k.p, links=[i.link[1] for i in k.members])
    reports = [(j, report(n, i.link[0], k.pf, k.kid, k.pk)) for j, i in enumerate(w.x[:2])] + [(2, w.h[0].report(entry=k.entry))]; s = scene(w, k)
    return out.publish(kid=k.kid, pk=k.pk, reports=reports) == k.pk and w.ask(k, s.M, s.G, w.h)[0] is None
both("Limit 6", "a key is published on two reports of cheaters and one honest one, and the honest signers cannot sign alone", one_entry, "if all three are enrolled")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
