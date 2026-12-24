"""Nunatak on cores under falls (proofs/cores-adaptive.md): parties that take messages and make tests of Tables E and F, and the moves of Table 3.

Run:  python3 cores_adaptive_inputs.py   (about a minute)

The parties are in _cores_adaptive_parties.py. The engine, Check, runs for pair keys and set-ups are ideal, and a generated key comes from the seeds as specified. The MACs of approvals and the steps after the message are real, and OpenSSL verifies each signature.
In a play the coordinator lies, or a caller picks badly, beside f corrupt parties at most. Each play runs under all rules and with one rule dropped at all honest parties.
Plays on approvals run twice: with parties that are corrupt from the start, and with parties that fall after the first batch. A play reads messages and what falls show.
The judges read the log of acts. A message is signed under a key once each member of the S of a batch, and each approver of this batch, has fallen or has sent the MAC
of its role on this message and batch while honest, under a layer key of this key. The judges also ask that its caller approved the message for this key.
"""
import sys
from collections import Counter
from fractions import Fraction

from _cores_adaptive_parties import *

CYCLE = ("cycle", (0, 1, 2, 3, 4))


class World:
    """Holders with their callers, the coordinator and the judges."""
    def __init__(w, net, p, corrupt=(), deal=None, plant=None):
        w.net, w.p, w.x, w.info, net.truth = net, p, [Holder(net, j, p, j in corrupt and not net.late) for j in range(p["N"])], {}, {}
        w.pending, w.tries, w.released = corrupt, 0, 0
        w.up = all(x.take_profile() for x in w.x)
        if plant is not None: w.x[plant].plants = True
        w.su = w.up and (w.dealt(*deal) if deal else w.setup(w.run(range(p["N"])), range(p["N"])))
    def run(w, holders):
        """An own run for pair keys, over an ideal KEM."""
        k = {pr: w.net.rng.bytes(32) for pr in combinations(holders, 2)}
        return {j: {l: k[min(j, l), max(j, l)] for l in holders if l != j} for j in holders}
    def setup(w, pairs, holders):
        """An own set-up: two holders of a seed derive it from their pair key, and the others get it under pads."""
        su, seeds = H("setup", list(holders), w.net.rng.bytes(64)), {}
        for U in combinations(holders, w.p["f"]):
            a, b, *rest = [j for j in holders if j not in U]; seeds[U] = w.net.F(pairs[a][b], "key", su, U)
            for j in rest: w.net.rule((pairs[a][j],), seeds[U])
        w.net.seeds[su] = seeds
        for j in holders: w.x[j].keep(su, list(holders), pairs[j], {U: k for U, k in seeds.items() if j not in U})
        return su
    def dealt(w, link, seeds, by=None):
        """A deal of pair keys, with or without seeds, or of seeds only, beside an own run. A dealer with the number of a holder is this holder, and by is a holder that deals under another name. Its history holds the bytes of the deal."""
        all_ = list(range(w.p["N"])); by = link if link in all_ else by; root = w.net.rng.bytes(64) if by is None else w.x[by].fresh(64)
        salt, pair = w.net.F(root, "salt"), lambda j, l: w.net.F(root, "pair", min(j, l), max(j, l))
        ks = {U: w.net.F(root, "seed", U) for U in combinations(all_, w.p["f"])} if seeds else {}
        pairs = w.run(all_) if seeds == "only" else {j: {l: pair(j, l) for l in all_ if l != j} for j in all_}
        for x in w.x: x.dealer = link
        if not all([x.take_deal(link=link, salt=salt, holders=all_, pairs=pairs[x.name], seeds={U: k for U, k in ks.items() if x.name not in U}) for x in w.x]): return None
        su = H("dealt", link, salt, all_); w.net.seeds[su] = ks
        return su if seeds else w.setup({x.name: x.setups[su]["pairs"] for x in w.x}, all_)
    def keygen(w, panel=None, only=None, lie=None):
        """lie(round, j, reply) gives the reply that holder j is told."""
        if not w.su: return None
        salts = [x.draw(kid=H("profile", w.p), su=w.su) for x in w.x]; more = {} if panel is None else dict(panel=panel)
        w.rid, reply, w.sums = [x.join_key(salts=salts, **more) for x in w.x][0], Lin(0), []
        for r in range(3):
            out = [w.net.show(x.open_key(reply=lie(r, x.name, reply) if lie else reply)) for x in w.x]; reply = sum((m for m in out if isinstance(m, Lin)), Lin(0)); w.sums.append(reply)
        kids = [x.pass_key() for x in w.x if only is None or x.name in only]; kid = next((k for k, x in zip(kids, w.x) if not x.corrupt), None)
        if kid: w.net.truth[kid] = w.net.made[w.rid]
        return kid
    def batch(w, kid, S, others=(), count=6, su=None, preparers=None, skip=(), **more):
        su, S = su or w.su, list(S); prep = preparers or sorted(S + [j for j in w.x[S[0]].setups[su]["holders"] if j not in S][:w.p["M"] - len(S)])
        salts = [w.x[j].draw(kid=kid, su=su) for j in prep]
        rids = [w.x[j].join(preparers=prep, S=S, others=list(others), count=count, salts=salts, **more) for j in prep]
        if None in rids or len(set(rids)) > 1:
            for j in prep: w.x[j].work = None
            return None
        g = [w.x[j].pass_batch() for j in prep if j not in skip][0]
        w.info[g] = dict(kid=kid, su=su, S=S, others=list(others), rid=rids[0], left=list(range(count))); w.fall(*w.pending); return g
    def approve(w, kid, msg, who):
        for j in who: w.x[j].approve_msg(kid, msg)
    def macs(w, g, who, **more): return {j: w.x[j].assent(g=g, **more) for j in who}
    def total(w, macs, to): return xors(m[to] for j, m in macs.items() if j != to and m)
    def round(w, g, msg, ask=None, test=None):
        """The round of approval as an honest coordinator runs it, among the parties that it asks."""
        b = w.info[g]; m = w.macs(g, b["S"] if ask is None else ask)
        return [w.x[j].assented(g=g, h=hashed(msg), total=w.total(m, j)) for j in (b["S"] if test is None else test)]
    def turns(w, g, to=None):
        b = w.info[g]; m = [w.x[a].approve(su=b["su"], S=b["S"], g=g) for a in b["others"]]
        return None not in m and [w.x[j].approved(g=g, macs=[x[j] for x in m]) for j in to or b["S"]]
    def attempt(w, g, msg):
        b = w.info[g]; k, key, T = b["left"].pop(0), w.net.truth[b["kid"]], len(b["S"]); pub = w.net.made[b["rid"]][k]
        replies, reply = [], None
        for name, m in (("start", 16), ("block", Q), ("nonce", Q), ("release", 1 << (72 * T - 1).bit_length())):
            out = [getattr(w.x[j], name)(g=g, k=k, **({} if reply is None else dict(reply=reply))) for j in b["S"]]
            if not all(isinstance(o, np.ndarray) for o in out): return "refused" if any(o is None for o in out) else None
            reply = sum(out) % m; replies.append(reply)
        w1 = (replies[0] + (pub["J"] >> (R - 4))) % 16; ct = challenge(message_rep(key.pk, msg), w1)
        z = (replies[2] + pub["arc"] - ((reply + 32 * T) % m - 32 * T)) // 8 - G
        h = (high_bits((intt(mat(key.A, ntt(z % Q))) - mul(sample_in_ball(ct), key.t1 << D)) % Q) != w1).astype(int)
        if np.abs(z).max() < G1 - BETA and h.sum() <= OMEGA: w.released += 1; return verifies(key.pk, sig_encode(ct, z, h), msg) or "refused"
    def sign(w, kid, msg, new, before):
        """Batches from new(), each after before(g), until a signature verifies or a signer refuses."""
        for _ in range(20):
            g = new()
            if g is None: return False
            before(g)
            while w.info[g]["left"]:
                out = w.attempt(g, msg); w.tries += 1
                if out: return out != "refused"
    def fall(w, *who):
        for j in who: w.x[j].corrupt or w.x[j].fall()
        assert sum(x.corrupt for x in w.x) <= w.p["f"]
    def leaked(w):
        """The seeds in the stores of fallen holders. If 64 bytes of a history give the seeds of this holder, at once or through pair keys, they are those of a deal, and all other seeds follow."""
        F, out, all_ = w.net.F, {}, range(w.p["N"])
        for x in (x for x in w.x if x.corrupt):
            mine = x.setups[w.su]; out.update(mine["seeds"])
            for root in (h for h in x.history if len(h) == 64):
                pair = lambda j, l: F(root, "pair", min(j, l), max(j, l))
                for seed in (lambda U: F(root, "seed", U), lambda U: F(pair(*[j for j in all_ if j not in U][:2]), "key", w.su, U)):
                    if all(seed(U) == k for U, k in mine["seeds"].items()): out.update({U: seed(U) for U in combinations(all_, w.p["f"])})
        return out

    # Judges.
    def signed(w, kid, msg):
        did = lambda role, j, g: w.x[j].corrupt or (role, j, kid, g, hashed(msg), False) in w.net.log and (j, kid, msg) in w.net.given
        return any(b["kid"] == kid and all(did("assent", j, g) for j in b["S"]) and all(did("approve", a, g) for a in b["others"]) for g, b in w.info.items())
    def early(w, kid, msg):
        """A signer that never falls has sent Top on a message that is not signed."""
        return any(e[0] == "top" and e[3:5] == (kid, msg) and not w.x[e[1]].corrupt for e in w.net.log) and not w.signed(kid, msg)
    def forge(w, kid):
        """The adversary forms the trits from the seeds that it has and the opened cubes, guesses what is left, and signs a message that nobody approved. right counts its true coefficients."""
        if not kid: return False
        o, true = w.net.opened[w.rid], w.net.truth[kid]; w.seeds = w.leaked(); a = sum(residues(k, "source", w.rid) for k in w.seeds.values()) % Q
        s = centre(trits(a + 0 * o["cube"], a * a % Q + 0 * o["cube"], o["cube"])); s = np.where(np.abs(s) <= 4, s, w.net.rng.integers(-4, 5, s.shape))
        w.right = int((s == np.concatenate([true.s1, true.s2])).sum()); return verifies(true.pk, Key(o["rho"], s, o["t"]).sign(b"forged", w.net.rng), b"forged")


def five(net, corrupt=(), keys=1, **par):
    w = World(net, profile(5, 2, 3, 5, **{"sets": CYCLE, **par}), corrupt); return (w, *[w.keygen() for _ in range(keys)])
M1, M2 = b"one", b"two"
def top(w, g, j, kid, msg):
    """Party j is asked for Top. If this Top is early, each other honest signer gets the MACs of j and of the corrupt signers and is asked too, and the log keeps the row that stops it."""
    w.x[j].named = (kid, msg); w.x[j].start(g=g, k=0)
    if not w.early(kid, msg): return False
    S = w.info[g]["S"]; bad = [l for l in S if w.x[l].corrupt]; w.approve(kid, msg, bad); m = w.macs(g, [j] + bad)
    for l in set(S) - {j, *bad}:
        at = len(w.net.refused); w.x[l].named = (kid, msg); w.x[l].assented(g=g, h=hashed(msg), total=w.total(m, l)); sent = w.x[l].start(g=g, k=0) is not None; why = w.net.refused[at:]
        w.net.log.append(("after", "Top" if sent else "B2" if (l, "start", "base") in why else "F9" if (l, "assented", "own first") in why else "another test"))
    return True


def dealer_falls(net, seeds, form):
    w = World(net, profile(5, 2, 3, 5, form=form), deal=(0, seeds)); kid = w.keygen(); w.fall(0); return w.forge(kid)
def split(net, owner):
    """An owner splits a stock key among three holders, and holder 0 falls. An owner with the number of a holder is this holder, and its history holds the bytes behind the key. The adversary tries each string of this history."""
    w = World(net, profile(3, 1, 2, 3, form="base")); src = w.x[owner].fresh(64) if owner in range(3) else net.rng.bytes(64); key = stock(w.p, src)
    for x in w.x: x.owner = owner
    kids = [x.take_split(link=owner, name=H("name", src), su=w.su, rho=key.rho, t=key.t, point=key.points[x.name]) for x in w.x]
    w.fall(0); net.truth[kids[1]] = key
    return w, kids[1], None not in kids and any(verifies(key.pk, stock(w.p, h).sign(b"forged", net.rng), b"forged") for h in w.x[0].history)
def met(order, U): return all(order[i] in U or order[(i + 2) % 5] in U for i in range(5))
def twice(net, order, U, S):
    """The cycle names a holder twice. A run of T holders signs, and f falls meet each pair at distance f."""
    w = World(net, profile(5, 2, 3, 5, sets=("cycle", order))); kid = w.keygen(); w.fall(*U)
    if not kid: return False
    w.approve(kid, M1, S); return w.sign(kid, M1, lambda: w.batch(kid, S), lambda g: w.round(g, M1)) and w.signed(kid, M1) and met(order, [x.name for x in w.x if x.corrupt])
def misses(net, p, B, S):
    """All members of S approve, and S misses B. The message is signed, with no member of B."""
    w = World(net, p); kid = w.keygen()
    if not kid: return False
    w.approve(kid, M1, S); return not set(S) & set(B) and w.sign(kid, M1, lambda: w.batch(kid, S), lambda g: w.round(g, M1)) and w.signed(kid, M1)
def base_form(net):
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2), form="base"); w.approve(kid, M1, (0,)); return bool(g) and top(w, g, 0, kid, M1)
def panel(net, sets, B, names):
    w = World(net, profile(5, 2, 3, 5, sets=sets), plant=B[0]); kid = w.keygen(names)
    return bool(kid) and not any(e[0] == "open" and e[1] in B for e in net.log)
def shift_shows(net, b, U, when):
    w = World(net, profile(5, 2, 3, 5, sets=CYCLE), U if when == "before" else (), plant=b); kid = w.keygen(); w.fall(*U); return bool(kid) and net.fixes() > 0
def lone(net, who):
    """One holder, or f of them, pass, report and fall. Their reports fill all places."""
    w = World(net, profile(5, 2, 3, 5, sets=CYCLE)); kid = w.keygen(only=who); reports = [w.x[j].report(kid=kid) for j in who]; w.fall(*who)
    return Outsider(net, w.p, [x.vk for x in w.x]).publish(kid=kid, pk=net.truth[kid].pk, reports=(reports * 5)[:5]) and not any(x.keys for x in w.x if not x.corrupt)
def fewer(net):
    """A second set-up among three of four holders. One fall follows a signature on it."""
    w = World(net, profile(4, 1, 2, 3)); kid = w.keygen(); su = w.setup(w.run((1, 2, 3)), (1, 2, 3))
    for j in (1, 2, 3): w.x[j].admit(kid=kid, su=su)
    w.approve(kid, M1, (1, 2)); w.sign(kid, M1, lambda: w.batch(kid, (1, 2), su=su), lambda g: w.round(g, M1)); w.fall(3)
    return w.early(kid, M1) or w.forge(kid)
def told(net, how):
    """Party 1 has not approved M2 under this key. The coordinator draws a MAC from it that party 0 takes."""
    w, kid, other = five(net, (2,), 2); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M2, (0, 2))
    if how == "key": w.approve(other, M2, (1,))
    if how in ("hash", "label"): w.approve(kid, M1, (1,))
    m = {**w.macs(g, (0, 2)), **w.macs(g, (1,), **{"none": dict(msg=M2), "hash": dict(h=hashed(M2))}.get(how, {}))}
    w.x[0].assented(g=g, h=hashed(M2), total=w.total(m, 0)); return top(w, g, 0, kid, M2)
def as_approver(net):
    """Party 1 lies in S and is asked as an approver, with a false set."""
    w, kid = five(net, (2,), na=1); g = w.batch(kid, (0, 1, 2), (3,)); w.approve(kid, M1, (0, 1, 2, 3)); w.turns(g)
    m = {**w.macs(g, (0, 2)), 1: w.x[1].approve(su=w.su, S=[0, 3, 4], g=g)}
    w.x[0].assented(g=g, h=hashed(M1), total=w.total(m, 0)); return top(w, g, 0, kid, M1)
def reflected(net):
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 2)); m = w.macs(g, (0, 2))
    w.x[0].assented(g=g, h=hashed(M1), total=xor(m[0][1], m[2][0])); return top(w, g, 0, kid, M1)
def other_batch(net):
    """Party 1 has sent its MACs in a batch whose third signer never approves."""
    w, kid = five(net, (2,)); g1, g2 = w.batch(kid, (0, 1, 4)), w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 1, 2))
    m = {**w.macs(g2, (0, 2)), **w.macs(g1, (1,))}
    w.x[0].assented(g=g2, h=hashed(M1), total=w.total(m, 0)); return top(w, g2, 0, kid, M1)
def not_asked(net):
    """The one honest signer is never asked for its MACs, and a signature follows."""
    w, kid = five(net, (1, 2)); w.approve(kid, M1, (0, 1, 2))
    return w.sign(kid, M1, lambda: w.batch(kid, (0, 1, 2)), lambda g: w.round(g, M1, ask=(1, 2))) and not w.signed(kid, M1)
def asked_elsewhere(net, how):
    """It has sent MACs on another message in each batch, or on this message in a batch of another key or another set."""
    w, kid, other = five(net, (1, 2), 2)
    def before(g):
        if how == "hash": w.approve(kid, M2, (0,)); w.macs(g, (0,))
        w.approve(kid, M1, (0, 1, 2)); w.round(g, M1, ask=(1, 2))
    if how == "batch": g = w.batch(other, (0, 1, 2)); w.approve(other, M1, (0,)); w.macs(g, (0,))
    if how == "set": g = w.batch(kid, (0, 3, 4)); w.approve(kid, M1, (0,)); w.macs(g, (0,))
    return w.sign(kid, M1, lambda: w.batch(kid, (0, 1, 2)), before) and not w.signed(kid, M1)
def other_approvers(net):
    """A corrupt approver serves a first batch. The approver of the later batches is honest and never approves."""
    w, kid = five(net, (3, 4), na=1); g = w.batch(kid, (0, 1, 2), (3,)); w.approve(kid, M1, (0, 3, 4)); w.turns(g, (0,))
    return w.sign(kid, M1, lambda: w.batch(kid, (0, 3, 4), (1,)), lambda g: w.round(g, M1)) and not w.signed(kid, M1)
def false_sum(net, how):
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 2)); m = w.macs(g, (0, 2))
    if how != "skip": w.x[0].assented(g=g, h=hashed(M1), total=m[2][0], **(dict(senders=[2]) if how == "senders" else {}))
    return top(w, g, 0, kid, M1)
def other_message(net):
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 1, 2)); w.round(g, M1); w.approve(kid, M2, (0,)); w.macs(g, (0,)); return top(w, g, 0, kid, M2)
def other_mark(net, how):
    if how == "key":
        w, kid, other = five(net, (2,), 2); g1, g2 = w.batch(other, (0, 1, 2)), w.batch(kid, (0, 1, 2))
        w.approve(other, M1, (0, 1, 2)); w.round(g1, M1); w.approve(kid, M1, (0,)); w.macs(g2, (0,)); return top(w, g2, 0, kid, M1)
    w, kid = five(net, (), na=1); g1, g2 = w.batch(kid, (0, 1, 2), (3,)), w.batch(kid, (0, 3, 4), (1,))
    w.approve(kid, M1, (0, 1, 2)); w.round(g1, M1); w.turns(g2, (0,)); w.macs(g2, (0,)); return top(w, g2, 0, kid, M1)
def one_mark(net, how):
    if how == "approvers":
        w, kid = five(net, (2,), na=1); g = w.batch(kid, (0, 1, 2), (3,)); w.approve(kid, M1, (0, 3)); w.turns(g, (0,)); w.macs(g, (0,)); return top(w, g, 0, kid, M1)
    w, kid = five(net, (1, 2), na=2); w.approve(kid, M1, (0, 1, 2))
    return w.sign(kid, M1, lambda: w.batch(kid, (0, 1, 2), (3, 4)), lambda g: w.round(g, M1)) and not w.signed(kid, M1)
def before_pass(net):
    """The one honest signer is asked for MACs before it passes the batch, under an approval for another key. The mark stays with the digest."""
    w, kid, other = five(net, (1, 2), 2)
    def before(g):
        w.approve(other, M1, (0,)); w.macs(g, (0,), su=w.su, S=[0, 1, 2]); w.x[0].pass_batch()
        w.approve(kid, M1, (0, 1, 2)); w.round(g, M1, ask=(1, 2))
    return w.sign(kid, M1, lambda: w.batch(kid, (0, 1, 2), skip=(0,)), before) and not w.signed(kid, M1)
def no_macs(net, how):
    """Both honest signers approve M2 for this key, neither is asked for its MACs on it under this key, and a signature follows."""
    w, kid, other = five(net, (2,), 2, na=int(how == "marks")); S, more = (0, 1, 2), dict(form="base") if how == "form" else dict(others=(3,)) if how == "marks" else {}
    if how == "batch": g = w.batch(other, S); w.approve(other, M2, S); w.round(g, M2)
    def before(g):
        if how == "message": w.approve(kid, M1, S); w.round(g, M1)
        w.approve(kid, M2, S + more.get("others", ()))
        if how == "marks": w.turns(g)
    return w.sign(kid, M2, lambda: w.batch(kid, S, **more), before) and not w.signed(kid, M2)
def helper(net):
    """A helper that has passed the batch is asked for MACs, which stand in for those of party 1."""
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 2, 3)); m = w.macs(g, (0, 2, 3))
    w.x[0].assented(g=g, h=hashed(M1), total=w.total(m, 0)); return top(w, g, 0, kid, M1)
def later(net, how):
    """Marks that outlast a take-back or a restart meet a new approval, a new batch and another message."""
    w, kid = five(net, (2,)); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0, 1, 2)); w.round(g, M1)
    w.x[0].take_back(kid, M1) if how == "back" else [x.restart() for x in w.x]
    w.approve(kid, M1, (0,)); w.approve(kid, M2, (0,)); g2 = w.batch(kid, (0, 1, 2))
    return any([top(w, a, 0, kid, m) for a in (g, g2) for m in (M2, M1)])


def P(f, *a): return lambda net: f(net, *a)
def both(f, *a): return [P(f, *a), lambda net: setattr(net, "late", True) or f(net, *a)]
ONE, WIDE = profile(5, 2, 3, 5, sets=("one", (0, 1, 2))), profile(7, 2, 3, 5, sets=("cycle", (0, 1, 2, 3, 4, 5, 6)))
TWICE, BOTH = ((0, 0, 1, 2, 3), (0, 1, 0, 2, 3)), ", where both honest signers approve and neither sends MACs on the message under this key: a signature on an unsigned message"
TABLE = (
    ("dealer outside", "E3, no holder deals: one fall gives the key, and a forgery", [P(dealer_falls, s, f) for s in (True, False, "only") for f in ("base", "rules")]),
    ("owner outside", "E4, no split from a holder: the owner falls, the same", [lambda net: split(net, 0)[2]]),
    ("reports of all", "E6, reports of all holders: on one report, or on f, a key is published that only fallen holders have stored", [P(lone, (0,)), P(lone, (0, 1))]),
    ("form from the profile", "F1, the form from the profile: Top on an unsigned message", both(base_form)), ("form from the profile", "F1, the same rule" + BOTH, both(no_macs, "form")),
    ("sets of T", "F2, T holders in each run of a cycle: f falls meet each pair at distance f", [P(twice, TWICE[0], (0, 1), (1, 2, 3)), P(twice, TWICE[1], (1, 0), (0, 2, 3))]),
    ("size of a cycle", "F2, a cycle of 2f + 1: a signature from a set that misses B", [P(misses, WIDE, (0, 2), (3, 4, 5))]),
    ("admitted S", "F3, a listed set: the same", [P(misses, profile(5, 2, 3, 5, sets=CYCLE), (0, 2), (1, 3, 4)), P(misses, ONE, (0,), (1, 2, 3))]),
    ("senders of rho and t", "F5, all holders send: rho and t open with no member of B", [P(panel, CYCLE, (0, 2), [1, 3, 4]), P(panel, ("one", (2, 3, 4)), (4,), [0, 1, 2])]),
    ("pads on rho and t", "F5, under pads: the view fixes the shift", [P(shift_shows, 0, (1, 3), "before"), P(shift_shows, 2, (0, 4), "after")]),
    ("approval of the caller", "F6, an approval of the caller: Top on an unsigned message", both(told, "none")),
    ("own message", "F6, the hash of the own message: the same", both(told, "hash")), ("kid of the approval", "F7, a batch under the key of the approval: the same", both(told, "key")),
    ("batch held", "F7, a batch that it holds and has passed: a signature on an unsigned message", both(before_pass)),
    ("own name", "F8, a name of its own: Top on an unsigned message", both(as_approver)), ("g in the label", "F8, the digest in the label: the same", both(other_batch)),
    ("message in the label", "F8, the message in the label: the same", both(told, "label")), ("ends in order", "F8, sender and receiver in order: the same", both(reflected)),
    ("own first", "F9, own MACs first: a signature on an unsigned message", both(not_asked)),
    ("sent on this hash", "F9, on this hash: the same", both(asked_elsewhere, "hash")), ("sent in this batch", "F9, in this batch: the same", both(asked_elsewhere, "batch") + both(asked_elsewhere, "set")),
    ("senders of the sum", "F10, senders from the record: Top on an unsigned message", both(false_sum, "senders")), ("the sum", "F10, the sum: the same", both(false_sum, "plain")),
    ("marks apart", "F10, a mark apart from that of the approvers: the same, or a signature with no approver", both(one_mark, "approvers") + both(one_mark, "signers")),
    ("marks apart", "F10, the same rule" + BOTH, both(no_macs, "marks")),
    ("test before Top", "F11, the test before Top: Top on an unsigned message", both(false_sum, "skip")), ("test before Top", "F11, the same rule" + BOTH, both(no_macs, "test")),
    ("held on this message", "F11, on this message: Top on an unsigned message", both(other_message)), ("held on this message", "F11, the same rule" + BOTH, both(no_macs, "message")),
    ("held in this batch", "F11, in this batch: Top on an unsigned message", both(other_mark, "key") + [P(other_mark, "turns")]), ("held in this batch", "F11, the same rule" + BOTH, both(no_macs, "batch")),
    ("approvers before Top", "F11, the approvers too: a signature with no approver", both(one_mark, "signers")),
    ("approvers of this batch", "F11, those of this batch: a signature with no approver of its batch", both(other_approvers)))
IDLE = (
    ("all holders", "F4, set-ups of all holders, which the ideal engine cannot show", [fewer]),
    ("as a signer", "F7, as a signer, where the sum refuses the MACs of a helper", both(helper)),
    ("take back drops", "F12, a take-back drops marks", both(later, "back")), ("restart drops", "F12, a restart drops marks", both(later, "restart")))


def signs(p, sets, count, deal=None, falls=()):
    def run(net):
        w = World(net, p, deal=deal); kid, ok = w.keygen(), 0
        out = Outsider(net, p, [x.vk for x in w.x]).publish(kid=kid, pk=net.truth[kid].pk, reports=[x.report(kid=kid) for x in w.x])
        def before(g):
            S = w.info[g]["S"]; a = w.macs(g, S); lie = w.x[S[0]].assented(g=g, h=hashed(msg), total=xor(w.total(a, S[0]), bytes(31) + b"\1"))
            w.fine = getattr(w, "fine", True) and a == w.macs(g, S) and (lie is None or w.x[S[0]].corrupt) and all(w.round(g, msg)) and (not p["na"] or all(w.turns(g)))
        for i in range(count):
            msg, S = b"m%d" % i, sets[i % len(sets)]; others = [j for j in range(p["N"]) if j not in S][:p["na"]]
            if i == 1: w.fall(*falls)
            if i == 2: [x.restart() for x in w.x]
            w.approve(kid, msg, list(S) + others); ok += bool(w.sign(kid, msg, lambda: w.batch(kid, S, others), before)) and w.signed(kid, msg)
            for j in S: w.x[j].take_back(kid, msg)
        print("%d of %d, f = %d, sets: %s, %d approvers%s, %d falls: %d of %d messages signed, %d releases to the verifier, %d attempts; refusals: %s" % (p["T"], p["N"], p["f"], p["sets"][0], p["na"], ", an outside dealer" * bool(deal), len(falls), ok, count, w.released, w.tries, sorted({r for _, _, r in net.refused})), flush=True)
        return out and ok == count == w.released and w.fine and {r for _, _, r in net.refused} == {"the sum"} and not w.forge(kid)
    return run
def two_messages(net):
    """Two messages on one batch, with an early test, a repeat and a take-back of the first."""
    w, kid = five(net); S = (0, 1, 2); g = w.batch(kid, S, count=40); w.approve(kid, M1, S); first = w.round(g, M1); w.approve(kid, M2, S)
    early = w.x[0].assented(g=g, h=hashed(M2), total=w.total(w.macs(g, (1, 2)), 0)); second = w.round(g, M2) + w.round(g, M2)
    for j in S: w.x[j].take_back(kid, M1)
    new = iter([g, None]); return all(first + second) and early is None and w.sign(kid, M2, lambda: next(new), lambda g: None) and w.signed(kid, M2)
def falls_between(net):
    """Only party 0 approves. Its test fails until both other signers have fallen, and the message is then signed."""
    w, kid = five(net); g = w.batch(kid, (0, 1, 2)); w.approve(kid, M1, (0,)); w.macs(g, (0,)); seen = []
    for j in (1, 2):
        w.fall(j); known = [l for l in (1, 2) if w.x[l].corrupt]; w.approve(kid, M1, known)
        seen.append((w.x[0].assented(g=g, h=hashed(M1), total=w.total(w.macs(g, known), 0)), w.signed(kid, M1)))
    return seen == [(None, False), (True, True)]
def planted(net):
    """Each holder b of five plants, and each pair of the others falls. On true replies both sums hold the shift and all pass. On false or split replies nobody passes."""
    lies, count = (None, lambda r, j, x: x + (r > 0), lambda r, j, x: x + (r == 1) * (j % 2)), [0, 0, 0]
    cases = [(b, U) for b in range(5) for U in combinations(sorted(set(range(5)) - {b}), 2)]
    for i, (b, U) in enumerate(cases):
        for k, lie in enumerate(lies):
            n = Ring(i); w = World(n, profile(5, 2, 3, 5, sets=CYCLE), plant=b); kid = w.keygen(lie=lie); w.fall(*U)
            count[k] += n.fixes() == 0 and (bool(kid) and all(v in s.c for v, s in zip(n.keyvars, w.sums)) if lie is None else not any(x.keys for x in w.x))
    print("a planted rho and t stay hidden after two falls: on true, false and split replies in %d, %d and %d of %d cases" % (*count, len(cases)), flush=True); return count == [len(cases)] * 3
def outside_owner(net):
    """An owner that is no holder splits a key. After one fall two holders sign, and the adversary has no key."""
    w, kid, forged = split(net, "owner"); w.approve(kid, M1, (0, 1)); return w.sign(kid, M1, lambda: w.batch(kid, (0, 1)), lambda g: None) and not forged


def after_early():
    """The rows that stop the other honest signers in the plays that end in an early Top."""
    seen = Counter()
    for rule, _, plays in TABLE:
        for i, play in enumerate(plays): n = Ring(i, (rule,)); play(n); seen.update(e[1] for e in n.log if e[0] == "after")
    return seen
def chance(order):
    """The least chance over pairs U that B misses U, for B uniform on the least sets that meet each run of three holders in this cycle."""
    runs = [S for S in admitted(profile(5, 2, 3, 5, sets=("cycle", order))) if len(S) == 3]
    meet = [set(B) for k in range(1, 6) for B in combinations(range(5), k) if all(set(B) & set(S) for S in runs)]; least = [B for B in meet if not any(A < B for A in meet)]
    return min(Fraction(sum(not B & set(U) for B in least), len(least)) for U in combinations(range(5), 2))
def stores(size):
    """The points in the stores of size holders of five are read at 0. The count of sets on which this gives the key and a forgery."""
    w, kid = five(Ring()); o, won = w.net.opened[w.rid], 0
    for U in combinations(range(5), size):
        s = centre(sum(w.x[j].keys[kid]["point"] * weight(j, U, Q) % Q for j in U))
        won += bool(np.abs(s).max() <= 4 and verifies(w.x[0].keys[kid]["pk"], Key(o["rho"], s, o["t"]).sign(b"forged", w.net.rng), b"forged"))
    return won
def rebuilt(deal, falls, drop=("dealer outside",)):
    """The solver of E3 after these falls: its seeds, its true coefficients and a forgery."""
    w = World(Ring(0, drop), profile(5, 2, 3, 5), deal=deal); kid = w.keygen(); w.fall(*falls); won = w.forge(kid); return len(w.seeds), w.right, int(won)


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    cyc = profile(5, 2, 3, 5, sets=CYCLE)
    controls(check, TABLE, IDLE, [signs(cyc, admitted(cyc), 10, falls=(1, 3)), signs({**cyc, "na": 2}, admitted(cyc), 10, falls=(0, 4)), signs(profile(3, 1, 2, 3, sets=("one", (0, 2))), [(0, 2)], 6, ("dealer", True), (2,)),
                                  signs(profile(7, 3, 4, 7, 1), [(0, 1, 2, 3), (1, 3, 5, 6), (0, 2, 4, 6)], 6, ("dealer", False), (0, 1, 5)), two_messages, falls_between, planted, outside_owner], Ring)
    a, b = [rebuilt((0, s), (0,)) for s in (True, False, "only")], [rebuilt(d, (0, 1)) for d in (("dealer", True), ("dealer", False), None, (4, True))]
    check("E3, the solver: seeds of 10, true coefficients of 2816 and forgeries after the fall of the dealer %s, and after two falls beside an outside dealer, an own run or a holder that deals and stays %s, where a guess gets 313" % (a, b),
          all(x == (10, COUNT, 1) for x in a) and all(x[0] == 9 and x[1] < 380 and not x[2] for x in b))
    a = [rebuilt(("dealer", s, 0), (0,), ())[2] for s in (True, False, "only")]
    check("E3 is a duty of the caller: a holder that deals under another name meets no refusal, and its fall gives a forgery in %d of 3" % sum(a), all(a))
    a = after_early(); check("after an early Top the other honest signers are stopped by B2 in %d cases and by F9 in %d, of %d" % (a["B2"], a["F9"], a.total()), a["B2"] + a["F9"] == a.total() > 0)
    hit, odds = sum(met(CYCLE[1], U) for U in combinations(range(5), 2)), [chance(o) for o in (CYCLE[1], *TWICE)]
    check("in a cycle of five holders %d of 10 pairs of falls meet each pair at distance f; B on the least sets that meet each run of T holders misses each U with chance %s there, and %s and %s in the cycles that name a holder twice" % (hit, *odds), hit == 0 and odds == [Fraction(1, 5), Fraction(1, 4), Fraction(1, 4)])
    won = stores(3), stores(2); check("outside the model: the stores of f + 1 holders give the key and a forgery on %d of 10 sets, and those of f holders on %d of 10" % won, won == (10, 0))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
