#!/usr/bin/env python3
"""Laundering of a copied ledger in Flurry, and three rules on gifts, on the reference code at 3 of 5.
Run: python3 randomness-flurry-gifts.py      (it imports the references in specs/reference)
The rules are those of proofs/resets-short-keys.md, section 5: printed, ordinary (variant A), own (B1) and all (B2).
Keys, shares, tags, Enter, Give, Take and sessions are the reference's. Pair keys are drawn directly, and G is SHAKE256
on the label and the input in place of cSHAKE256, for speed. Amounts are printed in first ledgers, B / nu_D."""
import copy, hashlib, random, struct
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
import importlib
import numpy as np
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")
Obj, need, Abort = R.Obj, R.need, R.Abort
class St:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n; return s.buf[s.at - n:s.at]
G = R.G = F.G = lambda label, x: St(bytes([len(label)]) + label.encode() + x)
b, u64, T, D = F.b, F.u64, 3, F.b(1, 2, 3, 4, 5)

# rule = (name, which gifts need witnesses, h, witnesses are named)
def account(kid, i, life, W): return G("account", kid + b(i) + life + b"".join(b(j) + w for j, w in W)).read(64)
def wtag(k, kid, w, j, life, acct, a, amt, i, to): return G("witness", k + kid + b(w, j) + life + acct + u64(a, amt) + b(i) + to).read(32)
def Witness(p, key, j, acct, a, amt, i, to):
    need(j != p.i and amt >= 1 and key.marks.get((j, acct), 0) <= a, "the mark is higher")
    key.marks = key.marks | {(j, acct): a + amt}
    return wtag(p.K[j], key.kid, p.i, j, key.life, acct, a, amt, i, to)
def Give(rule, p, key, i, to, amt, a=0, tags=()):
    if rule.which == "all" or (rule.which == "own" and i == p.i):
        W = dict(key.W); need(a >= key.given and [w for w, _, _ in tags] == sorted({w for w, _, _ in tags}), "refused")
        good = [w for w, life, t in tags if w in W and (life == W[w] or not rule.named)
                and t == wtag(p.K[w], key.kid, w, p.i, life, key.acct, a, amt, i, to)]
        need(len(good) >= rule.h and (key.ledger >= a + amt - key.given).all(), "too few witnesses")
        tag = F.Give(p, key, b(i) + to + u64(amt))   # a refused Give changes nothing
        key.ledger, key.given = key.ledger - (a - key.given), a + amt
        return tag
    return F.Give(p, key, b(i) + to + u64(amt))
def Take(rule, p, key, W, entries):
    if rule.which: key.inv = key.acct = account(key.kid, p.i, key.inv, W); key.W = W   # gifts name the account
    if rule.name != "ordinary": return F.Take(p, key, key.inv + b"".join(b(j) + u64(x) + t for j, x, t in entries)) if entries else None
    need(key.inv and [j for j, _, _ in entries] == sorted({j for j, _, _ in entries}), "refused"); inv, key.inv = key.inv, None
    kept = [x for j, x, t in entries if t == F.gift(p.K[j], key.kid, j, p.i, inv, x)]
    key.ledger = key.ledger + sum(sorted(kept, reverse=True)[T - 1:])

class World:
    def __init__(w, seed, rule, corrupt):
        w.rng = rng = random.Random(seed); w.fresh = lambda n=64: rng.randbytes(n); w.rule, w.C = rule, corrupt
        sk = [R.KeyGen_internal(w.fresh(32)) for _ in D]
        lst = F.make_list(bytes([65, T, 5]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk), w.fresh())
        pair = {(i, j): w.fresh(32) for i in D for j in D if i <= j}
        w.P = {i: Obj(sk=sk[i - 1], lst=lst, i=i, epoch=1, count=0, K={j: pair[min(i, j), max(i, j)] for j in D}) for i in D}
        w.key = {}; list(F.NewKey(w.P, w.key, lst, D, struct.pack("<QQB", 1, 900, 0), w.fresh(32), w.fresh))
        w.kid, w.unit = w.key[0].kid, int(w.key[1].ledger[0])
        for i in D:
            k = w.key[i]; k.W = [(j, w.key[0].life[j]) for j in D if j != i]
            k.acct, k.given, k.marks = account(w.kid, i, k.life, k.W), 0, {}
    def enter(w, i):
        inv, k = F.Enter(w.P[i], w.key[0].enter[i] + w.fresh(32), w.fresh()); k.marks, k.given = {}, 0
        W = [(j, w.key[j].life) for j in D if j != i]
        return k, W, account(w.kid, i, inv, W) if w.rule.which else inv
    def tags(w, j, src, amt, i, to, helpers):
        """The adversary's best set of tags: corrupt witnesses always tag, and just enough honest witnesses are asked."""
        out = [(c, w.key[c].life, wtag(w.P[j].K[c], w.kid, c, j, w.key[c].life, src.acct, src.given, amt, i, to)) for c in w.C if c != j]
        for s, k in helpers:
            if len(out) >= (w.rule.h or 0): break
            try: out.append((s, k.life, Witness(w.P[s], k, j, src.acct, src.given, amt, i, to)))
            except Abort: pass
        return sorted(out)
    def helpers(w, j, how):
        for s in D:
            if s == j or s in w.C: continue
            yield s, w.key[s] if how == "true" else w.enter(s)[0] if how == "new" else copy.copy(w.frozen[s])
    def handover(w, j, src, i, how="true", false=()):
        k, W, to = w.enter(i); amt = int(src.ledger.min()); entries = []
        try: entries.append((j, amt, Give(w.rule, w.P[j], src, i, to, amt, src.given, w.tags(j, src, amt, i, to, w.helpers(j, how)))))
        except Abort: pass
        entries += [(c, 2 ** 55, F.gift(w.P[i].K[c], w.kid, c, i, to, 2 ** 55)) for c in false]
        Take(w.rule, w.P[i], k, W, sorted(entries)); return k
    def signs(w, keys):
        try: return all(v for n, v in F.Session(w.P, {0: w.key[0]} | keys, b(*sorted(keys)), b"", b"m", w.fresh(32), w.fresh) if n.startswith("check: the sig"))
        except Abort: return False

def three_bad(w, rounds, resume=True, how="true"):  # 4 and 5 are corrupt, a snapshot of 1 gives to new processes of 2
    snap = copy.copy(w.key[1]); w.frozen = {s: copy.copy(w.key[s]) for s in D}
    got = [w.handover(1, copy.copy(snap) if resume else snap, 2, how, w.C) for _ in range(rounds)]
    return sum(int(k.ledger.min()) for k in got) / w.unit
def in_turn(w, rounds, resume=True, how="true"):    # one snapshot at a time, each giving to new processes of its own party
    new = {}
    for j in (1, 2, 3):
        snap = copy.copy(w.key[j]); w.frozen = {s: copy.copy(w.key[s]) for s in D}
        new[j] = [w.handover(j, copy.copy(snap) if resume else snap, j, how) for _ in range(rounds)]
    funded = sum(int(k.ledger.min()) for j in new for k in new[j]) / w.unit
    return funded, sum(w.signs({j: new[j][r] for j in new}) for r in (0, rounds - 1))
def waiting(w, n, resume=True):  # n states of 4 and 5 enter and wait; snapshots of 1, 2, 3 in turn each give a whole ledger to all of them
    wait = [((4, 5)[r % 2], *w.enter((4, 5)[r % 2]), []) for r in range(n)]
    for j in (1, 2, 3):
        snap = copy.copy(w.key[j])
        for i, k, W, to, got in wait:
            src = copy.copy(snap) if resume else snap; amt = int(src.ledger.min())
            if amt == 0: continue
            try: got.append((j, amt, Give(w.rule, w.P[j], src, i, to, amt, src.given, w.tags(j, src, amt, i, to, w.helpers(j, "true")))))
            except Abort: pass
    for i, k, W, to, got in wait: Take(w.rule, w.P[i], k, W, sorted(got))
    return sum(int(k.ledger.min()) for _, k, *_ in wait) / w.unit
def planned(w):  # an honest planned restart of party 1, with the gifts that leave all five ledgers as equal as the rule allows
    k, W, to = w.enter(1); own = w.unit; x = 0 if w.rule.name != "ordinary" else w.unit // 4
    helpers = [(s, w.key[s]) for s in D if s != 1]
    entries = [(1, own, Give(w.rule, w.P[1], w.key[1], 1, to, own, 0, w.tags(1, w.key[1], own, 1, to, helpers)))]
    entries += [(j, x, Give(w.rule, w.P[j], w.key[j], 1, to, x)) for j in D[1:] if x]
    Take(w.rule, w.P[1], k, W, entries)
    return min(int(k.ledger.min()), *[int(w.key[j].ledger.min()) for j in D[1:]]) / w.unit

if __name__ == "__main__":
    mk = lambda name, which=None, h=0, named=True: Obj(name=name, which=which, h=h, named=named)
    rules = [mk("printed"), mk("ordinary"), mk("own, h=3", "own", 3), mk("own, h=2", "own", 2), mk("all, h=4", "all", 4), mk("all, h=3", "all", 3)]
    n = 20
    print("play | " + " | ".join(r.name for r in rules))
    row = lambda name, f: print(name + " | " + " | ".join(f(r) for r in rules), flush=True)
    row("two corrupt, a snapshot of 1 gives to 2, 20 times", lambda r: f"{three_bad(World(1, r, (4, 5)), n):.0f}")
    row("  the same with no copy", lambda r: f"{three_bad(World(1, r, (4, 5)), n, False):.0f}")
    row("nobody corrupt, snapshots of 1, 2, 3 in turn, own gifts (funded; first and last set sign)", lambda r: "%.0f; %d" % in_turn(World(2, r, ()), n))
    row("  the same with no copy", lambda r: "%.0f; %d" % in_turn(World(2, r, ()), n, False))
    row("the same with 5 corrupt", lambda r: "%.0f; %d" % in_turn(World(3, r, (5,)), n))
    row("  control: the witnesses are resumed from snapshots too", lambda r: "%.0f; %d" % in_turn(World(3, r, (5,)), n, True, "copied"))
    row("  new processes are offered as witnesses", lambda r: "%.0f; %d" % in_turn(World(3, r, (5,)), n, True, "new"))
    print("  control: the rule 'own, h=3' with witnesses that are not named, new processes offered: %.0f; %d"
          % in_turn(World(3, mk("own", "own", 3, False), (5,)), n, True, "new"))
    row("nobody corrupt, snapshots of 1, 2, 3 in turn give to 20 waiting states of 4 and 5", lambda r: f"{waiting(World(5, r, ()), n):.0f}")
    row("  the same with no copy", lambda r: f"{waiting(World(5, r, ()), n, False):.0f}")
    row("least ledger after one planned restart", lambda r: f"{planned(World(4, r, ())):.2f}")
