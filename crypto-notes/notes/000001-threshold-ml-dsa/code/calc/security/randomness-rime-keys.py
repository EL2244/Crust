#!/usr/bin/env python3
"""Copied and repeated runs of key generation in Rime and in Rime under two counts, on the two reference programs.
Run: python3 randomness-rime-keys.py      (about eight minutes; it imports code/rime/reference and specs/reference/rime-capped)

An honest run is hit if it has a twin: a copy that is made before it takes the reply to round 3, or a second run on the
same bytes that takes the same first two replies. The twins and the corrupt parties take the reply to round 3 on a side
branch. A corrupt dealer then hides its own image less the images that it read there and whose pieces the corrupt
parties lack. Honest parties run Rime's reference unchanged, and under two counts its steps with the changes of that
form. All primitives are real. Counts live in memory, and no host keeps marks. Outside the controls the adversary reads
only messages and the states of corrupt parties. A key is planted if the corrupt parties sign alone under it, for the
verifier of the package cryptography. A line with no plant shows that this one move fails."""
import copy
import importlib
import sys
from itertools import combinations, product
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

CODE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(CODE / "rime" / "reference"), str(CODE.parent / "specs" / "reference" / "rime-capped")]
fips, core, K, sign, suites, cap = map(importlib.import_module, "fips core keygen sign suites party".split())
Abort, Record, le, split, xor, q = core.Abort, core.Record, core.le, core.split, core.xor, core.q


def fresh(label, size=32): return fips.shake256(label.encode()).read(size)


def verifies(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message, b"")
        return True
    except InvalidSignature:
        return False


def signs_alone(rho, t1, pk, s1, tries=16):
    """Whoever knows a short s1 with A s1 near t signs after a few tries, since it need not hide s1."""
    mu, g = fips.message_hash(pk, b"", b"forged"), Record(rho=rho, t1=t1)
    for k in range(tries):
        y = core.unpack(fresh(f"forge/{k}", 3200), 20) - 2**19 + 1
        w1 = fips.high_bits(cap.image(rho, np.concatenate([y, np.zeros(1536, np.int64)])))
        ctilde = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        sig = cap.Combine(g, w1, ctilde, y + core.times(fips.sample_in_ball(65, ctilde), s1))
        if sig and verifies(pk, b"forged", sig):
            return True
    return False


# Rime under two counts takes Rime's key generation at N = T. The runs of its reference are generators, which cannot be
# copied, so the steps are Rime's here, with the changes of section 6 of its specification. The honest run must give the reference's bytes.

class Capped:
    def start(self, description):
        self.row = cap.read_description(description)
        T = self.row.P.T
        self.P = Record(T=T, N=T, n1=1280, n2=1536, bound=False, seed_keys=False, form="capped", suite=Record(head=b"rime/capped-65/", level=65))
        self.d = Record(bytes=description, P=self.P, keys=self.row.keys, pid=self.row.pid)
        self.k, self.views, self.entries = 1, [self.d.pid], {}


class CappedParty(Capped, K.Party):
    def __init__(self, seed, description, bytes_):
        self.start(description)
        self.seed, self.i, self.ps, self.over = seed, K.place_of(self.d, seed), {}, False
        self.run = core.HK(b"run", [seed, self.views[0], bytes_])
        self.role = self.draw(b"role")
        self.U = cap.others(self.P, self.i)
        self.seeds = {core.dealt(self.P, self.i)[0]: self.deal(b"seed", self.U)}

    def padded_images(self):
        self.x, self.r = cap.Piece(self.row.P, *self.seeds.values(), self.sid, self.U)
        clear = bytes(64) + core.pack_mod_q(cap.image(self.rho, self.x >> 10))
        self.opening = self.deal(b"opening", self.views[2], 48)
        return xor(clear, self.image_pad(self.i, self.opening, len(clear)))

    def certify(self):
        g = cap.group(self.d.bytes, self.views[4], self.public)
        secret = self.deal(b"root") + b"".join(self.pair_key(j) for j in sorted(self.ps)) + b"".join(self.seeds.values()) + le(self.r, 1)
        box = K.make_box(self.seed, g.gid, self.i, secret)
        cap.Load(g, self.i, K.open_box(self.seed, g.gid, self.i, box))  # (V8)
        return box + K.identity_sign(self.seed, b"certify", K.certified(g, self.i, box), self.draw(b"sig")[:32])


class CappedCoordinator(Capped, K.Coordinator):
    def __init__(self, description): self.start(description)

    def recovery_data(self, certifications):
        data = le(len(self.d.bytes), 4) + self.d.bytes + self.views[4] + self.public + b"".join(certifications.values())
        cap.Check(data)
        return data


# The play.

def ahead(describe, N, party, coordinator):
    """A run up to the messages of round 3, on the first bytes with which an honest run ends well."""
    seeds = {i: fresh(f"identity/{i}") for i in range(1, N + 1)}
    description = describe([K.identity(seed)[0] for seed in seeds.values()])
    for draw in range(20):
        coins = {i: fresh(f"run/{draw}/{i}") for i in seeds}
        parties, co = {i: party(seeds[i], description, coins[i]) for i in seeds}, coordinator(description)
        messages, back = {i: p.message() for i, p in parties.items()}, []
        for _ in range(2):
            back.append(co.replies(messages))
            messages = {i: parties[i].step(reply) for i, reply in back[-1].items()}
        base = Record(seeds=seeds, description=description, coins=coins, party=party, coordinator=coordinator, parties=parties, co=co, back=back, m3=messages)
        try:
            base.honest = play(base, set(), set()).data
            return base
        except Abort:
            continue


def hidden(P, j):
    """The place of the hidden images in a message of round 3."""
    return slice(64 * (P.N - j) + K.ids_size(P, j), K.entry_size(P, 3, j))


def locks(P, j, m4):
    """The locks on the opening of dealer j that the messages m4 of round 4 list."""
    return [split(m4[l], 48)[K.gated(P, l).index(j) - len(K.gated(P, l))] for l in K.above(P, j) if P.bound and l in m4]


def images(co, j, m3, op):
    """The images that op opens in the message m3 of dealer j, or none."""
    padded = m3[hidden(co.P, j)]
    clear = xor(padded, co.image_pad(j, op, len(padded)))
    return dict(zip(core.dealt(co.P, j), (core.unpack(x, 23) for x in split(clear[64:], K.image_size(co.P))))) if clear[:64] == bytes(64) else {}


def hide(co, j, m3, op, shown):
    at, clear = hidden(co.P, j), bytes(64) + b"".join(map(core.pack_mod_q, shown.values()))
    return m3[:at.start] + xor(clear, co.image_pad(j, op, len(clear))) + m3[at.stop:]


def twin(base, i, how):
    """A copy of the run of party i, or a second run on the same or on new bytes that takes the first two replies."""
    if how == "copy":
        return copy.deepcopy(base.parties[i])
    p = base.party(base.seeds[i], base.description, base.coins[i] if how == "same bytes" else fresh(f"new/{i}"))
    p.message()
    for replies in base.back:
        p.step(replies[i])
    return p


def play(base, C, hit, cancel=True, how="copy"):
    parties, co, m3 = copy.deepcopy((base.parties, base.co, base.m3))
    P, sets = co.P, core.subsets(co.P.N, co.P.T - 1)
    twins, lost = {i: twin(base, i, "copy") for i in C}, set()
    for i in hit:
        try:
            twins[i] = twin(base, i, how)
        except Abort as why:
            lost.add(str(why))
    side = {i: twins[i].step(reply) for i, reply in copy.deepcopy(co).replies(m3).items() if i in twins}
    read = {U: t for j in twins if core.dealt(P, j) for U, t in images(co, j, m3[j], xor(side[j][:48], *locks(P, j, side))).items()}
    dealt = [U for U in sets if core.dealer(P, U) in C]
    cut = [U for U in sets if C <= set(U) and U in read and dealt and cancel]
    if cut:
        # A piece that only corrupt parties hold, or else any piece that one of them deals.
        own = min(dealt, key=lambda U: len(set(U) | C) < P.N)
        c = parties[core.dealer(P, own)]
        shown = images(co, c.i, m3[c.i], c.opening)
        shown[own] = (shown[own] - sum(read[U] for U in cut)) % q
        m3[c.i] = hide(co, c.i, m3[c.i], c.opening, shown)
        c.mine = m3[c.i][:hidden(P, c.i).stop], b""
    size = 32 * P.T + 97 if P.form == "capped" else K.secret_size(P) + 64
    for i in C:  # A corrupt party certifies an empty box, with no test.
        parties[i].certify = lambda p=parties[i]: bytes(size) + K.identity_sign(
            p.seed, b"certify", K.certified(K.group(p.d, p.views[4], p.public), p.i, bytes(size)), bytes(32))
    messages = m3
    for _ in range(2):
        messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
    return Record(data=co.recovery_data(messages), cut=cut, twins=twins, parties=parties, lost=lost)


refusals = set()


def outcome(base, C, hit, how="copy"):
    try:
        r = play(base, C, hit, how=how)
        g = [K.recover(base.seeds[i], base.description, r.data) for i in base.seeds if i not in C][0].g
    except Abort as why:
        refusals.add(str(why))
        return "refused"
    refusals.update(r.lost)
    known = {U: seed for i in C for U, seed in r.twins[i].seeds.items()}
    s = sum(core.piece(g.P, seed, g.sid, U) for U, seed in known.items())
    planted = signs_alone(g.rho, fips.power2round(g.t)[0], g.pk, s[:1280])
    return "planted" if planted else "cut" if r.cut else "whole"


def rime(T, N, bound):
    P = suites.params(suites.suite_of(1 + suites.BOUND * bound), T, N)
    return ahead(lambda keys: K.describe(P, b"copies", keys), N, K.Party, K.Coordinator)


def subsets_of(parties): return [set(x) for size in range(len(parties) + 1) for x in combinations(parties, size)]
def show(parties): return "".join(map(str, sorted(parties))) or "none"


print("Rime, suite 1. Each line plays every set of f corrupt parties beside every set of copied honest runs.")
print("The rule: a plant needs N - T + 1 corrupt parties and hits of the T - f lowest-numbered honest parties, or with locks of all.")
print("T of N | f | locks | plays | planted | cut, not planted | whole | refused | as the rule | least hits that plant")
bases, seen = {}, []
for T, N in [(2, 2), (2, 3), (3, 3), (3, 4), (4, 5)]:
    for f, bound in product(range(1, T), (False, True)):
        base = bases[T, N, bound] = bases.get((T, N, bound)) or rime(T, N, bound)
        results = []
        for C in map(set, combinations(base.seeds, f)):
            honest = sorted(set(base.seeds) - C)
            needed = set(honest if bound else honest[:T - f])
            results += [Record(at=(T, N, bound), C=C, hit=hit, end=outcome(base, C, hit), rule=f > N - T and needed <= hit, every=hit == set(honest)) for hit in subsets_of(honest)]
        count = [sum(r.end == word for r in results) for word in ("planted", "cut", "whole", "refused")]
        agree = sum((r.end == "planted") == r.rule for r in results)
        least = min((len(r.hit) for r in results if r.end == "planted"), default="none")
        print(f"{T} of {N} | {f} | {'yes' if bound else 'no'} | {len(results)} |", " | ".join(map(str, count)), f"| {agree} | {least}", flush=True)
        assert agree == len(results)
        seen += results
print("tests of honest parties that refused:", ", ".join(sorted(refusals)))
print("control, the rule 'locks stop every plant' fails in", sum(r.at[2] and r.end == "planted" for r in seen), "plays")
print("control, the rule 'a plant needs hits of all honest runs' fails with no locks in", sum(not r.at[2] and r.end == "planted" and not r.every for r in seen), "plays")
for bound in (False, True):
    print("3 of 3,", "locks," if bound else "no locks,", "single hits that cut an image out of the key:",
          "; ".join(f"{show(r.hit)} beside corrupt {show(r.C)}" for r in seen if r.at == (3, 3, bound) and r.end == "cut"))

print("\nRime: twins that are second runs.")
print("T of N | corrupt | hit | locks | copy | second run on the same bytes | control: on new bytes")
refusals.clear()
for T, N, C, hit in [(2, 2, {2}, {1}), (3, 3, {1, 2}, {3}), (3, 4, {3, 4}, {1}), (3, 4, {3, 4}, {1, 2}), (4, 5, {4, 5}, {1, 2}), (4, 5, {4, 5}, {1, 2, 3})]:
    for bound in (False, True):
        print(f"{T} of {N} | {show(C)} | {show(hit)} | {'yes' if bound else 'no'} |", " | ".join(outcome(bases[T, N, bound], C, hit, how) for how in ("copy", "same bytes", "new bytes")))
print("test at which a second run on new bytes refused:", ", ".join(sorted(refusals)))


def all_again(base):
    """No party is corrupt, and all run again on the same bytes."""
    parties, co = {i: base.party(seed, base.description, base.coins[i]) for i, seed in base.seeds.items()}, base.coordinator(base.description)
    messages = {i: p.message() for i, p in parties.items()}
    for _ in range(4):
        messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
    return co.recovery_data(messages) == base.honest


def nobody_corrupt(base):
    """All runs are copied, so all images open on the side branch. At N = T the coordinator then lists, at the place of party 1, an image of its own less all others."""
    parties, co, m3 = copy.deepcopy((base.parties, base.co, base.m3))
    P, twins, true = co.P, copy.deepcopy(parties), copy.deepcopy(co)
    side = {i: twins[i].step(reply) for i, reply in true.replies(m3).items()}
    op = {j: xor(side[j][:48], *locks(P, j, side)) for j in side}
    (own,) = core.dealt(P, 1)
    s = core.piece(P, fresh("coordinator"), co.sid, own)
    m3[1] = hide(co, 1, m3[1], op[1], {own: (core.image(P, co.rho, s) - sum(t for j in side if j > 1 for t in images(co, j, m3[j], op[j]).values())) % q})
    replies, ends = co.replies(m3), []
    m4 = {i: parties[i].step(replies[i]) for i in parties if i > 1}
    replies4 = co.replies({1: xor(op[1], *locks(P, 1, m4))} | m4)
    certified = {1: twins[1].step(true.replies(side)[1])} | {i: parties[i].step(replies4[i]) for i in m4}
    g = K.group(co.d, co.views[4], co.public)
    for act in (lambda: parties[1].step(replies[1]), lambda: co.recovery_data(certified)):
        try:
            act()
            ends.append("passes")
        except Abort as why:
            ends.append(str(why))
    return "yes" if signs_alone(g.rho, fips.power2round(g.t)[0], g.pk, s[:1280]) else "no", *ends


print("\nRime: no party is corrupt, and all runs are hit.")
print("T of N | locks | all run again: the same recovery data | the others certify a key of the coordinator | party 1 at this list | Check, with the certification of its twin")
for T, bound in product((2, 3), (False, True)):
    print(f"{T} of {T} | {'yes' if bound else 'no'} | {all_again(bases[T, T, bound])} |", " | ".join(nobody_corrupt(bases[T, T, bound])))


def rime_sessions(bound, second, count=3):
    """3 of 3, party 3 corrupt, party 2 cut out of the key, party 1 sound. second says who answers at place 2."""
    base = bases[3, 3, bound]
    r = play(base, {3}, {2}, second != "not cut")
    shares = {i: K.recover(base.seeds[i], base.description, r.data) for i in (1, 2)}
    g, cheat = shares[1].g, r.parties[3]
    assert r.cut == [(1, 3)] * (second != "not cut")
    shares[3] = Record(g=g, i=3, key=fresh("own/3"), pair={j: cheat.pair_key(j) for j in (1, 2)}, estimates={},
                       pieces={U: core.piece(g.P, seed, g.sid, U) for U, seed in cheat.seeds.items()})
    if second not in ("party", "not cut"):
        key = shares[2].pair[1] if second == "given the pair key" else fresh("guess")
        shares[2] = Record(g=g, i=2, key=fresh("own/2"), pair={1: key, 3: cheat.pair_key(2)}, estimates={}, pieces={(1, 3): np.zeros(2816, np.int64)})
    good, answered, shut = 0, 0, 0
    for s in range(count):
        signers = {i: sign.Signer(a) for i, a in shares.items()}
        co = sign.Session(g, {i: x.offer(fresh(f"offer/{s}/{i}", 48)) for i, x in signers.items()})
        co.take_commitments({i: signers[i].commit(b, fresh(f"next/{s}/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"salt/{s}/{i}") for i in signers}).items()})
        values = {i: signers[i].reveal(b, lambda *_: True) for i, b in co.reveal_requests(b"", b"message").items()}
        try:
            asks = co.sign_requests(values)
        except Abort:  # The seed of the pad of party 1 lies under a gate from the pair key of 1 and 2.
            shut += sign.commitment(g, 1, co.m[1].sd)[0] != co.m[1].cm
            continue
        sig = co.finish({i: signers[i].sign(b) for i, b in asks.items()})
        good += bool(sig) and verifies(g.pk, b"message", sig)
        answered += sum(all(k in m.z for m in co.m.values()) for k in co.live)
    return f"{good} of {count} ({answered}, {shut})"


print("\nRime, 3 of 3: party 3 cancels the image of party 2, and party 1 is sound. Sessions that sign (attempts that all three answered, sessions in which the pad of party 1 stayed shut).")
print("at place 2 | no locks | bound sessions")
for second, words in [("stand-in", "a stand-in with the piece zero"), ("party", "party 2 itself"),
                      ("given the pair key", "control: the stand-in, given the pair key of 1 and 2"), ("not cut", "control: party 2 itself, with no image cancelled")]:
    print(words, "|", rime_sessions(False, second), "|", rime_sessions(True, second))


def capped_play(base, hit, cancel, how, count):
    """3 of 3 on row 255, party 3 corrupt. The coordinator plays each hit party with the key part zero."""
    r = play(base, {3}, hit, cancel, how)
    keys = {i: cap.Recover(base.seeds[i], base.description, r.data) for i in (1, 2)}
    g, x = keys[1].g, r.parties[3].x
    keys |= {i: Record(g=g, i=i, kappa=fresh(f"own/{i}"), x=0 * x) for i in hit} | {3: Record(g=g, i=3, kappa=fresh("own/3"), x=x)}
    parties, good = [cap.Party(keys[i]) for i in (1, 2, 3)], 0
    for s in range(count):
        sig = cap.session(parties, fresh(f"session/{s}", 32), [fresh(f"commit/{s}/{i}", 48) for i in keys], b"", b"message")
        good += bool(sig) and verifies(g.pk, b"message", sig)
    return f"{good} of {count}", "yes" if signs_alone(g.rho, g.t1, g.pk, x[:1280] >> 10) else "no"


base = ahead(lambda keys: cap.describe(255, b"copies", keys), 3, CappedParty, CappedCoordinator)
print("\nRime under two counts, 3 of 3 on the trial row 255, party 3 corrupt. Both honest parties certify and recover.")
same = base.honest == cap.KeyGen(base.description, base.seeds, base.coins)
print("the honest run gives the bytes of the reference:", same)
assert same
print("hit runs | twin | party 3 cancels | sessions that sign with no step of a hit party | party 3 signs alone")
for hit, how, cancel in [({1}, "copy", True), ({2}, "copy", True), ({1}, "copy", False), ({1, 2}, "copy", True),
                         ({1}, "same bytes", True), ({1, 2}, "same bytes", True), ({1}, "new bytes", True)]:
    print(show(hit), "|", how + " (control)" * (how == "new bytes"), "|", "yes" if cancel else "no (control)", "|", " | ".join(capped_play(base, hit, cancel, how, 4)))
