#!/usr/bin/env python3
"""Runs of key generation in Rime that are ended, spent or split, and seeds that leak or can be guessed.
Run: python3 attacks-rime-runs.py      (it imports code/rime/reference; about two minutes on four cores)

Honest parties run the reference of suite 1 behind a host that keeps the count of runs, as section 10 of the
specification asks. Each rule of the host has a name and is dropped alone. The adversary is the coordinator, the network
or a stranger, and reads messages only, apart from the seeds that a play names. It has a key if it signs alone under it
for the verifier of the package cryptography."""
import copy
from multiprocessing import Pool

from _rime_play import *


class Host:
    """It counts runs. Rules: cap (it refuses at the cap), early (the count rises before the entry of round 2 leaves, and
    else one round later), carried (a new description for the same use keeps the count) and known (a run starts
    for a listed requester alone, which stands for an authenticated transport)."""

    def __init__(self, name, cap, drop=()): self.name, self.cap, self.drop, self.count, self.draws = name, cap, drop, 0, 0

    def set_up(self, use):
        """A seed serves one description, so a new description takes a new seed."""
        self.seed = fresh(f"{self.name}/seed/{use}")
        self.count *= "carried" not in self.drop
        return keygen.identity(self.seed)[0]

    def start(self, requester, description):
        core.require(requester == "operator" or "known" in self.drop, "unknown requester")
        self.draws += 1
        self.run = keygen.Party(self.seed, description, fresh(f"{self.name}/run/{self.draws}"))
        return self.run.message()

    def reply(self, b):
        counted = self.run.k == (2 if "early" in self.drop else 1)
        message = self.run.step(b)
        if counted:
            core.require(self.count < self.cap or "cap" in self.drop, "the cap on runs")
            self.count += 1
        return message


def group(name, T, N, cap, drop=(), byte=1):
    hosts = {i: Host(f"{name}/{i}", cap, drop) for i in range(1, N + 1)}
    return hosts, describe(hosts, suites.params(suites.suite_of(byte), T, N), 0)


def describe(hosts, P, use): return keygen.describe(P, b"runs", [h.set_up(use) for h in hosts.values()])


def one_run(hosts, description, rounds=4, wanted=lambda pk: True, matrix=lambda rho: True):
    """Gives recovery data, or None if the run is ended. The network passes this many replies. The coordinator reads the
    seed of the matrix from the entries of round 2 and the key from those of round 4, before it replies."""
    co, messages = keygen.Coordinator(description), {i: h.start("operator", description) for i, h in hosts.items()}
    for k in range(1, 5):
        replies = co.replies(messages)
        if k > rounds or k == 2 and not matrix(co.rho) or k == 4 and not wanted(keygen.group(co.d, co.views[4], co.public).pk):
            return None
        messages = {i: hosts[i].reply(b) for i, b in replies.items()}
    return co.recovery_data(messages)


def until(hosts, description, starts, **how):
    """Runs until one gives a key. Gives the data, the number of runs and the reasons for refusals."""
    refused = set()
    for n in range(1, starts + 1):
        try:
            if data := one_run(hosts, description, **how):
                return data, n, refused
        except Abort as e:
            refused.add((str(e), e.party))
    return None, starts, refused


def zeros(pk, bits): return core.num(fips.shake256(pk).read(2)) % 2**bits == 0


def choose(job):
    """The coordinator ends each run unless the hash of the key begins with this many zero bits."""
    bits, n = job
    hosts, description = group(f"choose/{bits}/{n}", 2, 2, 4, ["cap"])
    data, runs, _ = until(hosts, description, 10**4, wanted=lambda pk: zeros(pk, bits))
    assert zeros(keygen.check(data).pk, bits) and all(keygen.recover(h.seed, description, data) for h in hosts.values())
    return runs


def renewed(job):
    """A cap of four runs and 64 starts, with a new description after each four."""
    drop, on, n = job
    hosts, description = group(f"renew/{n}", 2, 2, 4, drop)
    for use in range(1, 17):
        if until(hosts, description, 4, **{on: lambda x: zeros(x, 4)})[0]:
            return True
        description = describe(hosts, keygen.read_description(description).P, use)
    return False


def stranger(drop):
    """A stranger starts runs at party 1, and makes up the first entry of party 2. An honest run follows."""
    hosts, description = group("stranger", 2, 2, 4, drop)
    for n in range(4):
        try:
            hosts[1].reply(hosts[1].start("stranger", description) + fresh(f"made up/{n}", 96))
        except Abort:
            pass
    return hosts[1].count, bool(until(hosts, description, 3)[0])


def plant(co, messages, opened, s):
    """The entry of dealer 1 in round 3, changed under its pad so that t = A s1 + s2, or None if an image stays shut."""
    P, images, place, pad = co.P, {}, {}, {}
    for j in (1, 2):
        place[j] = slice(64 * (3 - j) + keygen.ids_size(P, j), keygen.entry_size(P, 3, j))
        locks = [opened[2][48:]] * (P.bound and j == 1)      # Party 2 has sent its lock for dealer 1, and party 3 has sent none.
        pad[j] = co.image_pad(j, xor(opened[j][:48], *locks), place[j].stop - place[j].start)
        clear = xor(messages[j][place[j]], pad[j])
        if clear[:64] != bytes(64):
            return None
        images.update(zip(core.dealt(P, j), (core.unpack(x, 23) for x in split(clear[64:], 4416))))
    images[3,] = (core.image(P, co.rho, s) - images[1,] - images[2,]) % q
    hidden = xor(bytes(64) + b"".join(core.pack_mod_q(images[U] % q) for U in core.dealt(P, 1)), pad[1])
    return messages[1][:place[1].start] + hidden + messages[1][place[1].stop:]


def split_view(byte):
    """2 of 3, nobody corrupt. Parties 1 and 2 take reply 3 first and send their openings. For party 3 the coordinator then
    changes the image of the piece that 3 does not hold, so that the key is its own. If locks keep the images shut, it can
    still add one string to the opening of dealer 1 and to the lock of party 2 in reply 4, which changes the view alone."""
    hosts, description = group("split", 2, 3, 4, byte=byte)
    co, messages = keygen.Coordinator(description), {i: h.start("operator", description) for i, h in hosts.items()}
    for _ in range(2):
        messages = {i: hosts[i].reply(b) for i, b in co.replies(messages).items()}
    side, s = copy.deepcopy(co), core.unpack(fresh("the coordinator's key", 1056), 3) - 4
    opened = {i: hosts[i].reply(b) for i, b in co.replies(messages).items() if i != 3}
    planted, x = plant(co, messages, opened, s), fresh("a string", 48)
    opened[3] = hosts[3].reply(side.replies(messages | {1: planted or messages[1]})[3])
    shown = opened if planted else opened | {1: xor(opened[1], x), 2: opened[2][:48] + xor(opened[2][48:], x)}
    certified = hosts[3].reply(side.replies(shown)[3])
    others = {i: hosts[i].reply(b) for i, b in co.replies(opened).items() if i != 3}      # 1 and 2 certify the view that they saw
    g, true = (keygen.group(x.d, x.views[4], x.public) for x in (side, co))
    valid = keygen.identity_verifies(g.d.keys[3], b"certify", keygen.certified(g, 3, certified[:-keygen.SIG]), certified[-keygen.SIG:])
    checks = []
    for x in (side, co):
        try:
            checks.append(bool(x.recovery_data(others | {3: certified})))
        except Abort:
            checks.append(False)
    return valid and g.gid != true.gid, signs_alone(g, s[:1280]), any(checks)


def forges(description, data, seeds):
    """Whoever holds these seeds opens their boxes in the public data, adds the pieces and tries to sign."""
    held = {U: s for seed in seeds for U, s in keygen.recover(seed, description, data).pieces.items()}
    g = keygen.check(data)
    return len(held), len(g.images), signs_alone(g, sum(held.values())[:1280])


def weak(bits, n):
    """A key at 2 of 3 on seeds with this many random bits."""
    P = suites.params(suites.suite_of(1), 2, 3)
    hosts = {i: Host(f"weak/{bits}/{n}/{i}", 9) for i in (1, 2, 3)}
    for h in hosts.values():
        h.seed = le(core.num(fresh(h.name)) % 2**bits, 32)
    description = keygen.describe(P, b"weak", [keygen.identity(h.seed)[0] for h in hosts.values()])
    return description, until(hosts, description, 9)[0]


def search(job):
    """Guesses of the seeds of parties 1 and 2 among the first 2^space values, tested on public data alone."""
    bits, space, by, n = job
    description, data = weak(bits, n)
    g, found, guesses = keygen.check(data), [], 0
    for i in (1, 2):
        for x in range(2**space):
            seed, guesses = le(x, 32), guesses + 1
            if by == "key":      # An identity key begins with the seed of its matrix, as FIPS 204 derives it.
                hit = fips.shake256(core.HK(b"identity", [seed], 32) + bytes([8, 7])).read(32) == g.d.keys[i][:32]
            else:
                box = g.boxes[i]
                hit = core.HK(b"mac", [seed, g.gid, le(i, 2), xor(box[:-64], core.HK(b"box", [seed, box[-64:]], len(box) - 64))]) == box[-64:]
            if hit:
                found.append(seed)
                break
    return guesses / 2, len(found) == 2 and forges(description, data, found)[2]


if __name__ == "__main__":
    pool = Pool(4)
    print("The coordinator ends runs after it has seen the key, at 2 of 2 with no cap. All parties certify the last key and recover.")
    print("chosen bits b | plays | mean runs | 2^b | share of plays within 4 runs | 1 - (1 - 2^-b)^4")
    for bits, plays in ((2, 40), (4, 24), (6, 8)):
        runs = np.array(pool.map(choose, [(bits, n) for n in range(plays)], 1))
        print(bits, "|", plays, "|", f"{runs.mean():.1f} | {2**bits} | {(runs <= 4).mean():.2f} | {1 - (1 - 2.0**-bits)**4:.2f}")
        assert 0.5 < runs.mean() / 2**bits < 2
    print("\nA cap of four runs, 64 starts with a new description after each four, and four chosen bits. Twelve plays a cell.")
    print(f"12 times the chance within 64 runs is {12 * (1 - (15 / 16)**64):.1f}, and within four runs {12 * (1 - (15 / 16)**4):.1f}.")
    print("rule | the bits are chosen on | plays that end on such a key: rule dropped | control, all rules")
    for rule, on, words in (("carried", "wanted", "the key"), ("early", "matrix", "the seed of the matrix")):
        got = [sum(pool.map(renewed, [(drop, on, n) for n in range(12)], 1)) for drop in ([rule], [])]
        print(rule, "|", words, "|", got[0], "|", got[1])
        assert got[0] >= 10 and got[1] <= 6

    print("\nThe cap of four runs is spent, at 2 of 2")
    for rounds, words in ((1, "the network ends each run after round 2"), (4, "control, a quiet network")):
        hosts, description = group("spend", 2, 2, 4)
        first = until(hosts, description, 4, rounds=rounds)
        later = first[0] or until(hosts, description, 3)[0]
        again = later or until(hosts, describe(hosts, keygen.read_description(description).P, 1), 3)
        print(f"{words}: count {hosts[1].count}, refusals in these runs {sorted(first[2])}, a key: {bool(first[0])}",
              "" if first[0] else f", in later quiet runs: {bool(later)}, on a new description: {bool(again[0])} {sorted(again[2])}", sep="")
        assert bool(later) == (rounds == 4) and not first[2] and (later or not again[0])
    for drop in (["known"], []):
        count, key = stranger(drop)
        print(f"a stranger starts four runs at party 1, {'with no test of the requester' if drop else 'control, requesters are known'}: count {count}, a key afterwards: {key}")
        assert key != bool(drop)

    print("\nParty 3 is shown another view of rounds 3 and 4, at 2 of 3 with nobody corrupt")
    print("form | it certifies a gid that the others never saw | the coordinator signs alone under the key of this gid | control: Check, which asks for all three certifications, accepts")
    for byte, words in ((1, "suite 1"), (129, "with the locks of bound sessions")):
        row = split_view(byte)
        print(words, "|", " | ".join(map(str, row)))
        assert row == (True, byte == 1, False)

    print("\nSeeds that are read, beside the public data of two runs on one description. A seed never changes, so the time of a read plays no part.")
    for T, N in ((2, 2), (2, 3), (3, 5)):
        keys = [born(1, T, N, run=r) for r in (0, 1)]
        assert keys[0].g.pk != keys[1].g.pk
        for count in (T, T - 1):
            got = [forges(k.description, k.data, [keys[0].seeds[i + 1] for i in range(count)]) for k in keys]
            print(f"{T} of {N}, {count} seed{'s' * (count > 1)}{' (control, and all that is left once N - T + 1 seeds are lost)' * (count < T)}:",
                  "; ".join("%d of %d pieces, signs: %s" % x for x in got))
            assert all(x[2] == (count == T) == (x[0] == x[1]) for x in got)

    print("\nSeeds with few random bits, at 2 of 3. Eight plays a line.")
    print("random bits h | values searched | tested on | mean guesses for a seed | 2^(h - 1) | plays that end in a forgery")
    for bits, space, by in ((12, 12, "key"), (12, 12, "box"), (16, 16, "key"), (16, 16, "box"), (256, 14, "key"), (256, 14, "box")):
        out = pool.map(search, [(bits, space, by, n) for n in range(8)], 1)
        mean, won = np.mean([x for x, _ in out]), sum(y for _, y in out)
        print(f"{bits}{' (control)' * (bits > space)} | 2^{space} | {'the identity key' if by == 'key' else 'the box'} | {mean:.0f} | {2**(bits - 1) if bits == space else 'far more'} | {won} of 8")
        assert won == (8 if bits == space else 0) and (bits > space or 0.6 < mean / 2**(bits - 1) < 1.4)
