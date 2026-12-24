"""Graupel with a reverse lock (the second lock of ideas/test-hidden/graupel-cheaters.md): one noise under both locks gives the lock secret g4.

Run: python3 attacks-graupel-reverse-lock.py   (about a minute)
Parties: those of _graupel.py at full size, 2 of 3, party 2 corrupt. In R3 each party also sends its share of a second lock,
with b' in place of 1 - b', on the same secrets and matrices, under a pad and a string of its own, which unmasks nothing here.
Rule: the second lock has noise of its own. Without it the two messages of party 1 differ, on the coordinates of party 2,
by its share of B4 g4 / P under rounding alone. Party 2 adds its own share, and 64 equations modulo 769 follow from each attempt.
The last control shows that this elimination fails under the rule.
"""
from _graupel import *

deal = Deal(2, 3, "reverse lock")


class Reverse(Build):
    name = "reverse"

    def products(self, loaded, B, k, cv, hv, v):
        def make():
            R, (cts, halves) = loaded.ring, EXACT.products(loaded, B, k, cv, hv, v)
            flipped = add(constant(R, P**3), tuple(-h % MODS for h in loaded.ev.ct_b(B, k, v)))
            last = R.switch(4, R.digits(flipped), loaded.rows["lock"])
            return cts[:4] + [last], halves[:4] + [Hash("ciphertext-half", pack_q(R.co(last[1])))]
        return loaded.products.get_or((self.name, hv, v), make)


class Chained(Party):
    @staticmethod
    def rules():
        return {**RULES, "own noise": "the reverse lock has noise of its own"}

    def both(self, j, v):
        """The shares of both locks mod Q, and their inputs."""
        first = self.lock_value(j, v)
        self.build = Reverse()
        second = self.lock_value(j, v)
        self.build = EXACT
        return first, second

    def R3(self, values):
        s, out = self.b["ses"], b""
        view3 = Hash("view-values", s["view2"], bytes(s["live"]), values)
        for j, v in zip(s["live"], (int.from_bytes(x, "little") for x in split(values, 5))):
            (_, src), (value, own) = self.both(j, v)
            noise = self.draw("lock", j, view3, src) if "own noise" in self.drop else self.draw("reverse", j, view3, own)
            string = encode(self.b["place"], 2, self.draw("reverse string", j, view3, own).read(32))
            out += pack((noisy(noise, "lock", value) + string + self.pad("pad-reverse", view3, j, own, LOCK_MOD, 128)) % LOCK_MOD, LOCK_MOD)
        return super().R3(values), split(out, 176)


def secret(drop):
    """g4 from 21 attempts, or None."""
    parties, co, rows, right = {i: deal.party(i, kind=Chained, drop=drop) for i in (1, 2)}, Coordinator(deal.group), [], []
    prepare(co, parties, 3)
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(21), b"", b"m"), b"", b"m"))))
    cheater, view3 = parties[2], Hash("view-values", co.view2, bytes(v), co.values(v))
    mine = {j: cheater.both(j, v[j]) for j in v}
    pads = {j: [cheater.pad(label, view3, j, x[1], LOCK_MOD, 128) for label, x in zip(("pad-lock", "pad-reverse"), mine[j])] for j in v}
    sent = each(parties, "R3", co.values(v))
    for n, j in enumerate(v):
        lock = co.sums(j, {i: sent[i][0] for i in sent})[0]
        passed = np.abs(centred(lock, 128)).max() < 48  # the first lock is open
        gap = (co.parts(j, sent[1][0])[0] + pads[j][0] - unpack(sent[1][1][n], LOCK_MOD, 128) - pads[j][1]
               + ((mine[j][0][0] - mine[j][1][0]) % Q * 2**31 // Q).astype(np.float64) / 2**20)
        rows.append(lock_rows(EXACT.matrices(co.bid, j, co.picked[j][2], v[j], 2)[4], 60, 128)[64:] * (-1 if passed else 1))
        right.append(np.rint(gap[64:] % LOCK_MOD * P / LOCK_MOD).astype(np.int64))
    rank, agree, g = solve(np.vstack(rows), np.concatenate(right), P)
    return centred(g, P) if rank == 960 and agree else None


def later(g):
    """With g4 the coordinator alone reads rejected responses of honest signers under all rules of the base form."""
    parties, co = {i: deal.party(i, source=Source(f"later {i}")) for i in (1, 3)}, Coordinator(deal.group)
    prepare(co, parties, 2)
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "R1", co.request(range(14), b"", b"m"), b"", b"m"))))
    true, sent, read = truth(deal, co, parties, v), each(parties, "R3", co.values(v)), []
    for j in (j for j in v if not true[j][1]):
        lock, z = co.sums(j, sent)
        term = lock_rows(EXACT.matrices(co.bid, j, co.picked[j][2], v[j], 2)[4], 60, 128) @ g % P * LOCK_MOD // P
        read.append((co.unmask(j, z, decode(lock - term, 2)) == true[j][0]).all())
    return sum(read), len(read)


g = secret(["own noise"])
report("play", "one noise under both locks: 21 attempts give all 960 values of g4", g is not None and (g == deal.secret["g"][4]).all())
count, total = later(g)
report("play", f"with this g4, {count} of {total} later rejected responses are read", count == total > 0)
count, total = later(np.roll(g, 1))
report("control", f"with another secret, {count} of {total} are read", count)
report("control", "noise of its own: the equations agree on a secret", secret([]) is not None)
