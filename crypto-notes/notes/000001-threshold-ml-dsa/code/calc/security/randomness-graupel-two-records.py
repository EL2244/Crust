"""Graupel: two stored shares under one handle and one coin key give the key, after a resharing, beside a good party.

Run: python3 randomness-graupel-two-records.py   (about four minutes)
Parties: those of _graupel_reshare.py and _graupel.py at full size. Two honest dealers move a key to 3 of 4. New parties
1 and 2 are corrupt, party 4 is good and runs each step once, and party 3 is copied with its disk before step 4. All
four then run one session of twelve attempts on one approved message.
Rule: the coin key hashes the stored record. The play drops it, so that the coin key depends on the handle alone.
Move: the copy is resumed on a shifted point, with blinds moved so that its list stays, and stores the shifted share.
With the string of the recorded batch and the recorded replies it sends R3 again, under the same pads and noise. Its
share of z then shows, value by value, whether Noisy has stepped. Bisection on the shift finds the step for all
15,360 values at once. The step gives the nonce, then the exact share value behind it, and these give the opening key.
The read-out is that of the stand-in of _graupel.py, which takes coefficients of the phase with no weights.
"""
from _graupel_reshare import *
from _graupel_reshare import _invert

deal = Deal(2, 3, "records")
R, n, loaded, S, J, MESSAGE = deal.ring, deal.ring.n, deal.loaded, [1, 2, 3, 4], list(range(12)), b"approved"
LAMBDA, STEP = lagrange(3, S), q << 43


class World:
    def __init__(self, drop):
        self.relay, olds, news = Move(deal, 3, 4, "records").start([1, 2], 0, drop)
        self.replies = greet(self.relay, olds, news)
        self.copy = news[2].clone()
        self.fresh = b"".join(p.step4(r) for p, r in zip(news, self.replies))
        self.tags = self.relay.after5([p.step5(self.fresh) for p in news])
        lists = [p.step6(r) for p, r in zip(news, self.tags)]
        self.lists, records = b"".join(lists), store(self.relay, news, lists)
        self.corrupt, self.weights = records[:2], weights_of(self.relay.rid, self.fresh, n)
        co = self.co = Coordinator(records[0]["group"])
        self.approvals = Application()
        self.approvals.approve(co.g["kid"], S, b"", MESSAGE)
        parties = {r["i"]: self.signer(r, f"batch {r['i']}") for r in records}
        self.task = co.task(2, S)
        self.cms = co.relay(each(parties, "P1", self.task))
        self.ops = co.relay(each(parties, "P2", self.cms))
        each(parties, "End", co.after_P3(each(parties, "P3", self.ops)))
        self.request = co.request(J, b"", MESSAGE)
        self.openers = co.after_R1(each(parties, "R1", self.request, b"", MESSAGE))
        self.values = co.values(co.after_R2(each(parties, "R2", self.openers)))
        self.base = self.z(each(parties, "R3", self.values)[3])
        self.read = [(B["x"][c // 60], c % 60) for j in J for B in [parties[1].b["block"][j // 7]] for c in range(j % 7 * 11, j % 7 * 11 + 5)]
        self.nonces = np.concatenate([parties[1].b["block"][j // 7]["attempts"][j % 7]["x"][:5].ravel() for j in J])  # for the judge

    def signer(self, record, label):
        return Party(record, loaded, source=Source(label), application=self.approvals)

    def z(self, message):
        return np.concatenate([self.co.parts(j, message)[1] for j in J])

    def resume(self, shift, string):
        """The copy stores its share plus shift and answers the recorded batch. Gives its shares of z."""
        p = self.copy.clone()
        p.step4(self.relay.shifted(self.replies[2], np.hstack([shift, -weighed(loaded, self.weights, shift, first=False) % M6])))
        p.step5(self.fresh), p.step6(self.tags[2]), p.step7(self.lists)
        signer = self.signer(p.record, string)
        own = signer.P1(self.task)
        try:
            signer.P2(self.cms)
        except Refuse as stop:
            raise Refuse(f"{stop}, and on a list with its new commitment at {self.new_list(p.record, string, own)}")
        signer.P3(self.ops), signer.End(self.co.reply), signer.R1(self.request, b"", MESSAGE), signer.R2(self.openers)
        return self.z(signer.R3(self.values))

    def new_list(self, record, string, own):
        """The coordinator lists the new commitment and makes up the entries of the others. The gate keeps the opener shut."""
        signer = self.signer(record, string)
        signer.P1(self.task)
        opener = signer.P2(self.cms[:128] + own + self.cms[192:])
        sent = signer.P3(self.ops[:96] + opener + self.ops[144:])
        made = lambda i: b"".join(G("commit-w", sent[:64], j, i, bytes(48)).read(64) for j in range(14))
        signer.End(made(1) + made(2) + sent[64:64 + 64 * 14] + made(4) + sent[64 + 64 * 14:])
        masked = signer.R1(sent[:64] + bytes(J), b"", MESSAGE)
        try:
            signer.R2(bytes(96 * len(J)) + masked[:48 * len(J)] + bytes(48 * len(J)))
        except Refuse as stop:
            return stop
        sys.exit("unexpected results: the copy answers R2 on a new list")

    def maps(self):
        """For each prime and root of X^256 + 1, the inverse of the map from a share to the 60 polynomials that are read."""
        out = np.empty((6, 256, 60, 60), dtype=np.int64)
        for k in CHAIN:
            p, _, _, m7, m7i, m11, m11i = R.at[k]
            back = np.kron(m7i, m11i) % p
            rows = np.array([back[c][:, None] * ct[1][k] % p for ct, c in self.read])  # on the evaluation form
            for t in range(256):
                work = np.hstack([rows[:, :, t], np.zeros((60, 60), dtype=np.int64)])
                order = _invert(work, p)
                out[k, t][:, order] = work[:, 60:]
        return out

    def back(self, maps, values):
        """The element, in evaluation form, whose products with the halves read as these residues (6, n)."""
        at = np.array([R.ntt_rows(values[k].reshape(60, 256), k) for k in CHAIN]).transpose(0, 2, 1)
        high, low = ((maps * part[:, :, None, :]).sum(axis=3) % MODS for part in (at >> 14, at & 16383))
        return ((high * 16384 + low) % MODS).transpose(0, 2, 1)

    def play(self, steps, string="batch 3"):
        maps, lo, hi = self.maps(), np.zeros(n, dtype=object), np.full(n, Q // q + 2, dtype=object)
        row, unit = loaded.rows["signing-key"][0][1], scalar(pow(LAMBDA, -1, Q))
        challenge = [R.mul(R.poly(self.co.picked[j][3]), row) for j in J]
        for _ in range(steps):
            mid = (lo + hi) // 2
            moved = self.back(maps, rns(mid))
            on_key = np.concatenate([crt(R.co(R.mul(c, moved))[:, :5]) * Z_MOD // Q for c in challenge]).astype(np.int64)
            up = centred(self.resume(R.co(moved).reshape(6, n) * unit % M6, string) - self.base - on_key, Z_MOD) > 128
            lo, hi = np.where(up, lo, mid), np.where(up, mid, hi)
        # The share value is X = factor (phase - ct0) + known, and (X + hi) STEP lies just above a multiple of Q.
        part = sum(read_q(r["share"], n) * scalar(LAMBDA * weight_at([0, 1, 2], 3, r["i"])) % M6 for r in self.corrupt) % M6
        part = R.ev(part.reshape(6, 60, 256))
        cts = {id(ct): (R.co(ct[0]), R.co(R.mul(ct[1], part))) for ct, _ in self.read}
        first, known = (crt(np.stack([cts[id(ct)][h][:, c] for ct, c in self.read], axis=1)) for h in (0, 1))
        factor = LAMBDA * weight_at([0, 1, 2], 3, 0) % Q  # 4 for these numbers
        # The phase is Q m / P^4 plus a small error, for m = K1 x. So m follows, then X nearly, then the multiple, then X.
        top = -(known - factor * first + hi) * STEP % Q
        m = (2 * top * P4 + Q) // (2 * Q) * pow(factor * STEP, -1, P4) % P4
        near = (factor * ((2 * Q * m + P4) // (2 * P4) - first) + known) % Q
        exact = -(-((2 * (near + hi) * STEP + Q) // (2 * Q)) * Q // STEP) - hi
        ok = centred(R.co(self.back(maps, rns((exact - known) * pow(factor, -1, Q) % Q)))[0], QS[0])
        nonce = centred(m * pow(params.TUNED["K1"], -1, P4) % P4, P4)
        return int((nonce == self.nonces).sum()), (ok == deal.secret["ok"]).all() and forges(deal.pk, s1_from_ok(loaded, ok))


world = World(["record"])
for kind, steps in (("play", 144), ("control", 60)):
    right, key = world.play(steps)
    report(kind, f"the coin key on the handle alone, {steps} resumptions: {right} of {n} values of the nonces; ok and a forgery", key)
for text, world, string in (("the same, with a new string", world, "another batch"), ("all rules, the old string", World([]), "batch 3")):
    try:
        report("control", text, world.play(1, string)[1])
    except Refuse as stop:
        report("control", f"{text}: stopped at {stop}", False)
