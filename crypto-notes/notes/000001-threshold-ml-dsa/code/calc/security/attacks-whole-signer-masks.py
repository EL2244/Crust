"""The signer in three stages under encryption: which masks and checks must read the claim.

Run: python3 attacks-whole-signer-masks.py
Models: the three stages of ideas/test-hidden/obstacles.md (signing under encryption) in the clear, for a stock ML-DSA-65
key and a batch of sixteen attempts, with the three range tests in last_stage below. The message fixes y and e. Stage 1
opens W = A y - e. Stage 2 takes any claim W' and opens the high bits of W' + h, where h is e with three low bits
cleared, plus r2 * psi for nine hashed forms psi of W - W'. Stage 3 takes any claim (W', w1'), hashes w1' to c, and opens
z + r * psi + r' F, where psi holds nine hashed forms of (W - W', w1 - w1') and F counts failed tests. The product * is
that of F_q[T]/(T^16 - 10) across the attempts. Masks and forms are keyed on message, stage and claim. Encryption,
threshold decryption and the PRFs are ideal.
The adversary sees the three stages on true claims, takes an attempt that passed, and then asks on false claims.
"check": the term r * psi is left out. A false w1 brings a second challenge to the nonce, and z - z' = (c - c') s1.
"r and r' on the claim": both masks are fixed for the batch. One claim with a changed low bit of W keeps c and F, so
the difference of two outputs is r * psi, and a division in the field gives r. A false w1 then does the rest.
"r on the claim": r alone is fixed. Nine claims that are false on another attempt show the linear map from psi to the
mask on the attempt that passed.
"forms on the claim": the forms are fixed for the batch. Nine entries of W' on another attempt make psi zero.
"check at stage 2": the term r2 * psi is left out. Bisection on W' finds h. Then A z - W - h - c t1 2^13 is
c (t0 - s2) plus three low bits, least squares over a few signatures gives A s1, and this gives s1.
Controls: each move under all rules, and the first three moves with r' alone fixed, which do not work.
"""
import hashlib

import numpy as np

from _mldsa65 import *

BATCH, CELL = 16, 2 * GAMMA2
assert pow(10, (Q - 1) // 2, Q) == Q - 1  # so T^16 - 10 is irreducible


def stream(*parts):
    return np.random.default_rng(list(hashlib.sha256(b"|".join(parts)).digest()))


def name(claim):
    return b"stage %d" % (len(claim) + 1) + b"".join(x.tobytes() for x in claim)


def rows_of(message, claim, dropped):
    return stream(b"forms", message, b"" if "forms on the claim" in dropped else name(claim)).integers(0, Q, (9, len(claim) * BATCH * K * N))


def forms(message, claim, truth, dropped):
    """psi, a public value once the true openings are known."""
    gap = np.concatenate([(a - b).reshape(-1) for a, b in zip(truth, claim)]) % Q
    return np.pad((rows_of(message, claim, dropped) * gap % Q).sum(1) % Q, (0, 7))


def matrix(psi):
    """The product by psi in the field, on rows of sixteen values."""
    return np.array([np.concatenate([10 * psi[16 - i:] % Q, psi[:16 - i]]) for i in range(16)])


def apply_rows(rows, m):
    return (rows[:, :, None] * m[None] % Q).sum(1) % Q


class Validators:
    def __init__(self, seed, dropped):
        rng = np.random.default_rng(seed)
        self.key, self.seed, self.mask_key, self.dropped = Key(rng), rng.bytes(32), rng.bytes(32), dropped

    def draws(self, message):
        rng = stream(b"nonce", self.seed, message)
        return rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (BATCH, L, N)), rng.integers(0, 1 << 22, (BATCH, K, N))

    def mask(self, label, message, claim, size):
        fixed = {label.decode() + " on the claim", "r and r' on the claim"} & set(self.dropped) and label != b"r2"
        return stream(label, self.mask_key, message, b"" if fixed else name(claim)).integers(0, Q, (size, BATCH))

    def first_stage(self, message):
        y, e = self.draws(message)
        return (apply(self.key.A, y) - e) % Q

    def second_stage(self, message, claimed):
        out = ((claimed + (self.draws(message)[1] & ~7) + GAMMA2 - 1) // CELL % 16).reshape(BATCH, -1).T
        if "check at stage 2" not in self.dropped:
            psi = forms(message, [claimed], [self.first_stage(message)], self.dropped)
            out = out + apply_rows(self.mask(b"r2", message, [claimed], K * N), matrix(psi))
        return (out % Q).T.reshape(BATCH, K, N)

    def true_stages(self, message):
        w = self.first_stage(message)
        return w, self.second_stage(message, w)

    def last_stage(self, message, claim):
        (y, e), mu = self.draws(message), message_hash(self.key.pk, message)
        z, failed = [], []
        for a in range(BATCH):
            c = challenge(mu, claim[1][a])[1]
            z.append(y[a] + zmul(c, self.key.s1))
            e2 = e[a] - zmul(c, self.key.s2)
            cell = (((claim[0][a] + GAMMA2 - 1) & ~7) + (e2 & ~7)) % CELL
            failed.append((np.abs(z[a]) >= GAMMA1 - 200).sum() + ((e2 < 200) | (e2 >= (1 << 22) - 200)).sum() + ((cell < 208) | (cell >= CELL - 216)).sum())
        out = np.array(z).reshape(BATCH, -1).T + self.mask(b"r'", message, claim, L * N) * np.array(failed)
        if "check" not in self.dropped:
            psi = forms(message, claim, self.true_stages(message), self.dropped)
            out = out + apply_rows(self.mask(b"r", message, claim, L * N), matrix(psi))
        return out % Q


def signed_batches(group):
    """Runs on true claims. Gives each batch that signs, with the attempts that passed."""
    pk = group.key.pk
    A, t1 = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N)
    for n in range(99):
        message = b"approved %d" % n
        truth = group.true_stages(message)
        out = group.last_stage(message, truth)
        passed = [a for a in range(BATCH) if np.abs(centre(out[:, a])).max() < GAMMA1]
        sigs = [finish(A, t1, truth[1][a], *challenge(message_hash(pk, message), truth[1][a]), centre(out[:, a]).reshape(L, N)) for a in passed]
        if any(sig is not None and verify(pk, message, sig) for sig in sigs):
            yield message, truth, out, passed


def judge(group, s1):
    return bool((s1 == group.key.s1).all()) and forges(group.key.pk, s1, np.random.default_rng(0))


def second_challenge(seed, move, dropped):
    group = Validators(seed, dropped)
    message, truth, out, passed = next(signed_batches(group))
    a, asked, mu = passed[0], 0, message_hash(group.key.pk, message)
    other, z, c = (a + 1) % BATCH, centre(out[:, a]).reshape(L, N), challenge(mu, truth[1][a])[1]

    def ask(part, attempt, place, step):
        claim = [x.copy() for x in truth]
        claim[part][attempt, 0, place] = step(claim[part][attempt, 0, place])
        if move == "cancel":  # nine entries of W' on another attempt, under the forms of the true claim
            rows, at = rows_of(message, truth, dropped), other * K * N
            gap = np.concatenate([(x - y).reshape(-1) for x, y in zip(truth, claim)]) % Q
            claim[0][other, 0, :9] = (truth[0][other, 0, :9] + solve(rows[:, at:at + 9], (rows * gap % Q).sum(1) % Q)[0]) % Q
        return claim, forms(message, claim, truth, dropped), group.last_stage(message, claim)

    unmask = lambda psi: 0
    if move == "divide":
        place = int(np.flatnonzero((truth[0][a, 0] + GAMMA2 - 1) % 8 == 0)[0])
        _, psi, seen = ask(0, a, place, lambda w: w + 1)
        back = np.array([solve(matrix(psi).T, unit)[0] for unit in np.eye(16, dtype=np.int64)])
        r, asked = apply_rows((seen - out) % Q, back), 1
        unmask = lambda psi: apply_rows(r, matrix(psi))[:, a]
    if move == "span":
        tried = [ask(1, other, place, lambda h: (h + 1) % 16) for place in range(9)]
        basis, images, asked = np.array([t[1][:9] for t in tried]), np.array([(t[2] - out)[:, a] % Q for t in tried]), 9
        unmask = lambda psi: (solve(basis.T, psi[:9])[0][:, None] * images % Q).sum(0)
    for place in range(20):
        claim, psi, seen = ask(1, a, place, lambda h: (h + 1) % 16)
        asked += 1
        s1 = divide(z - (seen[:, a] - unmask(psi)).reshape(L, N), c - challenge(mu, claim[1][a])[1])
        if np.abs(s1).max() <= ETA:
            break
    return judge(group, s1), f"{asked} false claims"


def bisection(seed, move, dropped):
    group = Validators(seed, dropped)
    pk = group.key.pk
    A, t1, twist = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), np.exp(1j * np.pi * np.arange(N) / N)
    top, bottom, asked = 0, 0, 0
    for messages, (message, truth, out, passed) in enumerate(signed_batches(group), 1):
        base = group.second_stage(message, 0 * truth[0])
        low, high, asked = 0 * base, 0 * base + CELL, asked + 1  # the least W' that moves the high bits lies in (low, high]
        while (high - low > 1).any():
            middle = (low + high) // 2
            moved, asked = group.second_stage(message, middle) != base, asked + 1
            low, high = np.where(moved, low, middle), np.where(moved, middle, high)
        h = (base + 1) * CELL - high - (GAMMA2 - 1)
        for a in passed:
            c = challenge(message_hash(pk, message), truth[1][a])[1]
            seen = centre(apply(A, centre(out[:, a]).reshape(L, N)) - truth[0][a] - h[a] - mul(c, t1 << D)) - 3.5
            top, bottom = top + np.fft.fft(seen * twist) * np.fft.fft(c * twist).conj(), bottom + np.abs(np.fft.fft(c * twist))**2
        image = ntt((t1 << D) + np.rint((np.fft.ifft(top / bottom) / twist).real).astype(np.int64))
        found = [solve(A[:, :, j], image[:, j]) for j in range(N)]
        if all(fits for _, fits in found) or messages == 6:
            break
    return judge(group, centre(intt(np.array([x for x, _ in found]).T))), f"{asked} false claims on {messages} messages"


for rule, play, move in (("check", second_challenge, "direct"), ("r and r' on the claim", second_challenge, "divide"), ("r on the claim", second_challenge, "span"),
                         ("forms on the claim", second_challenge, "cancel"), ("check at stage 2", bisection, None)):
    for seed in (1, 2, 3):
        got, text = play(seed, move, (rule,))
        report("event", f"{rule} dropped, seed {seed}: s1 and a forgery after {text}", got)
    got, text = play(1, move, ())
    report("control", f"the same move under all rules, {text}", got)
for move in ("direct", "divide", "span"):
    got, text = second_challenge(1, move, ("r' on the claim",))
    report("control", f"r' alone fixed, the move {move}, {text}", got)
