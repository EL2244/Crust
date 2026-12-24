"""Glaze on a lasting engine key: a noise that opens beside its sample is an exact equation on the key.

Run: python3 attacks-glaze-lasting-open-noise.py   (about a minute)
Text: ideas/across/obstacles.md#short-arguments-near-the-main-open-problem;
steps 1 to 3 and Table 3 of proofs/glaze-lasting-pool.md (late form, degree 256).
Model: one honest party beside cheaters who hold all its pair keys, so they know its pads and see its part of each sum. Its
weighted share x of the engine key is uniform modulo Q. At Upload it sends the top bits ct of <a, x> + noise + pad for each of
12 samples, and its phase is ct - pad - <a, x>. At Project it sends z = mask + G phase, with 48 rows. Ideal: the vectors a and
the matrix G are uniform draws of their kinds, noises and masks are rounded normal values of about the widths of Table 3,
and the later steps are left out.
Masks: the form takes the 48 masks from the phase of one more sample with a wide noise, in place of fresh rows. Then each
  entry of z is an affine function of x with public weights, so a session gives 48 equations on 256 k unknowns. The system is
  solved at ranks 1 and 2, and the count is scaled to rank 32. Controls: fresh masks; one session less, where elimination lacks rows.
  The count is an upper bound, since lattice reduction can finish from fewer equations. Ranks 1 and 2 test the equations, and say
  nothing on the hardness of the samples.
Replay: to name a cheater, a failed session is replayed. A judge of the products needs the phase, which is the whole noise of the
  sent value. A sample then gives 256 equations, one at each root, and 32 samples give x at rank 32. Controls: one session less, as above;
  only the drawn noise opens, which lacks the cut bits. If the seeds alone open, they also give the fresh masks, and then z gives
  48 equations a session as above.
The judge tests that the found share equals x, and that it gives the phases of another session, in which nothing opened.
"""
import random

import numpy as np

from _mldsa65 import report

Q, P, N, CUT, SAMPLES, ROWS = 2**132 - 10239, 240 * 8380417 * 8192 + 1, 256, 57, 12, 48
rnd, rng = random.Random(1), np.random.default_rng(1)
uniform = lambda *shape: np.array([rnd.randrange(Q) for _ in range(int(np.prod(shape)))], object).reshape(shape)
wide = lambda width: np.array([round(rnd.gauss(0, width) / 2**20) * 2**20 + rnd.randrange(2**20) for _ in range(N)], object)
centre = lambda v: (v + Q // 2) % Q - Q // 2
psi = next(r for r in (pow(g, (Q - 1) // 512, Q) for g in range(2, 99)) if pow(r, 256, Q) == Q - 1)
powers = [pow(psi, e, Q) for e in range(512)]
TO_ROOTS = np.array([[powers[(2 * i + 1) * j % 512] for i in range(N)] for j in range(N)], object)
FROM_ROOTS = np.array([[powers[-(2 * i + 1) * j % 512] * pow(N, -1, Q) % Q for j in range(N)] for i in range(N)], object)
LIMBS = [(FROM_ROOTS.T >> 16 * b & 65535).astype(float) for b in range(9)]
pulled = lambda G: sum((G @ limb).astype(np.int64).astype(object) << 16 * b for b, limb in enumerate(LIMBS)) % Q  # G on coefficients, as weights on roots


class Party:
    def __init__(s, rank): s.x = uniform(rank, N)  # at the roots

    def sample(s, a, pad, width):
        """The sent value ct, the noise and the phase."""
        noise = wide(width)
        whole = ((a * s.x).sum(0) % Q @ FROM_ROOTS + noise + pad) % Q
        ct = (whole >> CUT << CUT) + 2**(CUT - 1)
        return ct, noise, noise - (whole - ct)

    def session(s, noise_masks):
        """What the cheaters see of steps 1 to 3, and the values that stay with the party."""
        a, pads = uniform(SAMPLES + 1, len(s.x), N), uniform(SAMPLES + 1, N)
        made = [s.sample(a[j], pads[j], 11.03 * P * 60 * (2**14 if j == SAMPLES else 1)) for j in range(SAMPLES + 1)]
        ct, noise, phase = map(np.array, zip(*made))
        G = np.rint(128 * rng.standard_normal((SAMPLES, ROWS, N)))
        mask = phase[SAMPLES, :ROWS] if noise_masks else wide(11.03 * P * 60 * 2**14)[:ROWS]
        z = mask + sum(G[j].astype(np.int64).astype(object) @ phase[j] for j in range(SAMPLES))
        return dict(a=a, pads=pads, ct=ct, G=G, z=z), dict(noise=noise, phase=phase, mask=mask)


def solve(M, y):
    """Solves M x = y modulo Q on the first two axes, for each place of the last one. None if a system lacks full column rank."""
    A = np.concatenate([M, y[:, None]], 1)
    for c in range(M.shape[1]):
        if c >= len(A) or (A[c, c] == 0).any():
            return None
        A[c, c:] = A[c, c:] * np.array([pow(int(v), -1, Q) for v in A[c, c]], object) % Q
        A[c + 1:, c:] = (A[c + 1:, c:] - A[c + 1:, c, None] * A[c, c:]) % Q
    x = A[:M.shape[1], -1]
    for c in reversed(range(M.shape[1])):
        x[:c] = (x[:c] - A[:c, c] * x[c]) % Q
    return x


def from_projections(views, rank, masks=None):
    """With masks, these have opened. With none, each mask is read as the phase of the last sample."""
    rows, sides = [], []
    for i, v in enumerate(views):
        free, weights = v["ct"] - v["pads"], sum(pulled(v["G"][j])[:, None] * v["a"][j] for j in range(SAMPLES))
        rows.append((weights if masks else weights + FROM_ROOTS.T[:ROWS, None] * v["a"][SAMPLES]).reshape(ROWS, -1) % Q)
        sides.append(((masks[i] if masks else free[SAMPLES, :ROWS]) + sum(v["G"][j].astype(np.int64).astype(object) @ free[j] for j in range(SAMPLES)) - v["z"]) % Q)
    x = solve(np.concatenate(rows)[:rank * N, :, None], np.concatenate(sides)[:rank * N, None])
    return None if x is None else x.reshape(rank, N)


def from_replays(views, opened, rank):
    a = np.concatenate([v["a"][:SAMPLES] for v in views])[:rank]
    sides = np.concatenate([(v["ct"] - v["pads"] - o)[:SAMPLES] for v, o in zip(views, opened)])[:rank]
    return solve(a, sides % Q @ TO_ROOTS % Q)


def won(party, x):
    if x is None:
        return False
    view, kept = party.session(False)
    phase = centre(view["ct"][0] - view["pads"][0] - (view["a"][0] * x).sum(0) % Q @ FROM_ROOTS)
    return bool((x == party.x).all() and (phase == kept["phase"][0]).all())


for rank in (1, 2):
    count = -(-rank * N // ROWS)
    for kind, noise_masks, sessions in (("event", True, count), ("control", True, count - 1), ("control", False, count)):
        party = Party(rank)
        found = from_projections([party.session(noise_masks)[0] for _ in range(sessions)], rank)
        report(kind, f"rank {rank}, {'masks from the phase of a sample' if noise_masks else 'fresh masks'}, {sessions} sessions: the share and later phases", won(party, found), ("recovered", "lacks rows" if found is None else "not recovered"))
print(f"Elimination takes 256 k / 48 sessions, rounded up, so at most {-(-32 * N // ROWS)} at rank 32.")
for kind, shown, sessions in (("event", "phase", 3), ("control", "phase", 2), ("control", "noise", 3)):
    party = Party(32)
    runs = [party.session(False) for _ in range(sessions)]
    found = from_replays([r[0] for r in runs], [r[1][shown] for r in runs], 32)
    report(kind, f"rank 32, {sessions} sessions replayed, {'phases' if shown == 'phase' else 'drawn noises read as phases'}: the share and later phases", won(party, found), ("recovered", "lacks rows" if found is None else "not recovered"))
party = Party(1)
runs = [party.session(False) for _ in range(6)]
report("event", "rank 1, 6 sessions replayed, fresh masks opened: the share and later phases", won(party, from_projections([r[0] for r in runs], 1, [r[1]["mask"] for r in runs])))
