"""Glaze at 8 of 8: two opened leaves of a block give the rest (proofs/glaze.md, the rule of one opened leaf per block).

Run: python3 attacks-glaze-two-leaves.py   (about two minutes on four cores)
The model is that of _glaze_signer.py, with a rotation for each attempt. The dropped rule: Prove takes the block.
The move, in each block with a passing attempt k: the coordinator first calls another attempt, on scores of the corrupt signers
that it makes up to meet the window, and then calls k and asks for the answer. Both leaves lie under one mask, so their
difference is that of two directions. The rotation of k turns it into the direction of the latent of k less an independent one of
equal length, so the mean of the latent is half of it. Least squares at each root gives the rest over kappa. Nobody hands out kappa: the second part holds small integers, which fix it at each root.
Its surest coefficients and t then give the first part.
Controls: the same move under the rule, and a coordinator that calls k alone and so holds one leaf of each block. A further line has too few blocks.
"""
from _glaze_signer import *

KEY = Key(2)
THEY, NUM = Coalition(KEY), KEY.num


def play(part):
    seed, drop, twice = part
    rng = np.random.default_rng(seed)
    me = Signer(KEY, rng, 25, 12, drop, rotate=True)
    me.toss(seed)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    sent = me.score(Challenges(rng, me.shape), pick)
    others = THEY.scores(rng, me, pick)[0]
    true = first_of_each(pick[0], NUM.passes(sent + others))
    extra = np.where(pick[1][true] > 0, true - 1, true + 1)
    spare = me.prove(extra, (NUM.level - sent[extra]) % P)[1] if twice else 0
    ok, leaf = me.prove(true, others[true])
    called, c, cells, z = me.answer(others)
    if not len(called):
        return 0, 0, 0, ok.sum()
    gap = centre(leaf - spare, P).astype(float)
    seen = roots(np.array([(rotation([seed, b, k]) @ d)[:N] for b, k, d in zip(pick[0][called], pick[1][called], gap)]))
    return (THEY.shown(c, cells, z) * seen.conj()[:, None]).sum(0), (abs(seen)**2).sum(0), len(called), ok.sum()


def attack(kind, text, parts, drop, twice):
    top, bottom, count, second = summed(play, [(1000 + s, drop, twice) for s in range(parts)])
    if not count:
        return report(kind, f"{text}: {second} second calls pass, and no block of {25 * parts} releases", False, ("forged", "not forged"))
    line = (top / bottom * 2 * 4096 / 16.02)[L:]
    typical = np.sqrt(N * (RHO**2 / NUM.var0).sum() / (1 - NUM.omega2))  # the size of kappa, from the row alone
    found = settle(line, np.full(128, typical), real=True)
    right = (np.rint(found) == KEY.honest[L:]).sum()
    text += f", {count} blocks: error {(found - KEY.honest[L:]).std():.2f}, {right} of 1536 right in the second part"
    report(kind, text, THEY.forges(found), ("forged", "not forged"))


attack("control", "two leaves, too few", 40, ["one leaf"], True)
attack("event", "two leaves", 80, ["one leaf"], True)
attack("control", "the rule kept", 16, [], True)
attack("control", "one leaf", 80, [], False)
