"""Graupel: a known seed of the generator, or a known opening key, gives the signing key.

Run: python3 randomness-graupel-weak-seed.py   (about three minutes on four cores)
Parties, messages and sizes are those of _graupel.py at 2 of 2, all honest, with sound sources and true replies. The
move on the seed reads no share, so the ring of the opening key is cut to six components there. Whoever knows the seed
forms x, E and r of each attempt from the public coin. Each opened v is then an exact linear equation in the 2,816
values of s and the 128 of Gamma, which is solved modulo P. No response is needed, so each session ends after R2.
Only secrets that are wholly known are played. A known sk is not, since the rows under it lie in the ideal evaluation.
"""
from multiprocessing import Pool

from _graupel_lock import *

deal = lean(Deal(2, 2, "weak seed", 6))
slots = lambda e: tuple(np.ascontiguousarray(x) for x in ring.slots_mod_P(e))
seeds = {"true": slots(deal.secret["e_seed"]), "other": slots(np.roll(deal.secret["e_seed"], 1, axis=0))}


def batch(n):
    parties, co = {i: deal.party(i, source=Source(f"batch {n}, party {i}")) for i in (1, 2)}, Coordinator(deal.group)
    one, two, _ = prepare(co, parties, 8)
    v = run_to_R3(co, parties, range(56), b"approved")
    tid, cms = Hash("task", co.task(8, [1, 2])), co.relay(one)
    coin = G("coin", tid, bytes([1, 2]), cms, b"".join(G("coin-piece", tid, i, two[i]).read(64) for i in (1, 2))).read(64)
    out = {}
    for name, guess in seeds.items():
        clear = [a for b in range(8) for a in attempts_of(residues_of(public_residues(G("block", coin, b).read(48)), guess))]
        on_s = lambda c, x: np.concatenate([40 * (1 if k < 5 else 6) * block.negmul(block.star(c), x[k]) for k in range(11)])
        out[name] = [np.concatenate([on_s(co.picked[j][3], clear[j]["x"]), block.e_of(co.picked[j][3]), [clear[j]["Er"] - v[j]]]) % P for j in v]
    return out


def solved(equations):
    rank, agree, x = solve(equations[:, :-1], equations[:, -1], P)
    s = centred(x[:2816], P).reshape(11, 256)
    return rank, agree, int((s == deal.secret["s"]).sum()), forges(deal.pk, s[:5])


if __name__ == "__main__":
    with Pool(4) as pool:
        seen = pool.map(batch, range(53), 1)
        true, other = (np.array([e for b in seen for e in b[name]]) for name in seeds)
        full, wrong = pool.map(solved, [true, other])
    text = lambda n, r: f"{n} attempts: rank {r[0]} of 2944, {r[2]} of 2816 values of s, a forgery"
    report("play", "the seed is known, 53 batches of eight blocks, " + text(len(true), full), full[1] and full[2] == 2816 and full[3])
    report("control", "another seed, " + text(len(other), wrong), wrong[3])
    whole = Deal(2, 2, "weak opening key")
    report("play", "the opening key is known, on the whole ring: a forgery from the table alone",
           forges(whole.pk, s1_from_ok(whole.loaded, whole.secret["ok"])))
    near = whole.secret["ok"].copy()
    near[0, 0] += 1
    report("control", "a guess of it that is wrong at one coefficient", forges(whole.pk, s1_from_ok(whole.loaded, near)))
