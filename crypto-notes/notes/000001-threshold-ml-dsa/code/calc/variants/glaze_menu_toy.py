"""A menu of rows on one key with chained seeds, as messages between parties (proofs/glaze-menu.md, Table M2).

Run: python3 glaze_menu_toy.py   (about ten minutes on two cores)
1. At 4 of 6 and 5 of 8 a lying coordinator and T - 1 cheaters play against each row of TABLE. A play must fail under all rules and work with the rule of its row dropped.
Rules whose rows stand only in group_keys_inputs.py or earned_nearer_larger_groups_toy.py are left to these scripts.
2. At 17 of 25 the same parties make a key on groups of six with no dealer, and sets of 17 to 25 sign for stock ML-DSA-65 and ML-DSA-87 verifiers.
The heads of _menu_parties.py and _menu_whole.py say what is ideal. glaze_menu_key_plays.py plays the moves on the key again, on drawn releases.
"""
import sys
from multiprocessing import Pool

from _menu_plays import *


def light(only=()):
    import group_keys_inputs as first
    named = lambda *tables: {r for rows in tables for x in rows for r in x[0].split(", ")}
    out, left, under = [], named(first.ROUNDS, first.STORE, first.TIES, first.IDLE, chain.TABLE, chain.IDLE) - named(TABLE, IDLE), []
    check = lambda text, ok: out.append(("ok   " if ok else "FAIL ") + text)

    class Some(set):
        def add(s, x): return None if x in left else super().add(x)

    class Here(Land):
        def __init__(n, seed, drop):
            super().__init__(seed, drop)
            n.met, n.sums = Some(), [] if drop else under
    pick = lambda rows: [x for x in rows if not only or x[0] in only]
    controls(check, pick(TABLE), pick(IDLE), HONEST, Here)
    check("under all rules no sum on the key shows, also beside the offsets, in the %d plays on the key whose key stands" % len(under), not any(under))
    stood = [(luck(*x)(n), n.stood)[1] for x in ((5, 25), (6, 26, True)) for n in [Land()]]
    check("under all rules %d and %d of 8 keys stand on the two menus whose check fails often" % tuple(stood), all(0 < x < 8 for x in stood))
    return out + ["ok   plays: %d in %d rows" % (sum(len(x[2]) for x in TABLE), len(TABLE))]


if __name__ == "__main__":
    if sys.argv[1:]:
        print("\n".join(light(sys.argv[2:])))
        sys.exit(0)
    from _menu_whole import whole
    with Pool(2) as workers:
        jobs = [workers.apply_async(whole, ("65",)), workers.apply_async(light), workers.apply_async(whole, ("87",))]
        lines = jobs[1].get() + jobs[0].get() + jobs[2].get()
    print("\n".join(lines))
    bad = any(x.startswith("FAIL") for x in lines)
    print("A CHECK FAILS" if bad else "all checks pass")
    sys.exit(int(bad))
