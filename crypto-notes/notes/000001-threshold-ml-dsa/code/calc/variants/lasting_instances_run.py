#!/usr/bin/env python3
"""Sessions at the constants of proofs/glaze-lasting-instances.md at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_instances_run.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; eight to fifteen minutes on two threads)

It is the run of lasting_levers_run.py for its first class, with its controls, on two other sets of constants: class A* of Table 2 at the ranks 33 and 43 (Corollary I4), and class A
at rank 43 for both (Theorem I2). Samples, projections, products, carries, openings, the early test, the late check, the signatures and their verifier are real.
The store is dealt: the engine key is a sum of 25 rounded normal pieces, and own secrets, tags and digits come from seeds at the widths of the text. So no set-up runs, and no test of Table 3.
Commitments and proofs of scores are ideal, the signing key and its row are those of _lasting_whole.py, and both tasks name the class A. The classes B*, C* and W* do not run.
"""
import contextlib
import io
import sys
from multiprocessing import get_context


def told(kind):
    import _lasting_instances as inst
    import _lasting_pool as engine
    star = kind == "star"
    inst.sampled.C.update(inst.OWN if star else inst.ONE)
    engine.ROWS["late 256"]["rank"] = 33 if star else 43
    import _lasting_full as full
    import lasting_levers_run as run

    def deal(k, form, net, T, N):
        k.f, k.T, k.N, g, ring = form, T, N, net.rng, form.ring
        k.sk = full.obj(sum(full.np.rint(g.normal(0, 13.2 if star else 4.2, form.nx)).astype(int) for _ in range(N)))
        s, (u, v) = ring.to(form.cut(k.sk)), map(list, zip(*form.pairs))
        v = full.np.concatenate([k.sk, ring.exact(ring.mul(s[:, u], s[:, v])).reshape(-1)])
        k.co, k.name, k.root = [v] + [form.res(len(v), g.bytes(16)) for _ in range(T - 1)], g.bytes(16), g.bytes(32)
        k.share, k.seeds = full.functools.cache(k.share), full.functools.cache(k.seeds)
    full.Disk.__init__ = deal
    run.lev.CLASSES[0] = inst.CLASSES[0] if star else run.lev.CLASSES[0]
    with contextlib.redirect_stdout(io.StringIO()) as out:
        print("class A*, hashed weights, engine key of rank 33, own secrets of rank 43 on wider leaves" if star else "class A, hashed weights, engine key and own secrets of rank 43")
        ok = run.case("A")
        print("ranks that ran: %d and %d; rows of projections %d" % (run.disk.f.rank, run.RANK, run.disk.f.m))
    ok = ok and (run.disk.f.rank, run.RANK) == (33 if star else 43, 43) and run.disk.f.r is (inst.CLASSES[0] if star else run.lev.CLASSES[0])
    return ok, out.getvalue().replace("class A, hashed weights\n", "")


if __name__ == "__main__":
    with get_context("spawn").Pool(2, maxtasksperchild=1) as pool:
        got = pool.map(told, ["star", "one"], 1)
    print("".join(text for _, text in got) + ("all checks and controls hold" if all(ok for ok, _ in got) else "FAILED"))
    sys.exit(0 if all(ok for ok, _ in got) else 1)
