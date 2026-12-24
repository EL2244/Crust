"""Prices of robust Frazil for large groups (proofs/tables-large-robust.md), on the units of _large_more.py.

Run:  python3 tables_robust_costs.py              (about a minute)
      python3 tables_robust_costs.py --controls   doubles the gates of a place; the first check must then fail

An entry gives kB sent; received by a signer for a later signature, in the mean over turns.
"""
import contextlib
import io
import sys
from math import ceil, log2

import _large_more as LM
from _large_more import GATES, add, cores, fixed, search, show, split, units, work

TWICE, bad, SIG = 2 if "--controls" in sys.argv else 1, [], 4627
RP = {"__file__": str(LM.HERE / "robust_packed_costs.py"), "__name__": "robust_packed"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((LM.HERE / "robust_packed_costs.py").read_text().split('\nprint("1. The count')[0], RP)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def multiplicity(N, agree, degree):
    """The least multiplicity at which the interpolation of Guruswami and Sudan has a solution, the unknowns and the bound on the list."""
    for m in range(1, 200):
        top = agree * m - 1
        if sum(top - degree * j + 1 for j in range(top // degree + 1)) > N * m * (m + 1) // 2:
            return m, N * m * (m + 1) // 2 + 1, top // degree


def lanes(N, f):
    """The most values in a bundle, a power of 2, for which a multiplicity up to 12 serves."""
    return max(x for x in (1, 2, 4, 8, 16, 32) if x <= (N - 2 * f + 1) // 2 and (N - f) ** 2 > N * (f + x - 1) and multiplicity(N, N - f, f + x - 1)[0] <= 12)


def rows(N, M, f, T, w=8, l=4, g=2, size=(68, 272), audit=1, kz=None, gates=GATES["deep"], public=None, once=1, lanes_key=True):
    """audit: attempts of a batch that are audited. kz = 1 holds the mask of the response on single wires. once: lists that start together."""
    if public is None:
        return min((rows(N, M, f, T, w, l, g, size, audit, kz, gates, p, once, lanes_key) for p in (False, True)), key=lambda x: x["kB"] + x["down"])
    e, pair = units(M, f, g, None, w, l)
    kz, eK, point, big = kz or lanes(N, f), e.ell / 8, 8 * w, 17 * e.ell
    core, kit, load, entries = cores(e, pair, gates, public, TWICE)
    whole = e.drawn(8 * eK, "residue", True)
    masks = add((256, e.drawn(17, "witness")), (ceil(128 / w) * w / 8 / eK, whole))      # the masks of e_u and the blind of the refusal
    nonce = add((1, core), (256, e.kept_whole(17)), (1280 / kz, pair.low(kz, 23)), (T + 1, whole), (1, masks))
    opened = add((256 * 17, (e.pan(False), 1)))      # e_u, for an attempt that is not audited
    kit = add((1, kit), (1, pair.by_values(64, single=True)), (128, pair.plain()), (64 * w, pair.drawn(1, "residue", True)))
    fx, ahead = fixed(e, pair, size, entries, gates)
    stand = add((1, load), (2816, e.drawn(17, "witness", True)), (2816 * 17, ((f + 1) / M, 1)))
    second = add((e.ell, e.equal(17, 1)), (big, e.drawn(1, "residue", True)), (big, (2, f + 2)), (256, (M - 1, 1)))      # blind, mask, round 3 and the last list with its MACs
    small = add((6, pair.low(kz, 23)), (138, (1, 0)), (8, (64 + 64 + 32 + 32, 32 + 2 * 32 * (M - 1) + audit)))      # the list for mu, two hashes, both locks, the note of the coordinator
    shown = audit * (32 + 32 + 32 * (M - 1) + 128 * ceil(log2(size[0])) + (15616 if public else 2816) / (e.l * e.k) * 17 * w / 8 + 3680 / kz)
    batch = [(size[0] * nonce[i] + (size[0] - audit) * opened[i] + stand[i] + second[i] + small[i]) / 8 + fx[0][i] + (shown, 0)[i] for i in (0, 1)]
    kits = [size[1] * kit[i] / 8 + fx[1][i] + (32, 32 * (M - 1))[i] for i in (0, 1)]
    leaf = 32 + 64 * (1 + 1 / (size[0] - audit))      # a salt, and the leaves that the coordinator cannot form

    def parts(a, test, fit, commit):
        a = once / (1 - (1 - test * fit) ** once)
        long = (1 - fit) / fit * (32 * (M - T) + 64)      # the long release after a miss
        body = 3680 / kz * (1 / (T - f) if kz == 1 and lanes_key else 1)
        after = (a * (eK + 2 * T * eK + point + body + 16 + 16 + ceil(128 / w) * w / 8) + long, a * (2 * eK + 160 + (f + 1) * point + 128) + (1 - fit) / fit * eK)
        return dict(attempts=add((a / (size[0] - audit), batch)), kits=add((a / size[1], kits)), commit=add((a, commit), (a, (32, 0))), after=after), 3 * a / once

    x = search(e, parts, max(e.d, f + kz - 1) + 1)
    a = once / (1 - (1 - x["test"] * x["fit"]) ** once)
    names = [(stand[i] - load[i] + second[i] + small[i]) / 8 + (shown, 0)[i] for i in (0, 1)]
    x.update(opened=(opened[0] + 256 * e.drawn(17, "witness")[0]) / 8, a=a, kz=kz, public=public, secs=work(e, a * size[0] / (size[0] - audit), a, gates, public), batch=batch, pool=kits, ahead=ahead, names=names,
             added=[names[i] + (size[0] * masks[i] + (size[0] - audit) * opened[i]) / 8 for i in (0, 1)], per=size[0] - audit, eK=eK, point=point)
    return x


def disputes(N, f, T, w, kz, M=None):
    """Bytes that a signer sends and a witness receives: on d2, on d3 at a refusal, on d3 at a pass. Then the long release at a signer, a gate, the opening of both parts, and the long release at a witness.
    M: the preparers of the items, who vote and open."""
    M = M or N
    eK, votes, told = -(-256 // w) * w / 8, (32 * (M - 1), 32 * (M - 1)), N / 8 + 64 + 33 + 300
    poly = (f + 1) * 8 * w
    one = add((1, votes), (1, ((T + 2) * eK + 8 * w + 64 * (T - 1), told)))
    two = add((1, votes), (1, (w / 8 + 16 + 32 * (T - 1), told + poly)))
    return one, two, add((1, two), (1, votes), (1, ((T + 1) * eK + 3680 / kz + 32 * (T - 1), (f + 1) * w / 8))), (32 * (M - T), eK), (SIG + 64 + 32, SIG + 2592 + 200), (64 * M, 0), (3680 / kz, told + poly + 32 * T)


if __name__ == "__main__":
    print("1. Controls")
    x = LM.rows(100, 100, 33, 67, base=True, twice=TWICE)
    check("with the choices of the large file the units give %s at 67 of 100, the printed 57; 43" % show(x), show(x) == "57; 43")
    if TWICE > 1:
        sys.exit(len(bad) != 1)
    check("robust packed signing sends the printed 392 and 221 kB", [round(RP["later"](N, f, RP["packing"](N, f)) / 1e3) for N, f in ((25, 8), (100, 33))] == [392, 221])
    x = rows(100, 100, 33, 67)
    y = LM.rows(100, 100, 33, 67, kz=x["kz"], public=x["public"])
    check("what names add to a batch among 100 is its price less that of the form that aborts", all(abs(x["batch"][i] - y["batch"][i] - x["added"][i]) < 1 for i in (0, 1)))
    SET = ((25, 8, 17, 5, 3, (30, 255)), (34, 11, 23, 6, 3, (36, 270)), (50, 16, 34, 8, 4, (36, 288)), (64, 21, 43, 8, 4, (44, 264)), (100, 33, 67, 8, 4, (68, 272)), (200, 66, 134, 8, 4, (70, 280)))
    print("\n2. A later signature, by holders left out")
    for N, f, T, w, l, size in SET:
        kz, outs = lanes(N, f), sorted({0, 1, 2, 4, f // 4, f // 2, 3 * f // 4, f})
        T0 = lambda a: min(T, max(2 * f + 1, N - a))
        print(f"   {T} of {N}, f = {f}: {kz} values in a bundle, multiplicity %d, %d unknowns, lists up to %d; %d cheaters in concert give a second candidate" % (*multiplicity(N, N - f, f + kz - 1), N - f - (f + kz - 1)))
        for g in (2, 3):
            xs = [rows(N, N - a, f, T, w, l, g, size) for a in outs]
            print(f"      keys of {g}:", ", ".join(f"{a}: {show(x)} ({x['k']})" for a, x in zip(outs, xs)))
            print("         the form that aborts:", ", ".join(f"{a}: {show(LM.rows(N, N - a, f, T, w, l, g, size))}" for a in outs))
        if N <= 127:
            print("      robust packed signing:", ", ".join(f"{a}: {RP['later'](N - a, f, RP['packing'](N - a, f)) / 1e3:.0f}" for a in outs))
        x, y = rows(N, N, f, T, w, l, 2, size), rows(N, N - f, f, T, w, l, 2, size)
        print("      calm: %s; %.1f rounds, %.2f core-seconds, panels and digits %s; f out: %s; %.1f rounds, %.2f core-seconds" % (split(x), x["rounds"], x["secs"], x["at"], split(y), y["rounds"], y["secs"]))
        print("      names add %.0f; %.0f kB to a batch of %.2f; %.2f MB, kits %.2f; %.2f MB; f out %.1f; %.1f MB" % (*(z / 1e3 for z in x["added"]), *(z / 1e6 for z in x["batch"]), *(z / 1e6 for z in x["pool"]), *(z / 1e6 for z in y["batch"])))
        print("      two and four audited:", show(rows(N, N, f, T, w, l, 2, size, 2)), "|", show(rows(N, N, f, T, w, l, 2, size, 4)), "| twice the batch, two audited:", show(rows(N, N, f, T, w, l, 2, (2 * size[0], 2 * size[1]), 2)),
              "| two lists at once: %s at %.1f" % (lambda z: (show(z), z["rounds"]))(rows(N, N, f, T, w, l, 2, size, once=2)), "| short circuits:", show(rows(N, N, f, T, w, l, 2, size, gates=GATES["shallow"])), "| single masks:", show(rows(N, N, f, T, w, l, 2, size, kz=1)))
        d = disputes(N, f, T, w, kz)
        print("      kB: dispute on d2 %.1f; %.1f, on d3 %.1f; %.1f or %.1f; %.1f, long release %.1f; %.1f, gate %.1f; %.1f, opening %.1f, long release at a witness %.1f; %.1f" % (*(z / 1e3 for p in d[:5] for z in p), d[5][0] / 1e3, *(z / 1e3 for z in d[6])))
        fifth = round(size[0] / 5)
        print("      a fifth audited: calm %s, f out %s; turns from the f + f + 1 that are left (one value in a bundle): %s" % (show(rows(N, N, f, T, w, l, 2, size, fifth)), show(rows(N, N - f, f, T, w, l, 2, size, fifth)), show(rows(N, N - f, f, T, w, l, 2, size, kz=1, lanes_key=False))))
        if N <= 127:
            share = [rows(N, N - a, f, T, w, l, 2, size)["kB"] * 1e3 / RP["later"](N - a, f, RP["packing"](N - a, f)) for a in range(f + 1)]
            equal = [rows(N, N - a, f, T, w, l, 2, size, fifth)["kB"] * 1e3 / RP["later"](N - a, f, RP["packing"](N - a, f)) for a in range(f + 1)]
            print("      share of the bytes of robust packed signing: %.2f to %.2f; with a fifth audited %.2f to %.2f" % (min(share), max(share), min(equal), max(equal)))
        base, same, none = LM.rows(N, N, f, T, w, l, 2, size)["kB"], LM.rows(N, N, f, T, w, l, 2, size, kz)["kB"], rows(N, N, f, T, w, l, 2, size, 0)
        fixed_, opened = none["names"][0] * none["a"] / size[0] / 1e3, none["a"] * none["opened"] / 1e3
        print("      in calm names add %.1f kB: smaller bundles %.1f, the audited attempt %.1f, stand-in, run and locks %.1f, the values e_u with their masks %.1f, tags, refusal and the rest %.1f"
              % (x["kB"] - base, same - base, x["kB"] - none["kB"], fixed_, opened, none["kB"] - same - fixed_ - opened))
        small = lambda a: (min(size[0], max(16, 4 * ((N - a - 2 * f + 1) // 2))), size[1])      # batches that shrink with the slots
        print("      batches of four attempts a slot, 16 at least:", ", ".join(f"{a}: {show(rows(N, N - a, f, T, w, l, 2, small(a)))}" for a in outs))
        for audit, shrink in ((1, 0), (4, 0), (1, 1)):
            t, spoiled = [[0, 0] for _ in range(3)], 0
            for a in range(f):
                z = rows(N, N - a, f, T, w, l, 2, small(a) if shrink else size, audit)
                one, spoiled = (z["kB"] * 1e3, z["down"] * 1e3), max(spoiled, z["test"] * z["per"] / audit)
                d = disputes(N, f, T, w, kz, N - a)
                late = add((1 / z["a"], one), (1, d[2]), (1, d[4]))
                fail = add((1, late), (1, z["batch"]), (1, d[5]))
                bend = add((1, fail), (z["per"] / audit / z["a"], one), (z["test"] * z["fit"] * z["per"] / audit, (d[3][0] + 64, d[3][1])))      # attempts that are not clean, with a long release for each that passes
                t = [add((1, u), (1, v)) for u, v in zip(t, (late, fail, bend))]
            print(f"      until f are out, {audit} audited{', smaller batches' * shrink}, MB: lies after the message %.1f; %.1f, with a batch %.0f; %.0f, with false noise %.0f; %.0f; releases that a cheater spoils %.0f" % (*(z / 1e6 for p in t for z in p), spoiled))
        zs = [rows(N, N - a, f, T, w, l, 2, size) for a in range(f)]      # a replay needs a cheater among the preparers, so at most f - 1 are out
        minutes, held = [(N - a) * z["secs"] * z["per"] / z["a"] / 60 for a, z in enumerate(zs)], [(N - a) * z["batch"][0] / 1e9 for a, z in enumerate(zs)]
        top = minutes.index(max(minutes))
        print("      once: record %.2f MB at the coordinator, %.1f kB from a holder; replay of a batch %.0f core-minutes, %.0f at f - 1 out (%d slots), at most %.0f (%d out, %d slots), on messages of %.2f, %.2f and at most %.2f GB; certificate of a gate %.1f kB, of a point %.0f kB, of a replay %.1f and %.0f MB, at most %.0f; a batch that an event burns sends %.1f to %.1f MB"
              % (N * (64 * (N - 1) + SIG) / 1e6, (64 * (N - 1) + SIG) / 1e3, minutes[0], minutes[-1], zs[-1]["k"], minutes[top], top, zs[top]["k"], held[0], held[-1], max(held),
                 (3 * SIG + 2 * 2592 + 128 * (N - 1) + 300) / 1e3, (2 * f + 2) * (SIG + 2592 + 64 * 9 + 100) / 1e3, sum(zs[0]["batch"]) / 1e6, sum(zs[-1]["batch"]) / 1e6, max(sum(z["batch"]) for z in zs) / 1e6,
                 min(z["batch"][0] for z in zs) / 1e6, max(z["batch"][0] for z in zs) / 1e6))
    print("\n3. Fewer corrupt among 100, any 67 sign: calm, half of f and f left out")
    for f in (16, 20, 25, 30):
        print(f"   f = {f}:", ", ".join(show(rows(100, 100 - a, f, 67, size=(70, 280))) for a in (0, f // 2, f)), "| robust packed signing has N = 3f + 1")
    sys.exit(1 if bad else 0)
