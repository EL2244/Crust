#!/usr/bin/env python3
"""The join of the levers of proofs/glaze-menu.md: plays where two changes meet, and honest runs at full size.
Run: python3 glaze_menu_join_toy.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about fourteen minutes on two cores)

Plays run on messages at a threshold of 3 among four parties at most, on eight coefficients, with ideal coins, tosses, samples and proofs. Each fails under all rules and works with its rule dropped,
but for four lines that say no play. The tests on a rest between the two floors are handed the draw of a party.
Honest runs take listed rows whole, with steering, comb, reserve, grid and host, and with no shares, masks, rules or proofs. They sign for stock verifiers under a key that is drawn apart from the rests.
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context

os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
WANT = ((461, 3), (451, 4), (462, 4), (462, 0, 2, 200), (472, 2), (455, 5), (457, 5), (481, 12), (485, 12))  # row, signatures; or row, 0, seed and attempts that stop at their first pick


def full_tries(full, r):
    """The mean number of tries for a nonce of the host on a grid: one over the chance that all places keep a point."""
    np, ps = full.np, full.ML.SETS[r["fmt"]]
    own, mod = np.repeat(r["var"][1:], [ps.k - 1, 1]) / r["host"]["share"] + 256, np.array(r["counts"])
    d = full.Q // mod
    return 9 / 8 * float(np.prod(((1 + full.theta(own / d ** 2.)) * full.Q / (mod * d)) ** 256))


def job(x):
    out = []
    check = lambda text, ok: out.append((bool(ok), text))
    if x == "plays":
        import _menu_join_host as host
        import _menu_join_key as key
        key.controls(check, key.TABLE, key.IDLE, key.HONEST, key.Land)
        key.figures(check)
        host.controls(lambda text, ok: "each rule of the code" in text or check("beside a host on a grid: " + text, ok), host.AGAIN + host.NEW, [], [host.true_sum], host.World)
        check("beside a host on a grid: each play ended on the event of its line", not host.OTHER)
        return out, None
    import _glaze_menu_join as J
    import _menu_join_full as full
    if x == "quick":
        check("the quick program for points gives the picks of the rule", full.same_picks())
        return out, None
    row = next(y for y in J.LISTED if y[0] == x[0])
    r = full.plain((J.made(*row), row[5]))
    n, h = full.stock(r, *x[1:]), r["host"]
    rate, err = n["fit"] / n["picks"], (r["rate"] * (1 - r["rate"]) / n["picks"]) ** .5
    if not x[1]:
        check("row %d, another key: the format takes %d of %d first picks, %.3f for %.3f" % (x[0], n["fit"], n["picks"], rate, r["rate"]), abs(rate - r["rate"]) < 3 * err + 0.01)
        return out, (r["fmt"], 0, 0, 0, 0)
    text = "row %d (ML-DSA-%s): %d signatures from %d calls, %d accepted; %d of %d attempts in the window, for %.1f; the format takes %d of %d first picks, %.3f for %.3f" % (
        x[0], r["name"], len(n["signed"]), n["calls"], sum(n["signed"]), n["passes"], n["attempts"], n["due"], n["fit"], n["picks"], rate, r["rate"])
    ok = all(n["signed"]) and abs(n["passes"] - n["due"]) < 3 * n["due"] ** .5 and abs(rate - r["rate"]) < 3 * err + 0.01
    if r["counts"]:
        text += "; %.3f of the tries kept, for 0.44; leaf sums up to %.2f" % (n["nonces"] / n["draws"], max(n["sums"]))
        ok = ok and abs(n["nonces"] / n["draws"] - 0.44) < 0.03
    if h:
        due = full_tries(full, r)
        text += "; %.2f leaves, for %.2f; %d void; %.2f tries for a nonce of the host, for %.2f" % (n["leaves"] / n["attempts"], h["tried"], n["void"], n["own"] / n["owns"], due)
        ok = ok and abs(n["leaves"] / n["attempts"] - h["tried"]) < 3 * h["tried"] / n["attempts"] ** .5 and abs(n["own"] / n["owns"] - due) < 3 * (due * (due - 1) / n["owns"]) ** .5
    check(text, ok)
    return out, (r["fmt"], len(n["signed"]), n["passes"], n["attempts"], n["due"])


if __name__ == "__main__":
    with ProcessPoolExecutor(int(os.environ.get("WORKERS", 2)), get_context("spawn"), max_tasks_per_child=1) as workers:
        done = dict(zip((*WANT, "plays", "quick"), workers.map(job, (*WANT, "plays", "quick"))))
    lines = done["plays"][0] + done["quick"][0] + [y for x in WANT for y in done[x][0]]
    for ok, text in lines:
        print(("ok    " if ok else "FAIL  ") + text)
    sums = [done[x][1] for x in WANT]
    print("in all: %d signatures on ML-DSA-65 and %d on ML-DSA-87; %d of %d attempts in the window, for %.0f" % (*(sum(y[1] for y in sums if y[0] == f) for f in (65, 87)), *(sum(y[i] for y in sums) for i in (2, 3, 4))))
    good = all(ok for ok, _ in lines)
    print("all checks and controls hold" if good else "FAILED")
    sys.exit(0 if good else 1)
