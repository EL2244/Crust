#!/usr/bin/env python3
"""within.py PROCESSOR HALVES..: in how many processes do random inputs differ in a way of the process's own?  Prints the rows of results/within.csv.
HALVES are the files NAME.npz of many.sh.  A process varies if the mean times of the inputs in two halves of its calls are correlated at over 4.5 standard errors; its size is
the root of their covariance, in cycles, and its limit the size at that threshold, which is seen half of the time.  reverse counts correlations as far below zero, which only chance or a fault gives.
pooled is the root of the weighted mean covariance over all processes; worst_link is the link with the largest share of processes that vary, among links with ten or more."""
import os, sys
import numpy as np

if os.environ.get("HEAD") != "no":
    print("processor,backend,curve,op,switch,links,processes,median_limit,vary,smallest,median,largest,reverse,links_with,worst_link,pooled,pooled_limit")
for f in sys.argv[2:]:
    *lib, curve, op, switch = os.path.basename(f).removesuffix(".npz").split(".", 1)[1].rsplit(".", 3)
    lib = lib[0].replace("go:go", "go-portable").replace("go:", "go-").replace(":", "-")
    data = np.load(f)
    H, link = data["halves"] - data["halves"].mean(2, keepdims=True), data["link"]
    n = H.shape[2] - 1
    c, error = (H[:, 0] * H[:, 1]).sum(1) / n, np.sqrt((H[:, 0] ** 2).sum(1) * (H[:, 1] ** 2).sum(1)) / n ** 1.5
    noise = ((H[:, 0] - H[:, 1]) ** 2).sum(1) / 2 / n ** 1.5  # the error of c where nothing recurs
    vary, w = c > 4.5 * error, noise ** -2.0
    pooled = w @ (c - 2 * noise / n ** 0.5) / w.sum()  # a larger c lowers the noise of its process, and so raises its weight
    size = np.sort(np.sqrt(c[vary]))
    worst = max(((vary[link == l].mean(), f"{vary[link == l].sum()} of {(link == l).sum()}") for l in set(link) if (link == l).sum() >= 10), default=(0, ""))
    limit = (4.5 / (1 - 4.5 / n ** 0.5) * np.median(noise)) ** 0.5
    print(sys.argv[1], lib, curve, op, switch.replace("hook", "SSBD by AroundSecrets"), len(set(link)), len(c), f"{limit:.2g}", vary.sum(),
          *((f"{s:.2g}" for s in (size[0], size[len(size) // 2], size[-1])) if len(size) else ("", "", "")), (c < -4.5 * error).sum(), len(set(link[vary])), worst[1] if worst[0] else "",
          f"{max(pooled, 0) ** 0.5:.2f}", f"{(4.5 / w.sum() ** 0.5) ** 0.5:.2f}", sep=",")
