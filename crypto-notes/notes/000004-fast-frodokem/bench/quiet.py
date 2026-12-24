#!/usr/bin/env python3
"""Prints the quietest logical CPU that this process may run on, counting the load of its SMT siblings."""
import collections
import os
import random
import time


def ticks():
    lines = (line.split() for line in open("/proc/stat") if line.startswith("cpu") and line[3] != " ")
    return {int(f[0][3:]): [int(x) for x in f[1:]] for f in lines}


before = ticks()
time.sleep(0.2)
after = ticks()
load = collections.Counter()
core = {}
for cpu in before:
    try:
        core[cpu] = open(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read()
    except OSError:
        core[cpu] = cpu
    load[core[cpu]] += 1 - (after[cpu][3] - before[cpu][3]) / max(1, sum(after[cpu]) - sum(before[cpu]))
allowed = os.sched_getaffinity(0)
print(min(allowed, key=lambda cpu: (round(load[core.get(cpu, cpu)], 2), random.random())))
