#!/usr/bin/env python3
"""Honest runs of the four small protocols, with challenges pushed onto 0, 1 and the
interpolation points. An honest claim never has a defect, so any call to lie is an error.

Usage: degenerate_coins.py RUNS SEED
"""

import collections
import importlib
import random
import sys

import gf

push = 0.0  # probability that a challenge is one of the first four points


def draw():
    return gf.omega(random.randrange(4)) if random.random() < push else random.randrange(256)


def lie(*_):
    raise AssertionError('defect')


def main():
    global push
    runs, seed = int(sys.argv[1]), int(sys.argv[2])
    gf.draw, gf.lie = draw, lie
    for name in ('leaf', 'batch', 'top', 'history'):
        toy = importlib.import_module('toy_' + name)
        for push in (0.0, 0.05, 0.3):
            random.seed(seed)
            outcomes = collections.Counter()
            for _ in range(runs):
                try:
                    accepted, _ = toy.run(0, '', honest_only=True)
                    outcomes['accept' if accepted else 'REJECT'] += 1
                except gf.Rejected:
                    outcomes['coin refused'] += 1
                except AssertionError as error:
                    outcomes['ERROR %s' % error] += 1
            print(name, 'push', push, dict(outcomes), flush=True)
            if set(outcomes) - {'accept', 'coin refused'}:
                sys.exit('honest run failed: %s' % name)


if __name__ == '__main__':
    main()
