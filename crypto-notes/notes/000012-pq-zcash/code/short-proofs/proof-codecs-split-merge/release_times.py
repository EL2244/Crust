#!/usr/bin/env python3
# release_times.py : the thin registry of the 128 kB variant in the linear model of proving time, read from pairs.out
# and merge_shape.out.
# A step before approval is one unmasked proof; the step after it is one unmasked proof and the release. The leads
# compare mean uploads at equal time, interpolating the other registries' searches linearly.
import re


def section(title):
    text = open('pairs.out').read().split(title + '\npool 128 132\n')[1].split('block')[0]
    # Lemma L4 takes off 378 bytes
    return sorted((int(ms), int(b) - 378) for ms, b in re.findall(r'ms (\d+) B (\d+)', text))


def at(points, t):
    (a, x), (b, y) = next((p for p in zip(points, points[1:]) if t <= p[1][0]), points[-2:])
    return x + (y - x) * (t - a) / (b - a)


same, split, thin = section('same circuits'), section('split merge'), section('thin release')
base = same[0][0]
inner = float(open('merge_shape.out').read().split('3 6288 2990\n')[1].split()[0])
release, size = min(thin, key=lambda p: abs(p[0] - base))
before, after = inner / base, (inner + release) / base
print(
    'time before approval %.2f, after %.2f, together %.2f; mean upload %d' % (before, after, (before + after) / 2, size)
)
for name, points in (('same circuits', same), ('split merge', split)):
    print(
        'lead over %s: %.1f kB at equal total time, %.1f kB at equal time after approval'
        % (name, (at(points, base * (before + after) / 2) - size) / 1e3, (at(points, base * after) - size) / 1e3)
    )
