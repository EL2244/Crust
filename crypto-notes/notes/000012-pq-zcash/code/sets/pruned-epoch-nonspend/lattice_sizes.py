#!/usr/bin/env python3
# BKZ block sizes of the two private-read instances, by the primal core-SVP estimate of shared/lattice_size.py.
# Each is read as plain LWE in dimension 2,048: ring structure and key dependence are ignored.
import os, sys
from math import exp, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

q, n = 2 ** 32 - 12287, 2048
weight = {x: exp(-2 * x * x) for x in range(-9, 10)}  # the default mode's Gaussian, of width sqrt(pi/2)
narrow = sqrt(sum(x * x * w for x, w in weight.items()) / sum(weight.values()))
for name, sigma in ('checked', 3.2), ('default', narrow):
    print('%s: deviation %.2f, block size %d' % (name, sigma, lwe_block(n, 2 * n, q, sigma)))
