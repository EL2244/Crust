#!/usr/bin/env python3
# program_sizes.py base|w FILE : the numbers of calls, views and products in a program of constraints (program.h)
import struct, sys
wire = 14 if sys.argv[1] == 'base' else 13      # words in a wire
f = open(sys.argv[2], 'rb'); calls = struct.unpack('<4I', f.read(16))[0]; parts = []
for size in (24, 4 * wire, 4, 4, 8, 8):         # operations, wires, sums, constraints, constant terms, products
    n, = struct.unpack('<Q', f.read(8)); parts.append((n, f.read(n * size)))
print('calls %d, views %d, products %d' % (calls, sum(w[0] == 0 for w in struct.iter_unpack('<%dI' % wire, parts[1][1])), parts[5][0]))
