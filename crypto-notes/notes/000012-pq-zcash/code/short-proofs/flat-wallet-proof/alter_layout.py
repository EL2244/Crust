# alter_layout.py dump fault out : plants one fault in a loader's layout
import array, sys
w = array.array('Q', open(sys.argv[1], 'rb').read())
fault = sys.argv[2]
nb, rows, refs, consts = w[0], w[4], w[5], w[6]
plain = not sys.argv[1].startswith(('dials', 'three-trees'))
o = first_ref = 7 if plain else 12
o += refs
if not plain:   # gates, their forms, bits, bits in words and dropped outputs
    o += 36 * w[7]
    for _ in range(w[8]): o += 1 + 4 * w[o]
    o += 6 * w[9] + 6 * w[10] + nb
first_const = o + 2800
o = first_const + 2 * consts
glue = []
for _ in range(rows): glue.append(o); o += 1 + 4 * (w[o] >> 44)
linear = [p for p in glue if w[p] & 255 == 2 and w[p] >> 8 & 255 >= 39 and w[p] >> 44]
if fault == 'glue-term':      # a coefficient in a linear constraint changes
    p = linear[len(linear) // 2]; j = next(j for j in range(2, 5) if w[p + j]); w[p + j] ^= 2
elif fault == 'extra-term':   # an unused coordinate of an output constraint gains a term, which no witness need meet
    p = next(p for p in glue if w[p] & 255 == 2 and w[p] >> 8 & 255 == 38 and w[p] >> 44 and not w[p + 4]); w[p + 4] = 1
elif fault == 'word-slot':    # two message words swap their slots
    m = [i for i in range(first_ref, first_ref + refs) if w[i] >> 16 & 255 == 45]
    a, b = m[len(m) // 2], m[len(m) // 2 + 1]; t = (w[a] ^ w[b]) >> 24 << 24; w[a] ^= t; w[b] ^= t
elif fault == 'constant':     # a call's flags change
    i = [i for i in range(first_const, first_const + 2 * consts, 2) if w[i] >> 16 == 57]; w[i[len(i) // 2] + 1] ^= 1
elif fault == 'gate-input':   # a gate of layer 0 reads the next bit
    p = o + 1 + w[o] + 2 * 5; w[p] += 1
else:
    sys.exit('no such fault')
open(sys.argv[3], 'wb').write(w.tobytes())
