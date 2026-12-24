# counter_mutant.py prefix|free|wide in out : gives one call of a circuit file the oracle's prefix, or frees its counter,
# or makes the blocks wide, adds one, and reads only its word 190, an output
import array, sys
v = array.array('Q', open(sys.argv[2], 'rb').read())
p = 8
for q in range(64):
    rows, entries = v[p], v[p + 1]
    ends, e = [0, *v[p + 2:p + 2 + rows]], p + 2 + rows
    for r in range(rows if q % 32 == 3 else 0):
        row = range(e + 4 * ends[r], e + 4 * ends[r + 1], 4)
        counter = [i for i in row if v[i] & 255 == 166]
        one = [i for i in row if v[i] == v[1] << 8 | 168]
        message = [i for i in row if 168 < v[i] & 255 < 176 and v[i] >> 8 > v[1]]
        if sys.argv[1] == 'wide' and len(row) > 3 and message and q > 32:
            v[3], v[message[0]], v[2], v[7] = 46, v[2] << 8 | 190, v[2] + 1, v[7] + 1
            sys.exit(open(sys.argv[3], 'wb').write(v.tobytes()) and 0)
        if counter and one and sys.argv[1] != 'wide':
            j = next(j for j in (1, 2, 3) if v[counter[0] + j])
            if sys.argv[1] == 'prefix':
                v[one[0] + j] ^= 4 << 54
            else:
                v[counter[0] + j] = v[one[0] + j] = 0
            sys.exit(open(sys.argv[3], 'wb').write(v.tobytes()) and 0)
    p = e + 4 * entries
sys.exit('no call to alter')
