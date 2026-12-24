# how many lanes one payment group reaches in one wait (pages of two lanes), alone or beside an aged co-input; chain
# (U0,A,U1,B), each input picks one of the four sums
import itertools


def best(co):
    b = 0
    src = [2, 1, 2, 1]
    for keys in itertools.product('ox', repeat=4):
        for J in itertools.product((0, 1), repeat=3):
            acc = [(keys[0], src[0], 0)]
            ok = True
            for i in (1, 2, 3):
                if J[i - 1]:
                    if acc[-1][0] != keys[i]:
                        ok = False
                        break
                    acc.append((keys[i], acc[-1][1] + src[i], 1))
                else:
                    acc.append((keys[i], src[i], 0))
            if not ok:
                continue
            for p, q in itertools.permutations(range(4), 2):
                # the co-input needs a lane
                if acc[p][0] == 'o' and (not co or (acc[q][0] == 'x' and q % 2)):
                    b = max(b, acc[p][1])
    return b


print('alone', best(0), 'beside an aged co-input', best(1))
L = [2]
for d in range(4):
    L.append(2 + 2 * L[-1])
print('lanes by waits', L, 'carriers at 8 lanes', -(-(8 - 2) // 2))
print('unit calls', 1 + 2 + 1 + 3 + 1 + 40 + 1, 'page', 4 + 3 + 1 + 3)
# upload at K = 128, by the size model of half_step_fit.py: two citations and the posting, at four rows a call, and one
# more level a read for each doubling of the segments in a table (2 at year 20, 8 at year 80)
for lap in (1, 2, 3):
    g = 14 + 2 * 128 * (23 + lap) / 16 + (2 * 49 + 11) * 4 / 64
    print('segments', 2**lap, 'upload kB', round(92.5 + 0.0836 * g + 31.2))
