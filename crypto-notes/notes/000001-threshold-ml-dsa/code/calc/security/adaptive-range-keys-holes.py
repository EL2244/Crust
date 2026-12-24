#!/usr/bin/env python3
# Range keys with history leaks: four dealers, guessed among (f+1) C(f+3,3) choices, meet the key and every nonce and avoid C.
# Use: python3 adaptive-range-keys-holes.py
# Expected: "four suffice True" for each N; the control (three dealers at most) prints False for some N.
import itertools

def works(p, f, picks):
    D = f + 1
    for C in itertools.combinations(range(p), f):
        for a0 in range(p):
            if a0 in C: continue   # a0 is the first key dealer outside C; the key dealers are any D of the p
            ok = False
            for lost in itertools.product(range(f + 1), repeat=picks - 1):
                if sum(lost) > f: continue
                H, a = [a0], a0
                for l in lost:
                    if a + D >= a0 + p: break   # the windows are already met
                    a += D - l; H.append(a % p)
                if not set(H) & set(C) and all(any((s + x) % p in H for x in range(D)) for s in range(p)): ok = True; break
            if not ok: return False
    return True

for N in (4, 5, 6, 7, 9, 10, 13):
    f = (N - 1) // 3
    print("N", N, "four suffice", all(works(p, f, 4) for p in range(f + 1, N + 1)), "control with three", all(works(p, f, 3) for p in range(f + 1, N + 1)))
