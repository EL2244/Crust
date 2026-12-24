"""Gyre on a log: two processes of one party when all T dealings count.

Run: python3 randomness-gyre-twins-at-t.py
Dropped: rule D13 of specs/gyre-async.md (a process whose dealing does not count falls silent). At m = T = 17 and f = 8
each dealing counts, so the second process holds its own points of dealing 1 and of dealing 2. It squares a + i^g delta,
with one delta a row, and its zeros in box M (M1) differ too. They lie at place ((g - 1) f + i' - 1) C + u of dealing 2
(A7 of specs/gyre-async-bytes.md), so their errors grow by the factor i along a row of that dealing.
The attacker holds f kings with their points. It sees the vectors of both processes, the opened squares and psi.
Links and proofs are ideal. C is the count of columns of the step, 86,088 B / 9 rounded up for B attempts a session. The play
needs a C that 3 divides, as at B = 18, and it reads the values of one attempt.
Controls: B = 17, where C is coprime to f + 1 = 9, and a second process that keeps the counted dealing 1.
"""
from _gyre_model import *

F, Y = 8, 9
PARTIES = list(range(1, 2 * F + 2))


def det3(M):
    minor = lambda a, b: (M[:, 1, a] * M[:, 2, b] - M[:, 1, b] * M[:, 2, a]) % Q
    return (M[:, 0, 0] * minor(1, 2) - M[:, 0, 1] * minor(0, 2) % Q + M[:, 0, 2] * minor(0, 1)) % Q


def play(i, columns, same_dealing, seed):
    rng = np.random.default_rng(seed)
    key, corrupt = Key(rng), [k for k in PARTIES if k != i][-F:]
    rows = -(-BITS // Y)
    rows += -rows % 3
    places = [0, i] + corrupt

    def deal():
        co = rng.integers(0, Q, (F + 1, rows))
        return {x: sum(pow(x, d, Q) * co[d] % Q for d in range(F + 1)) % Q for x in places}

    dealt = {k: deal() for k in PARTIES}
    other = dealt[i] if same_dealing else deal()
    point = {x: extract({k: dealt[k][x] for k in PARTIES}, PARTIES, Y) for x in places}
    second = extract({k: (other if k == i else dealt[k])[i] for k in PARTIES}, PARTIES, Y)
    r = root(point[0] * point[0] % Q)
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((point[0] == r).astype(np.int64))).run(b"approved")
    power_of_i = np.array([pow(i, g, Q) for g in range(2 * Y + 1)])
    zero, error = rng.integers(0, Q, (rows, Y)), np.zeros((rows, Y), dtype=np.int64)
    zero[:, 0] = 0
    for g in range(1, Y):
        for j in range(1, F + 1):  # each row of dealing 2 has an error of its own at the second process
            place = ((g - 1) * F + j - 1) * columns + np.arange(rows)
            row = place // Y - place[0] // Y
            error[:, g] = (error[:, g] + power_of_i[j] * (rng.integers(0, Q, row[-1] + 1)[row] * power_of_i[place % Y] % Q)) % Q
    V = np.array([[pow(k, g, Q) for g in range(Y)] for k in corrupt])
    sent = lambda p, z: ((p * p % Q).reshape(rows, Y) + z) % Q @ V.T % Q
    difference = (sent(second, zero + error) - sent(point[i], zero)) % Q

    # The f kings fix the differences e_g of a column up to a multiple of P, the polynomial that vanishes at them, and
    # e_0 has no zero. So alpha_g = e_g - rho_g e_0 is known, with rho = P / P(0).
    w = lagrange([0] + corrupt, i)
    base = (sum(w[j + 1] * point[x] % Q for j, x in enumerate(corrupt)) % Q).reshape(rows, Y)
    step = (w[0] * r % Q).reshape(rows, Y)
    back = np.stack([solve(V[:, :F], unit)[0] for unit in np.eye(F, dtype=np.int64)], 1)
    e = np.concatenate([difference @ back.T % Q, np.zeros((rows, 1), dtype=np.int64)], 1)
    P = np.array([1])
    for k in corrupt:
        P = (np.append(0, P) - k * np.append(P, 0)) % Q
    rho = P * pow(int(P[0]), -1, Q) % Q
    alpha, square = (e - e[:, :1] * rho) % Q, (rho - power_of_i[2 * np.arange(Y)]) % Q
    slope = lambda u, g, s0, s: 2 * (((base[u, 0] + s0 * step[u, 0]) % Q * rho[g] - (base[u, g] + s * step[u, g]) % Q * power_of_i[g]) % Q) % Q

    # If 3 divides C, no row of dealing 2 ends between columns u and u + 1 for u = 0 or 1 mod 3. Then i alpha(u) - alpha(u + 1)
    # holds no error of the zeros. It is linear in delta, delta' and delta'^2 - i delta^2, for each choice of signs.
    S, guess = all_signs(8), np.zeros((rows, Y), dtype=np.int64)
    for u in [x for x in range(rows - 1) if x % 3 != 2]:
        M, y = np.zeros((256, 3, 3), dtype=np.int64), np.zeros((256, 3), dtype=np.int64)
        for t, g in enumerate((1, 2, 3)):
            M[:, t, 0], M[:, t, 1] = -i * slope(u, g, S[:, 0], S[:, 2 + 2 * t]) % Q, slope(u + 1, g, S[:, 1], S[:, 3 + 2 * t])
            M[:, t, 2], y[:, t] = square[g], (i * alpha[u, g] - alpha[u + 1, g]) % Q
        scale, x = inverse(det3(M)), []
        for t in range(3):
            moved = M.copy()
            moved[:, :, t] = y
            x.append(det3(moved) * scale % Q)
        found = []
        for h in np.flatnonzero((x[1] * x[1] - i * (x[0] * x[0] % Q) - x[2]) % Q == 0):
            here, there = [S[h, 0], S[h, 2], S[h, 4], S[h, 6]], [S[h, 1], S[h, 3], S[h, 5], S[h, 7]]
            for g in range(4, Y):
                gap = lambda s, s2: (alpha[u + 1, g] - i * alpha[u, g] + x[1][h] * slope(u + 1, g, S[h, 1], s2)
                                     - i * x[0][h] % Q * slope(u, g, S[h, 0], s) + x[2][h] * square[g]) % Q
                fit = [(s, s2) for s in (1, -1) for s2 in (1, -1) if gap(s, s2) == 0]
                if len(fit) != 1:
                    break
                here.append(fit[0][0])
                there.append(fit[0][1])
            else:
                found.append((here, there))
        if len(found) == 1:
            guess[u], guess[u + 1] = np.array(found[0][0]) == 1, np.array(found[0][1]) == 1
    return key_from_nonce(key, nonce_from_bits(guess.reshape(-1)), psi, c, rng)


columns = lambda attempts: -(-86088 * attempts // Y)
for i in (1, 9, 17):
    report("event", f"party {i} doubled, 18 attempts, {columns(18)} columns: forgery", play(i, columns(18), False, 1))
    report("control", f"party {i} doubled, 17 attempts, {columns(17)} columns", play(i, columns(17), False, 1))
    report("control", f"party {i} doubled, 18 attempts, one dealing 1", play(i, columns(18), True, 1))
