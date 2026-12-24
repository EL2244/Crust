# evaluates the rough model of the lattice terms (Section 4, Appendices B and D) and the term for derived keys and seeds, as base-2 logarithms
# The model takes an advantage to be running time divided by a core-SVP cost. The block sizes are those of block_size.out.
from math import log2, sqrt

b, b1 = 813, 350
C, Cq, C1 = 0.292 * b, 0.265 * b, 0.292 * b1


def end(f):  # log2 of the number of queries at which f reaches 1
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2**mid) < 1 else (lo, mid)
    return lo


def root(Q, nC, calls):  # the senders' term under the root in Theorem 6; a query counts twice, in number and in depth
    Q = d = 2 * Q
    return 2 * sqrt((2 * d + 1) * nC * (calls + Q * Q) / 2**Cq)


print('core-SVP costs: block size %d classical %.2f, quantum %.2f; block size %d classical %.2f' % (b, C, Cq, b1, C1))
for k in 64, 40:  # n_W = D = D_1 = n_C = N, Q_T = N^2, one step for each call
    N = 2.0**k
    T = N * N
    print('counts 2^%d' % k)
    print(
        '  Theorem 3, lattice terms: per step %.2f, floor %.2f; floor with the senders at five samples %.2f'
        % (log2(2 * N) - C, log2(2 * N * T) - C, log2((N + N * N) * T) - C)
    )
    print(
        '  Theorem 6, senders under the root: floor %.2f, end %.2f; end with a search of 4Q cells at each call %.2f'
        % (log2(root(0, N, T)), end(lambda Q: root(Q, N, T)), end(lambda Q: root(Q, N, T * (1 + 4 * Q))))
    )
    print(
        '  Theorem 7, five-sample term: floor %.2f, or %.2f at a cost of 2^128'
        % (log2(9 * N * T) - C1, log2(9 * N * T) - 128)
    )
print('Theorem 6, senders under the root, one challenge: end %.2f' % end(lambda Q: root(Q, 1, 1)))
print(
    'Theorem 7, one wallet with 2^20 addresses: factor %.2f, steps to reach 1 %.2f'
    % (log2(8 * 2**20 + 1), C1 - log2(8 * 2**20 + 1))
)
for k in 64, 40:  # n secrets of 128 bits
    n, p = 2.0**k, 2.0**-128
    quantum = lambda Q: 4 * sqrt((2 * Q + 1) * 2 * Q * n * p) + n * n * p
    print(
        '2^%d secrets of 128 bits: floor %.2f, per classical query %.2f, quantum end %.2f'
        % (k, log2(n * n * p), log2(n * p), end(quantum))
    )
