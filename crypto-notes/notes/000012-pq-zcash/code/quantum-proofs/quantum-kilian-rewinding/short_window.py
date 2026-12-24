# Control on the resolution. One state reads one of N places uniformly; cut the window n by a factor and run the whole
# Fill.
import numpy as np, fill

k0 = fill.kern
z = 0.5
for N in (2, 4, 6):
    row = []
    for f in (1, 8, 32, 128, 512):
        fill.kern = lambda ev, n1, n, C: k0(ev, n1, max(2, n // f), C)
        st = fill.fill(
            np.ones((1, 1)), np.ones((N, 1)) / np.sqrt(N), np.ones(N, bool), [{p: 0} for p in range(N)], N, 1, z, 1
        )
        row.append((1 - sum(np.real(r[0, 0]) * len(tb) / N for tb, r in st.items())) / z)
    print('N', N, 'loss/zeta at n/1, n/8, n/32, n/128, n/512:', np.round(row, 3), flush=True)
