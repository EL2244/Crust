"""How often a session with no test fails at the hint, against the deviation g of all noise beside c t0.

The commitment is uniform and steered by 16 offsets, as in Nilas. The table GAP of _majority_rows.py is this output.
Run: python3 majority_gap.py
"""
import numpy as np

Q, G2 = 8380417, 261888
TW = np.exp(1j * np.pi * np.arange(256) / 256)
val = lambda x: np.fft.ifft(x * TW, axis=-1) * 256
coef = lambda v: (np.fft.fft(v, axis=-1) / 256 * np.conj(TW)).real


def low_bits(w):
    r = w % (2 * G2)
    r = np.where(r > G2, r - 2 * G2, r)
    return np.where(w - r == Q - 1, r - 1, r)


def rate(g, offsets=16, n=12000, draws=4):
    rng, bad = np.random.default_rng(g + offsets), 0
    radius = 2.4 * np.sqrt(g * g + 49 * 2**26 / 12)
    for _ in range(n // 100):  # a new key and matrix for each 100 sessions
        a = rng.integers(0, Q, (6, 256))
        shift = np.array([np.concatenate([-a[:, 256 - k:], a[:, : 256 - k]], axis=1) for k in range(offsets)])
        low = low_bits((rng.integers(0, Q, (100, 1, 6, 256)) + shift[None]) % Q)
        score = (np.maximum(0, radius - G2 + np.abs(low)).astype(np.float32) ** 2).sum((2, 3))
        low = low[np.arange(100), score.argmin(1)]
        c = np.zeros((100, 256))
        np.put_along_axis(c, np.argsort(rng.random((100, 256)), axis=1)[:, :49], rng.choice([-1.0, 1.0], (100, 49)), axis=1)
        base = low + coef(val(c)[:, None] * val(rng.integers(-4095, 4097, (6, 256)))[None])
        for _ in range(draws):
            v = base + rng.normal(0, g, base.shape)
            bad += (((v > G2) | (v <= -G2)).sum((1, 2)) > 55).sum()
    return 100 * bad / (n * draws)


if __name__ == "__main__":
    print("g, failed sessions in percent")
    for g in (4000, 7000, 9000, 10000, 11000, 12000, 13000, 14000, 15000, 16000, 18000):
        print(g, f"{rate(g):.3f}", flush=True)
    one = rate(11780, 1, 4000)
    print(f"control: one offset at g = 11780 gives {one:.1f}, within 1.5 of the 12.6 of short-keys/failures.out (3,000 sessions, one deviation 0.6)")
    assert abs(one - 12.6) < 1.5
