"""The parties of variants/_lasting_samples_full.py with faster products, for plays that take many sessions or calls."""
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for name in ("_inputs_kit", "_lasting_samples_full") for k, v in vars(importlib.import_module(name)).items() if not k.startswith("_")})

TURN = np.exp(1j * np.pi * np.arange(128) / 256)
fold = lambda x: np.fft.fft((x[..., :128] + 1j * x[..., 128:]) * TURN)
below = lambda v, top: 0 <= min(v.flat) and max(v.flat) < top


class Quick(Samples):
    """The products of Samples, with the transforms of the stored vectors kept."""

    def __init__(k, disk):
        super().__init__(disk)
        k.tags, k.keys, k.kept = functools.cache(k.tags), functools.cache(k.keys), {}

    def vec(k, label, i): return np.ascontiguousarray(fold(stream(192, RANK * DEG, label, i).reshape(RANK, DEG, 12).transpose(2, 0, 1).astype(float)).transpose(2, 0, 1))

    def dots(k, parts, x):
        F, out = k.kept.setdefault((x.ctypes.data, x.shape), []), []
        F.extend([] if F else [np.ascontiguousarray(fold(x.astype(float)).transpose(2, 1, 0))])
        for label, at, n in parts:
            for i in range(at // DEG, -(-(at + n) // DEG)):
                y = np.fft.ifft((k.vec(label, i) @ F[0]).transpose(1, 2, 0)) * TURN.conj()
                y = np.concatenate([y.real, y.imag], -1)[..., max(at - i * DEG, 0):at + n - i * DEG]
                assert abs(y - np.rint(y)).max() < 0.2
                words, carry = np.zeros((*y.shape[1:], 16), np.uint16), 0
                for e, limb in enumerate(np.rint(y).astype(np.int64)):
                    carry = carry + limb
                    words[..., e], carry = carry & 65535, carry >> 16
                words[..., 12:] = carry[..., None].view(np.uint16)
                raw = words.tobytes()
                out.append(np.array([int.from_bytes(raw[e:e + 32], "little", signed=True) % Q2 for e in range(0, len(raw), 32)], object).reshape(y.shape[1:]))
        return np.concatenate(out, 1)

    def agrees(k):
        slow, part = Samples(k.disk), [(b"a label", 250, 50)]
        return (k.dots(part, k.keys(1, 0)) == slow.dots(part, slow.keys(1, 0))).all()
