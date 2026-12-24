"""The procedures that are timed separately, and the classes of their secrets and of those of whole calls (tools/ct/inputs.py)."""
import functools, hashlib, importlib.util, os
import numpy as np
import inputs

Q = 8380417


def load(set):
    """../../code/ref for one parameter set."""
    os.environ["SET"] = set
    spec = importlib.util.spec_from_file_location("ref" + set, os.path.dirname(os.path.abspath(__file__)) + "/../../code/ref/mldsa.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ref = {set: load(set) for set in ("44", "65", "87")}.get


def procedures(set):
    """operation: (procedure, arguments, script of reveals).  A number is a public value, - an output, and matrix, ramp and public are fixed
    public arrays.  Any other word is a secret and names its classes below.  *n gives a length that the signature leaves open."""
    F = ref(set)
    p = {
        "keccak_f": "state", "shake256_3": "seed*32 seed*32 public*64 -*64",
        "bounded": "- bytes", "pack_s": f"{F.S_BITS} -*{32 * F.S_BITS} eta*256", "pack_t": "13 -*416 low*256", "split": "- poly",
        "secrets": "- packed_s", "unpack13": "-*256 packed_t*416", f"unpack{F.Z_BITS}": f"-*256 bytes*{32 * F.Z_BITS}",
        "ffrom": "4096 low*256", "fadd": "poly*256 poly*256", "fntt": "poly", "frow": "- matrix poly", "backward": "loose",
        "fcmul": "-*256 t_hat*256 c_hat", "famul": "- matrix poly", "mask": "0 - seed", "commit_to": "0 - - - matrix public seed",
        "take16": "count gap place ramp", "fplaces": "- stream ramp", "pick16": "place digit ramp", "put16": "place sign digit ramp",
        "hidden_ball": "- challenge",
        "tops": "- round", "lowfails": "round", "lows_joint": "round - s_hat c_hat",
        "out5": f"{F.BETA + 1} {2 * F.GAMMA1 - F.BETA - 1} answer", "answer_joint": "mask lifted",
        "far": "hint", "differ": "high high", "total": "bit", "hinted": "- round t_hat c_hat", "finish": "- answer bit",
        "quiet_pass": "0 - matrix s_hat t_hat public seed", "quick_pass": "0 - matrix s_hat t_hat public seed",
        "quiet_refused": "260 - matrix s_hat t_hat public seed",
    }
    if F.SET == 44:
        p |= {"wrap44": "high", "pack_w": "6 -*192 high*256"}
    name = lambda op: "pack" if op.startswith("pack") else op.replace("refused", "pass")
    script = {"bounded": "p", "finish": "zh", "quiet_pass": "1czh", "quick_pass": "c111zh", "quiet_refused": "0"}
    return {op: (name(op), args.split(), script.get(op, "")) for op, args in p.items()}


def words(f, width):
    return lambda: (np.asarray(f(), np.int64) % 256 ** width).astype(f"<u{width}").tobytes()


def near(edges, count, r):
    """Coefficients within one of these values, all at one of them or mixed."""
    c = {f"near-{e}": lambda e=e: [(e + r.randint(-1, 1)) % Q for _ in range(count)] for e in edges}
    c["near-any"] = lambda: [(r.choice(edges) + r.randint(-1, 1)) % Q for _ in range(count)]
    return {k: words(f, 4) for k, f in c.items()}


def mapped(c, f, width=4):
    """Classes of vectors, sent through f."""
    return {k: lambda g=g: f(np.frombuffer(g(), f"<i{width}").astype(np.int64)) for k, g in c.items()}


@functools.cache
def challenges(set):
    """SampleInBall seeds sorted by what their streams do, keeping the 64 most extreme of 20,000 at each end."""
    F, rows = ref(set), []
    for n in range(20000):
        seed = hashlib.shake_256(n.to_bytes(4, "little")).digest(F.CT_LEN)
        s, i, t, places = hashlib.shake_256(seed).digest(F.BALL_BYTES), 256 - F.TAU, 8, []
        while i < 256:
            if s[t] <= i:
                places.append(s[t])
                i += 1
            t += 1
        signs = bin(int.from_bytes(s[:8], "little") % 2 ** F.TAU).count("1")
        rows.append((seed, dict(read=t, signs=signs, places=sum(places), repeats=F.TAU - len({*places}))))
    out = {}
    for k in rows[0][1]:
        rows.sort(key=lambda x: x[1][k])
        out |= {k + "-low": [x[0] for x in rows[:64]], k + "-high": [x[0] for x in rows[-64:]]}
    return out


def classes(set, op, name, size, r):
    F, kind = ref(set), name.rstrip("0123456789").lower()
    V = lambda low, high, width=4, count=0: inputs.vectors(low, high, count or size // width, width, r)
    n, g = size // 4, F.GAMMA2
    ntt = lambda a: F.ntt(a.reshape(-1, 256)).astype("<u4").tobytes()
    if kind == "state":
        return inputs.octets(size, r) | {"small-words": V(0, 255, 8)["random"], "two-words": V(0, 2 ** 32, 8)["ends"]}
    if kind == "seed":  # it is hashed at once
        return {k: f for k, f in inputs.octets(size, r).items() if k in ("random", "fixed", "0", "-1", "one-bit")}
    if kind == "poly":
        return V(0, Q - 1) | {"short": mapped(V(-F.ETA, F.ETA), lambda a: (a % Q).astype("<u4").tobytes())["random"]}
    if kind == "round":
        return V(0, Q - 1) | near([g, g - F.BETA, g + 1 + F.BETA, 2 * g, Q - 1 - g, Q - 1], n, r)
    if kind == "hint":
        return V(0, Q - 1) | near([g, Q - g], n, r) | {"random": mapped(V(-g // 2, g // 2), lambda a: (a % Q).astype("<u4").tobytes())["random"]}
    if kind == "answer":
        return V(0, 2 * F.GAMMA1 - 1) | near([F.BETA, F.GAMMA1, 2 * F.GAMMA1 - F.BETA], n, r)
    if kind == "mask":
        return mapped(V(1 - F.GAMMA1, F.GAMMA1), lambda a: (a % Q).astype("<u4").tobytes())
    if kind == "lifted":  # c s1 + 2^11 c s2 and an offset
        return mapped(V(-F.BETA, F.BETA, count=2 * n), lambda a: (2098176 + a[:n] + 2048 * a[n:]).astype("<u4").tobytes())
    if kind == "packed_s":
        return mapped(V(0, 2 * F.ETA, count=256 * (F.K + F.L)), lambda a: F.pack(a, F.S_BITS))
    if kind == "packed_t":
        return mapped(V(0, 8191, count=8 * size // 13), lambda a: F.pack(a, 13))
    if kind == "s_hat":  # s1 + 2^11 s2, then the rest of s2
        m = 256 * F.L
        return mapped(V(-F.ETA, F.ETA, count=n + m), lambda a: ntt(np.concatenate([a[:m] + 2048 * a[m:2 * m], a[2 * m:]])))
    if kind == "t_hat":
        return mapped(V(-4095, 4096), ntt)
    if kind == "c_hat":
        def ball(places, signs):
            c = np.zeros(256, np.int64)
            c[places] = signs
            return ntt(c)
        any, signs, fixed = lambda: r.sample(range(256), F.TAU), lambda: r.choices((-1, 1), k=F.TAU), r.sample(range(256), F.TAU)
        return {"random": lambda: ball(any(), signs()), "plus": lambda: ball(any(), 1), "minus": lambda: ball(any(), -1), "fixed": lambda: ball(fixed, 1),
                "first": lambda: ball(list(range(F.TAU)), signs()), "last": lambda: ball(list(range(256 - F.TAU, 256)), signs())}
    if kind == "challenge":
        return classes(set, op, "seed", size, r) | {k: lambda v=v: r.choice(v) for k, v in challenges(set).items()}
    if kind == "stream":
        return V(0, 255, 1) | {"near-bound": V(250 - F.TAU, 255, 1)["random"], "rising": lambda: bytes((i + r.randrange(4)) % 256 for i in range(size))}
    if kind == "count":  # 64 more if the byte is refused
        return inputs.integers(F.TAU, 8, r) | {"refused": lambda: r.randrange(64, 65 + F.TAU).to_bytes(8, "little")}
    if kind in ("gap", "place") and size == 8:
        return inputs.integers(257, 8, r)
    if kind == "sign":
        return {k: lambda v=v: r.choice(v).to_bytes(8, "little") for k, v in (("random", (1, 2)), ("1", (1,)), ("2", (2,)))}
    if kind == "digit":
        return V(0, 2, 2) | {"random": words(lambda: [r.choice((1, 2)) if r.random() < F.TAU / 512 else 0 for _ in range(256)], 2)}
    if kind == "bit":
        width = 1 if op == "finish" else 4
        return V(0, 1, width) | {"random": words(lambda: [r.random() < F.OMEGA / 512 / F.K for _ in range(size // width)], width)}
    high = {"loose": 2 * Q - 1, "eta": 2 * F.ETA, "low": 8191, "high": F.M - 1}
    return V(0, high[kind]) if kind in high else V(0, 256, 2) if kind == "place" else None
