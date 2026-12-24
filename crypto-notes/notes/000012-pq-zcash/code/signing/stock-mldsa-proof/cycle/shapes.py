# The bits of every round for the shapes of ml in src/ml.rs: with a seeded last level by the script of the ring proofs,
# and at the cube-root radius by short-proofs/self-verifying-proof-coding/rounds.py.
import importlib.util
import os

here = os.path.dirname(os.path.abspath(__file__))


def load(path):
    spec = importlib.util.spec_from_file_location("m", os.path.join(here, "../../..", path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ring, rounds = load("shared/ring-proofs/shapes.py"), load("short-proofs/self-verifying-proof-coding/rounds.py")
ring.SHAPES = {
    "81 kB, form Y": (10, 15, 252, [(6, 11, 50, 16), (4, 10, 21, 14)], (39, 438, 2)),
    "81 kB, form X": (11, 15, 336, [(6, 12, 46, 16), (4, 10, 22, 14)], (49, 547, 4)),
}
for name in ring.SHAPES:
    ring.report(name)
for name, s in (("Y", "10,52,1,0,0,1,252,6,9,99,12,4,8,60,14"), ("X", "11,52,1,0,0,1,332,6,9,105,16,4,10,49,14")):
    print(f"128 kB, form {name}: least round", rounds.cert(s, "cube"))
