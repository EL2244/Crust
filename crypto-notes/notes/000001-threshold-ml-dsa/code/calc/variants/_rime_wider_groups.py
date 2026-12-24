"""The rows of group estimates, as code/rime-wider/src/params.rs stores them (specs/rime-wider.md, section 10)."""
import re
from math import comb, exp, lcm
from pathlib import Path


def rows():
    """For each row: K, V, hid, M, the variances of the whole key, and the key check's nom (on unscaled rests), tilt and bound."""
    text = (Path(__file__).resolve().parents[2] / "rime-wider" / "src" / "params.rs").read_text()
    body = text[text.index("const OWN_GROUPS"):]
    body = re.sub(r"//.*", "", body[body.index("= [") + 3:body.index("\n];")])
    out = {}
    for r in re.findall(r"\[([^\]]*)\]", body):
        x = [int(v) for v in r.split(",") if v.strip()]
        t, n, L = x[0], x[1], lcm(*range(1, min(x[0], x[1] - x[0] + 1) + 1))
        out[t, n] = dict(t=t, n=n, K=x[10], V=x[11], hid=x[12], M=exp(x[13] / (64 * L * L * x[11])),
                         key=[comb(n, t - 1) * v / 256 for v in x[6:8]], nom=x[14] / L ** 2, tilt=x[15], bound=-x[16] / 2 ** 30)
    return out
