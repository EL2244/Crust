"""Bytes of the pooled pick with MACs from vector OLE, one key per pool.

Run: python3 pooled_vole_costs.py   (seconds)
Kits, prices and rows are those of pooled_pick_costs.py; the lengths R and envelopes are read from its output. A pool ends with its batch, or at the 128 ciphertexts
and 240 pairs. Only the columns for form E keep the session of that script, 176 ciphertexts and 192 products. The cap on pairs binds no row.
The MB before the first signature hold the Commit of all nonces of the pool, which is also shown apart, and the rounds after the message hold no Commit.
Controls: the rows must return its bytes in both forms within 1.2%, the count of a start and of a batch must return the 1.00 MB and 123 kB printed for one start and one batch within 3%,
each pool must lie within the caps, and the whole batch of the row 65, 17 of 25 must pass them.
"""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
text = (here / "pooled_pick_costs.py").read_text()
assert text.count("np.array([176, 192])") == 1
exec(text.split("\n\nok = True")[0].replace("np.array([176, 192])", "np.array(price.session)"))
exec("F65, F87" + text.split("F65, F87", 1)[1].split("FAST =")[0])
out = (here / "pooled_pick_costs.out").read_text()
LENGTH = {(136, 15): 1114111, (136, 16): 2228221, (136, 17): 4456433, (260, 14): 1064933, (260, 15): 2129903, (260, 16): 4259837}
CAPS, OLD, FIT = (128, 240), (176, 192), []      # ciphertexts and pairs of one session, by the caps of a pool and in pooled_pick_costs.py
price.session = OLD


def start(trees, bits=216, size=9, degree=3, digit=1):
    """Bytes of one start, both ends together. digit: bits of the key per column."""
    cols = -(-bits // digit)
    return cols * ((degree + 1) * trees + degree) * size + (cols + 1) * degree * size + 32 + bits * (4 + 1 / 8) + (digit > 1) * cols * (64 * digit + 128)


def batch(trees, depth, size=9, degree=3):
    return trees * (64 * depth + degree * size + size + 2 * degree * size + depth * (4 + 1 / 8)) + 200


def values(fmt, r, a0, p, K, levels, block, quick, short, t):
    """Values with a MAC per signature: those of the kits, and three keys for each kit of the travelling check."""
    n = price(fmt, r, a0, p, K, 4, 0.0, short, t, block, levels, quick)[2]
    return price.each[2] + 3 * quick * (n + a0 / p * (sum(x - 1 for x in levels) + 1))


def held(pool, c, more):
    """Ciphertexts and pairs that a pool takes, on the counts of the last call of price. more: further ciphertexts."""
    return (pool * np.array(price.each[:2]) + counts("squares", c)) / 16384 + np.array([more, 0])


def capped(c, more, *args, **kw):
    """price() on a session within the caps of a pool, which also hold the further ciphertexts."""
    price.session = (CAPS[0] - more, CAPS[1])
    x = price(*args, **kw)
    price.session = OLD
    FIT.append(all(held(x[5], c, more) < np.array(CAPS) + 1e-6))
    return x


def row(i, trees=136, digit=8):
    name, fmt, widths, var, rests, short, t, first, second, K = LINES[i]
    m = re.search(re.escape("  %s (%d, %d): " % (name, first, second)) + r"\S+ \d+, (\d+),.*? \| (\d+);.*? \| (\d+);.*\n +envelope ([\d.]+)", out)
    r, a0, p, lv = float(m[1]), float(m[4]), passes(fmt, first, second), [2] * int(np.log2(K))
    need = values(fmt, r, a0, p, K, lv, 1, False, short, t)
    depth = next(d for (w, d), n in sorted(LENGTH.items()) if w == trees and (n - 8500) / need >= 700)
    whole = (LENGTH[trees, depth] - 8500) / need
    base = capped(0.0, 1, fmt, r, a0, p, K, 4, 0.0, short, t, 1, None, False, pool=whole)
    full = held(whole, 0.0, 1)
    extra = ((t - 1) * ((start(trees, digit=digit) if digit else 0) + batch(trees, depth)) + 16384 * UP) / base[5] / 1e3      # with one ciphertext for the four masks
    check = (price(fmt, r, a0, p, K, 4, 4.6 * (t - 1) / 16, short, t)[0] / float(m[2]), price(fmt, r, a0, p, K, 4, None, short, t)[0] / float(m[3]))
    form_e = price(fmt, r, a0, p, K, 4, None, short, t, 1, None, False)
    return dict(name=name, sent=base[0] + extra, got=base[1] + extra, pool=base[5], depth=depth, need=need, e=form_e, check=check, t=t, whole=whole, full=full, online=base[4], commit=base[2] * base[5] * (352 * fmt.k + 64) / 1e6, work=0.78 * (t - 1) * LENGTH[trees, depth] / 122848)


ok = abs(start(136, 220, 5.5, 5) / 1.00e6 - 1) < 0.03 and abs(batch(136, 12, 5.5, 5) / 123e3 - 1) < 0.03
print("control: a start %.2f MB, printed 1.00; a batch %.0f kB, printed 123" % (start(136, 220, 5.5, 5) / 1e6, batch(136, 12, 5.5, 5) / 1e3))
print("1. Rows: depth, signatures of a pool, values per signature | kB sent; received | form E | with no start | MB sent before the first signature, Commit among them | starts on bits | 260 trees | core-seconds of the trees")
for i in (0, 1, 2, 3, 4, 5, 11, 9):
    r = row(i)
    ok = ok and all(abs(x - 1) < 0.012 for x in r["check"])
    print("  %s: %d, %.0f, %.0f | %.0f; %.0f | %.0f; %.0f | %.0f | %.0f, %.1f | %.0f | %.0f | %.0f" % (r["name"], r["depth"], r["pool"], r["need"], r["sent"], r["got"], *r["e"][:2], row(i, digit=0)["sent"], (r["sent"] - r["online"]) * r["pool"] / 1e3, r["commit"],
                                                                                      row(i, digit=1)["sent"], row(i, 260)["sent"], r["work"]))
r = row(3)
ok = ok and r["full"][0] > CAPS[0] and r["pool"] < r["whole"]
print("control: the whole batch of %s, for %.0f signatures, takes %.0f ciphertexts and %.0f pairs, over the cap of 128" % (r["name"], r["whole"], *r["full"]))
ok = ok and all(FIT) and len(FIT) == 33
print("control: %d of %d pools lie within 128 ciphertexts and 240 pairs" % (sum(FIT), len(FIT)))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
