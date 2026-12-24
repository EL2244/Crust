"""Two margins by the companion's bound: the short digests that reach the targets, and a 32-byte value left in the wider variant."""
import contextlib
import io
import sys

sys.dont_write_bytecode = True
with contextlib.redirect_stdout(io.StringIO()):
    from bound import kappa_long, kappa_short
    from variants import companion, wider

# The block proofs' errors are those of bound.py.
companion.kappa = lambda T, name, _: kappa_short(T, name) if name else kappa_long(T, name)

for name, digests in ((100, companion.DM[100]), (100, ([26, 25, 25, 26], [27] * 4)),
                      (112, companion.DM[112]), (112, ([29] * 4, [30, 30, 29, 29])),
                      (120, companion.DM[120]), (124, companion.DM[124])):
    long, short = (companion.lam(companion.SET[name], digests, "M", short=s) for s in (None, name))
    print(f"short digests {digests}: {sum(digests[0]) + 2 * sum(digests[1])} bytes; "
          f"long block proof {long}; short {short}")

LEFT = {"nothing": lambda T: 0,
        "one collision of oracle outputs, T^2 / 2^257": lambda T: T * T * 2.0 ** -257,
        "a value under h, T / 2^127.5": lambda T: T * 2.0 ** -127.5,
        "the names in statements, 2.25 T^2 / 2^256": lambda T: 2.25 * T * T * 2.0 ** -256,
        "the block proof's nodes, 4 T^2 / 2^256": lambda T: 4 * T * T * 2.0 ** -256}
for label, term in LEFT.items():
    x = max(n for n in range(1200, 1350)
            if wider(n / 10, (14, 12, 14, 12), (62, 64, 64, 64)) + term(2.0 ** (n / 10)) <= 0.5) / 10
    print(f"wider variant with {label} at 32 bytes: {x} bits")
