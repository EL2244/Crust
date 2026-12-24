"""The size of the keel's messages, the calls that it adds to the outer table."""

from shapes import BYTES_PER_CALL, SETS, TARGETS, calls, full_shape, package, tiles

print("Packages: calls, tiles of 64 calls, bytes of the three bodies")
for name in SETS:
    print(f"  {name}-bit set: {package(name)[0]}, {tiles(name)}, {package(name)[1]}")

print("Keel messages in kB (calls added to the outer table)")
for target, (err, js, g, b, _, _) in TARGETS.items():
    shapes = [full_shape(target, n) for n in (64, 1024, 8192)]
    print(
        f"  target {target}, g {g}, b {b}: "
        + ", ".join(
            f"n = {n}: J {s['j']}, {s['bytes'] / 1000:.1f} ({s['calls']})" for n, s in zip((64, 1024, 8192), shapes)
        )
    )

print(
    "Keel at n = 1024, messages and outer calls together, in kB: "
    + ", ".join(
        f"target {t}: {(s['bytes'] + BYTES_PER_CALL * s['calls']) / 1000:.1f}"
        for t in TARGETS
        for s in [full_shape(t, 1024)]
    )
)

s = full_shape(128, 1024)
t = [level[2] for level in s['levels']]
print(
    f"Symbols at n = 1024, target 128: {t[0]} of 136 bytes and {', '.join(map(str, t[1:]))} of {16 * s['j']} bytes, "
    f"{136 * t[0] + 16 * s['j'] * sum(t[1:])} bytes in all; calls of the first tag tree {s['levels'][0][5]}"
)

print("Shapes. Opening: level 0 as k, n, t, grinding; upper levels as fold bits, k, n, t (r, A* if pinned).")
print("Keel: k, N, t, e, x, then calls, subroots and depth of the tag tree; the last word's calls.")
for target in TARGETS:
    for n in 64, 1024, 8192:
        s = full_shape(target, n)
        print(f"target {target}, round error 2^-{TARGETS[target][0]}, n = {n}, tiles {s['ch']}, J = {s['j']}")
        print(f"  opening 0: {s['k0']} {s['n0']} {s['t0']} {s['g0']}")
        for i, u in enumerate(s['upper'], 1):
            print(f"  opening {i}: {u[0]} {u[1]} {u[2]} {u[3]}" + (f" ({u[5]}, {u[6]})" if u[5] else ""))
        for i, level in enumerate(s['levels'], 1):
            print(f"  keel {i}: " + " ".join(map(str, level)) + f"  rate 1/{level[1] // level[0]}")
        print(f"  last word: {calls(4 * s['j'] * s['levels'][-1][0])}")
