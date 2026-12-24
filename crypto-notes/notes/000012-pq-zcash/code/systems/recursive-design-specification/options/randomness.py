"""Time to draw one attempt's true randomness from the operating system, median of nine draws."""

import os, statistics, time

for name, size in (("81 kB variant", 25_653_744), ("128 kB variant", 66_800_112)):  # from options.out
    times = []
    for _ in range(9):
        start = time.perf_counter()
        os.urandom(size)
        times.append(time.perf_counter() - start)
    print(f"{name}: {size / 1e6:.1f} MB in {statistics.median(times):.2f} s")
