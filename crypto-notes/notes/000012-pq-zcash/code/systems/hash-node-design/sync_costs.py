"""Times of Section BS.4: the step counts of schedule.py, priced by measured times."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    SCHEDULE = run_path(str(Path(__file__).with_name("schedule.py")))
due, YEAR = SCHEDULE["due"], SCHEDULE["EPOCHS_PER_YEAR"]

# Times measured on one core. Every step is priced as the slowest kind.
TIMES = dict(line.split("\t") for line in
             Path(__file__).with_name("prototype").joinpath("times/sync.out").read_text().splitlines())


def measured(key):
    return float(TIMES[key])


MN, PAGES = 64, 8
UNIT = {"small": 13, "large": 10}


def online(m, un, years=10):
    """Steps per year for a wallet that syncs at the end of every unit."""
    units = int(years * YEAR / un)
    return sum(due(m, 0, n, n + 1) for n in range(units)) / years


def rebuild(m, un, years):
    low = int(years * YEAR / un)
    return due(m, 0, 0, low), due(m, 0, 0, low + 1)


def ready(inputs):
    return -(-inputs // 4) + 1


for name in ("small", "large"):
    un, rho = UNIT[name], measured(f"{name}.path.ms") / 1e3
    STEP = max(measured(f"{name}.step.{k}.ms") for k in ("flat", "mg", "tail", "arr")) / 1e3
    catch = [(s + ready(8)) * STEP + 8 * YEAR * rho for s in rebuild(1, un, 1)]
    lone = [(s + ready(1)) * STEP + YEAR * rho for s in rebuild(1, un, 1)]
    page = online(1, un) * STEP
    full = online(PAGES, un) * STEP
    ten = rebuild(PAGES, un, 10)
    print(f"{name} parameter set")
    for label, text in (
        ("one step; one path", f"{STEP:.2f} s; {1e3 * rho:.2f} ms"),
        ("catching up a year, per note on a full page", f"{catch[0] / 8:.2f}-{catch[1] / 8:.2f} s"),
        ("a lone note, catching up a year", f"{lone[0]:.1f}-{lone[1]:.1f} s"),
        ("one page online, proofs only, per year", f"{page:.1f} s"),
        ("a lone note online, per year", f"{page + YEAR * rho:.1f} s"),
        ("the same, ready in every epoch", f"{page + YEAR * (rho + ready(4) * STEP):.0f} s"),
        ("64 notes online, per year", f"{full + MN * YEAR * rho:.0f} s"),
        ("making those ready in every epoch", f"{YEAR * ready(MN) * STEP:.0f} s more"),
        ("the padded wait per year, without sieving", f"{full + 2 * MN * YEAR * rho:.0f} s"),
        ("the end of a unit, 23 and 71 steps", f"{23 * STEP:.1f} and {71 * STEP:.0f} s"),
        ("Ready for 4, 8 and 64 old inputs",
         ", ".join(f"{ready(k) * STEP:.2f}" for k in (4, 8, 64)) + " s"),
        ("a padded rebuild after ten years", f"{ten[1] * STEP / 60:.1f} min"),
        ("the paths of a restore after ten years", f"{2 * MN * 10 * YEAR * rho:.0f} s"),
        ("a throwaway cache after ten years, 1 or 8 pages",
         f"{rebuild(1, un, 10)[1] * STEP:.0f} or {ten[1] * STEP:.0f} s"),
    ):
        print(f"  {label:48}{text}")
