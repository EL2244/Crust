"""The counts of calc/variants at the engine's sizes for ML-DSA-65, under the profiles that the patch holds.

Run in code:  python3 prototypes/frazil-sets/model.py
A line gives kB sent and received for a later signature, kB after the message, the rates of test and format and the
attempts, at 3.2 or 2.15 rounds, and in two rounds the share of messages whose steps name two positions and not three.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "calc" / "variants"))
from _sets_frazil import forms
from _sets_frazil_costs import pick, rows
from _sets_profile import BY_SET, TODAY

CELLS = ((4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (5, 2, 5, 1), (9, 4, 9, 1), (19, 6, 13, 7), (25, 8, 17, 9))


def counts():
    for name in (44, 87):
        for cell in CELLS:
            for form, at in ((3, 3.2), (2, 2.15)):
                all_rows = forms(name, form)
                profile = pick(rows(all_rows, BY_SET[name], *cell), at)["profile"]
                own = [x for x in rows(all_rows, TODAY, *cell) if x["profile"] == profile]
                x, narrow = pick(own, at), 0
                if form == 2:
                    by = {y["K"]: y["rounds"] for y in own}
                    narrow = round(100 * (at - by[3]) / (by[2] - by[3]))
                yield (name, cell[2], cell[0], form), x, narrow


if __name__ == "__main__":
    for (name, t, n, form), x, narrow in counts():
        print(f"{name} {t} of {n}, {form} rounds | {x['any']:.1f}, {x['down']:.1f}, {x['after']:.2f} | {x['test']:.3f}, {x['fit']:.3f}, {x['a']:.3f} | narrow={narrow}")
