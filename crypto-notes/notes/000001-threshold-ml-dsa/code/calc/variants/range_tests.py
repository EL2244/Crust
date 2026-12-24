"""Range and length tests of the toy models: one play for each listed test, run with the test and with the test cut out of the source.

Use: python3 range_tests.py [WORD ...]   Words pick the plays whose model has one of them in its name.
A play gives True if an honest party takes an index, a list or a number that it must refuse. Each play runs in a process of its own.
A model outside this folder is named by its path from here, and a play imports a model by its name with underscores. A model that is a script is read up to its runs.
"""
import contextlib
import importlib.util
import io
import multiprocessing
import sys
from pathlib import Path

from _range_tests_plays import ROWS


def run(row, cut):
    module, tested, bare, play, upto = ROWS[row]
    path = (Path(__file__).parent / (module + ".py")).resolve()
    text = path.read_text()
    assert text.count(tested) == 1 and tested != bare, module
    if upto:
        assert text.count(upto) == 1 and text.index(tested) < text.index(upto), module
        text = text[:text.index(upto)]
    name = path.stem.replace("-", "_")
    sys.path[1:1], sys.argv[1:] = [str(path.parent)], []
    sys.modules[name] = made = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name, path))
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(text.replace(tested, bare) if cut else text, path, "exec"), made.__dict__)
        return bool(play())


if __name__ == "__main__":
    rows = [i for i, row in enumerate(ROWS) if not sys.argv[1:] or any(word in row[0] for word in sys.argv[1:])]
    with multiprocessing.get_context("fork").Pool(4, maxtasksperchild=1) as pool:
        got = pool.starmap(run, [(row, cut) for row in rows for cut in (False, True)], 1)
    for row, kept, cut in zip(rows, got[::2], got[1::2]):
        print("ok  " if cut and not kept else "FAIL", "%s: %s" % (ROWS[row][0], ROWS[row][3].__doc__))
    print("%d plays, %d work without their test, %d under it" % (len(rows), sum(got[1::2]), sum(got[::2])))
    sys.exit(not rows or not all(got[1::2]) or any(got[::2]))
