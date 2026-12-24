"""A ramp key that moves, as messages between devices, with the tests of Tables A to E of proofs/pingo-key-moves.md.

Run: python3 key_moves_inputs.py   (under three minutes)
A lying coordinator plays beside f exposed seats in each committee, at 3 of 4 and 5 of 7. Each move must fail under all rules and work with the tests of its row dropped.
_key_moves_world.py names the ideal parts. Signing is not run.
"""
import sys

import _key_moves_move as move
import _key_moves_seats as repair
from _key_moves_world import *


class Device(repair.Seats, move.Moves, Base):
    pass


World.Device, failed = Device, []


def check(name, ok):
    print("ok  " if ok else "FAIL", name, flush=True)
    failed.extend([] if ok else [name])


if __name__ == "__main__":
    parts = [m for m in (repair, move) if sys.argv[1:] in ([], [m.__name__.split("_")[-1]])]
    controls(check, [r for m in parts for r in m.TABLE], [r for m in parts for r in m.IDLE], [r for m in parts for r in m.HONEST], World)
    if sys.argv[1:]:
        print(SEEN)
    sys.exit(bool(failed))
