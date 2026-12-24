"""Times layouts of a routine against each other on this core."""
import atexit
import ctypes
import mmap
import os
import random
import shutil
import struct
import subprocess
import tempfile
import time

from trials import AIMED, ANY, arguments

ROOM = 1 << 18  # size of the code region for a layout: code at its start, constants from its midpoint on
WORK = tempfile.mkdtemp()
atexit.register(shutil.rmtree, WORK, True)
subprocess.run(['cc', '-O2', '-shared', '-fPIC', os.path.dirname(os.path.abspath(__file__)) + '/trial.c', '-o', WORK + '/trial.so'], check=True)
c = ctypes.CDLL(WORK + '/trial.so')
c.ticks.restype = ctypes.c_uint64


class Bench:
    """Four code layouts, the executable memory in which they run, and their arguments."""

    def __init__(self, name, constants, fenced):
        self.memory, self.fenced, self.calls, self.code = mmap.mmap(-1, 2 * ROOM, prot=7), fenced, 0, [b''] * 4
        self.room = ctypes.addressof(ctypes.c_char.from_buffer(self.memory))
        self.memory[ROOM // 2:ROOM // 2 + len(constants)] = constants
        self.args, self.sum, at, rng = (ctypes.c_uint64 * 8)(), (ctypes.c_uint64 * 3)(), ROOM, random.Random(0)
        self.memory[at:] = rng.randbytes(ROOM)
        for k, a in enumerate(arguments(name)):
            self.args[k] = self.room + at if a in (ANY, AIMED) else a
            if a == AIMED:
                self.memory[at:at + 2048] = struct.pack('<256Q', *(self.room + at + 4096 + 2 * rng.randrange(256) for _ in range(256)))
            at += 16384 + 832

    def compare(self, a, b, rounds):
        """Returns the ratio of the time of layout b to the time of layout a."""
        if not self.calls:  # calibrate so that a batch of calls takes at least 10 microseconds and at least 2,500 ticks
            self.calls, start, end = 8, c.ticks(), time.sleep(0.05) or c.ticks()
            self.compare(a, b, 20)
            self.calls = max(2, round(max((end - start) / 5000, 2500) / self.ticks()))
        size = max(len(self.code[a]), len(self.code[b]))
        c.compare(ctypes.c_void_p(self.room), self.code[a].ljust(size), self.code[b].ljust(size), ctypes.c_long(size),
                  self.args, self.calls, rounds, self.fenced, self.sum)
        return self.sum[1] / self.sum[0]

    def ticks(self):
        return self.sum[0] / self.sum[2] / self.calls

    def fairly(self, a, b, times):
        return sorted(self.compare(a, b, 32) for _ in range(times))[times // 2]
