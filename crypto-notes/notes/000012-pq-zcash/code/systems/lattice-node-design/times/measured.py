"""Reads the *_times.out files of this folder, or of FOLDER if a caller sets it."""
import os
import re
from statistics import median

HERE = os.path.dirname(os.path.abspath(__file__))
FOLDER = HERE
ROW = re.compile(r"^(.*?) +n +(\d+) +([\d.]+) / +([\d.]+) ms")


class Times:
    """The runs of one configuration. A time is the median over runs of each run's median."""

    def __init__(self, name, folder=None):
        folder = folder or FOLDER
        with open(os.path.join(folder, name + "_times.out")) as f:
            self.text = f.read()
        self.machine = self.text.split("\n")[0]
        self.rows = {}
        for line in self.text.split("\n"):
            m = ROW.match(line)
            if m:
                self.rows.setdefault(m[1].strip(), []).append((float(m[3]), float(m[4])))

    def __contains__(self, label):
        return label in self.rows

    def __getitem__(self, label):
        return median(mid for _, mid in self.rows[label])

    def least(self, label):
        """The median over runs of each run's least time."""
        return median(low for low, _ in self.rows[label])

    def lowest_median(self, label):
        return min(mid for _, mid in self.rows[label])

    def find(self, pattern):
        """Every number that the pattern's group matches in the raw output."""
        return [float(x) for x in re.findall(pattern, self.text)]


# Jobs of the scenario that several tables use, in ms.

def slim(t):
    """The slim form of the reference payment: the median of its time in each run."""
    pairs = zip(t.rows["WALLET c=1 new notes, total with slim"], t.rows["WALLET c=1 new notes, total"])
    return median(whole[1] - loose[1] for whole, loose in pairs)


def payment(t):
    return t["WALLET c=1 new notes, total with slim"]


def receive(t):
    return t["mempool: check a payment"]


def record_chunk(t):
    """Recording a block's 3,600 values: the scenario's second timed block holds them."""
    return median(t.find(r"block: 1 bundles.* chunks\+ticks ([\d.]+) ms"))


def hash_roots_us(t):
    return 1e3 * t["validator: the same, batched"] / 1537


def validate_us(t):
    """A validator's time per payment with full stamps and chunks, at four values a payment."""
    per_stamp = t["validator: seal check 7,685 roots"] + t["validator: roots to coefficients 7,685"]
    return hash_roots_us(t) + 1e3 * per_stamp / 1537 + 1e3 * record_chunk(t) * 4 / 3600
