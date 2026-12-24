"""The estimated costs of Rime on a ramp as rime_wider_costs.out prints them (proofs/rime-wider.md, Table 2 and section 7).
Rows are named by T, and "family" is 17 of 25 on the family of holder sets. kB are those of sessions of the mean number of attempts."""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
_text = (HERE / "rime_wider_costs.out").read_text()
_name = lambda t, family: "family" if family else int(t)
_rows = {_name(*x[:2]): [float(y) for y in x[2:]] for x in re.findall(r"^   (\d+) of \d+(, the family)? \| [^|]+ \| ([\d.]+); ([\d.]+) \| ([\d.]+); ([\d.]+)$", _text.split("\n4. ")[1], re.M)}
ATTEMPTS, CENTRED_ATTEMPTS, SENT, CENTRED_SENT = ({t: x[i] for t, x in _rows.items()} for i in range(4))
# Attempts and kB at the widths, cells and K of the crate.
CRATE = {_name(*x[:2]): (float(x[2]), float(x[3])) for x in re.findall(r"^   (\d+) of \d+(, the family)? \| [\d.]+, ([\d.]+), ([\d.]+) \|", _text.split("\n3. ")[1], re.M)}
# The share of sums that fit the format, and kB at 17 of 25 in sessions of 18 attempts.
FITS = {_name(*x[:2]): float(x[2]) for x in re.findall(r"^   (\d+) of \d+(, the family)? \|[^|]+\|[^|]+\| \d+, ([\d.]+) \|", _text.split("\n2. ")[1], re.M)}
SMALL = float(re.search(r"17 of 25 in smaller sessions: .* and (\d+) in sessions of 18", _text)[1])


def few_rounds(t):
    """kB sent and received at 3.2 rounds (eager_proofs_costs.out), then at 2.15 with responses of 20 bits (two_round_pingo_costs.out)."""
    three = re.search(rf"ramp, {t} signers, [\d.]+ attempts \| [\d.]+; ([\d.]+);[^|]*\| ([\d.]+);", (HERE / "eager_proofs_costs.out").read_text()).groups()
    two = re.search(rf"^(?:Rime on a ramp, )?{t} of \d+: [^|]*\| (\d+);[^|]*\|[^|]*\| (\d+) \|", (HERE / "two_round_pingo_costs.out").read_text().split("\n3. ")[1], re.M).groups()
    return tuple(map(float, three + two))


def five_rounds(t):
    """kB sent and received at five rounds, from part 3 of pingo_costs.out."""
    return tuple(map(float, re.search(rf"ramp, {t} signers: [\d.]+; ([\d.]+);.*, ([\d.]+); centred", (HERE / "pingo_costs.out").read_text()).groups()))
