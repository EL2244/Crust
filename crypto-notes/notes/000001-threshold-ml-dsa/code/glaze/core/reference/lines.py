"""Reads the blocks of vectors in section 9 of specs/glaze-centred.md, and notes which values a program forms. It compares
results. The prose, the inputs that a block describes and all words but the given labels are left unread."""
import re

VALUE = re.compile(r"-?[0-9]+|[0-9a-f]{4,}")


def words(line):
    return [w for w in re.split(r"[\s,():;\[\]{}'=]+", line) if w]


class Section:
    def __init__(self, text):
        self.text, self.lines, self.failed, self.last, inside = text, [], [], 0, False
        for line in re.search(r"^## \d+\. Test vectors.*", text, re.M | re.S)[0].splitlines():
            if line.startswith("```"):
                inside = not inside
                self.last = len(self.lines) if inside else self.last
            elif inside:
                self.lines.append(words(line))
        self.values = [[w for w in line if VALUE.fullmatch(w)] for line in self.lines]
        self.formed = [set() for _ in self.lines]

    def holds(self, labels, values):
        """Whether one line has these labels in order, and these values side by side among its values."""
        values = [str(v) for v in values]
        for line, have, formed in zip(self.lines, self.values, self.formed):
            rest = iter(line)
            if values and all(label in rest for label in labels.split()):
                for at in range(len(have) - len(values) + 1):
                    if have[at : at + len(values)] == values:
                        formed.update(range(at, at + len(values)))
                        return True
        return False

    def expect(self, labels, values):
        if not self.holds(labels, values):
            self.failed.append(f"no line holds {labels}: {' '.join(map(str, values))}")

    def unformed(self, size, last):
        """The values of at least this many characters that no call has met, in the last block or in the others."""
        lines = list(zip(self.values, self.formed))
        lines = lines[self.last :] if last else lines[: self.last]
        return [v for have, formed in lines for at, v in enumerate(have) if len(v) >= size and at not in formed]

    def rows(self):
        """Tables 1 and 2, as number: (format, signers, bits, dev1, dev2, dev0, B), with dev2 for dev0 on a plain row."""
        rows, form = {}, None
        for line in self.text.splitlines():
            cells = [c.strip().replace(",", "") for c in line.strip("|").split("|")]
            if cells[0].isdigit() and len(cells) > 10 and " of " in cells[2]:
                form, number, v = int(cells[1][:2] or form), int(cells[0]), [int(c) for c in cells[3:]]
                rows[number] = (form, v[0], 11, *v[1:5]) if number < 100 else (form, *v[:4], v[3], v[4])
        return rows
