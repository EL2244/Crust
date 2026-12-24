# Writes the lists of figures/README.md from the pages that show each figure. The text above the first heading stays. Run: python3 index.py
import os, re
here = os.path.dirname(os.path.abspath(__file__))
note = os.path.normpath(here + "/../..")
PARTS = [("README, tour and map", r"[^/]+\.md|ideas/README\.md"), ("Foundations", "ideas/ground/"), ("Lower bounds", "ideas/walls/"), ("Skipping the test", "ideas/test-skipped/"),
         ("Testing locally", "ideas/test-split/"), ("Testing in secret", "ideas/test-hidden/"), ("Testing in public", "ideas/test-opened/"), ("Across designs", "ideas/across/"),
         ("Aggregation", "ideas/aggregate/"), ("Consensus applications", "ideas/chain/"), ("Random beacons and timelocks", "ideas/seeds/"), ("Published work", "ideas/published/"),
         ("Methods", "ideas/methods/"), ("Proofs and security analyses", "")]
part = lambda page: next(i for i, (_, rule) in enumerate(PARTS) if re.match(rule, page) and (i or re.fullmatch(rule, page)))
uses = {}
for folder, below, files in os.walk(note):
    below[:] = [d for d in below if d[0] != "." and d not in ("node_modules", "target", "figures", "lean")]
    for page in (os.path.relpath(os.path.join(folder, f), note) for f in files if f.endswith(".md")):
        for name in re.findall(r"figures/([\w.-]+?)(?:-dark)?\.svg", open(os.path.join(note, page), encoding="utf-8").read()):
            uses.setdefault(name, set()).add(page)
short = lambda page: page[:-3].split("/")[-1] if re.fullmatch(r"[^/]+|ideas/.+/.+", page) else page[:-3]
path = os.path.join(note, "figures/README.md")
text = open(path, encoding="utf-8").read().split("\n## ")[0].rstrip("\n") + "\n"
for i, (title, _) in enumerate(PARTS):
    names = sorted(n for n, pages in uses.items() if min(map(part, pages)) == i)
    if names:
        text += "\n## %s\n\n" % title
    for n in names:
        text += "- [%s](%s.svg), in %s\n" % (n, n, ", ".join("[%s](../%s)" % (short(p), p) for p in sorted(uses[n], key=lambda p: (part(p), p))))
open(path, "w", encoding="utf-8").write(text)
