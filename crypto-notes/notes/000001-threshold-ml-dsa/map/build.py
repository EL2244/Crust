#!/usr/bin/env python3
"""build.py [DATA.json] [OUT.html]: joins src/ and the data into one page that opens from a file."""
import glob, json, os, sys
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else here + "/data.json"))
read = lambda p: open(p).read()


def pack(data):
    """Writes each repeated key and text once, in a table, and puts its number in base 36 in its place."""
    keys, texts = Counter(), Counter()
    def count(x):
        if isinstance(x, dict):
            for k, v in x.items(): keys[k] += 1; count(v)
        elif isinstance(x, list):
            for v in x: count(v)
        elif isinstance(x, str): texts[x] += 1
    count(data)
    b36 = lambda n: (b36(n // 36) if n >= 36 else "") + "0123456789abcdefghijklmnopqrstuvwxyz"[n % 36]
    ks = [k for k, n in keys.most_common() if (n > 3 and len(k) > 3) or k.startswith("~")]
    ts = [t for t, n in texts.most_common() if (n > 1 and len(t) > 5) or t.startswith("~")]
    K, T = {k: "~" + b36(i) for i, k in enumerate(ks)}, {t: "~" + b36(i) for i, t in enumerate(ts)}
    put = lambda x: {K.get(k, k): put(v) for k, v in x.items()} if isinstance(x, dict) else [put(v) for v in x] if isinstance(x, list) else T.get(x, x) if isinstance(x, str) else x
    assert not any("\x01" in t for t in ts)
    return {"keys": ks, "texts": "\n\x01".join(ts), "packed": put(data)}


page = read(here + "/src/index.html")
for mark, text in (("/*STYLE*/", read(here + "/src/style.css") + read(here + "/src/need.css")), ("/*SCRIPT*/", "\n".join(map(read, sorted(glob.glob(here + "/src/*.js"))))),
                   ("/*DATA*/", json.dumps(pack(data), ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))):
    page = page.replace(mark, text)
open(sys.argv[2] if len(sys.argv) > 2 else here + "/index.html", "w").write(page)
