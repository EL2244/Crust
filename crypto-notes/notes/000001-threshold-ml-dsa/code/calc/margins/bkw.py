"""Coded BKW on Graupel's lock and generator: the count of _bkw.py beside the estimator's stored price.

Run: python3 bkw.py
"""
import json
import os

import _bkw as bkw
import _margins as margins
import _model as model

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_data")
read = lambda *path: json.load(open(os.path.join(DATA, *path)))
stored = read("prices.json")["estimator-default"]
quoted, hidden = read("quoted", "lock-prices.json")["instances"], read("hidden.json")["instances"]
estimator = lambda i: stored.get(model.key(i), {}).get("bkw")
show = lambda r: "%.1f (m %.1f, t %d, p %d, k %d)" % r

print("log2 of additions modulo q: last step free | last step by a code | the estimator's coded BKW")
lock = hidden["graupel-lock"]
rows = [lock] + [quoted[n] for n in ("lock-disputes", "lock-each-query", "lock-rank-3", "lock-textbook")]
for i in rows + [hidden["graupel-generator"], quoted["generator-85"]]:
    free, code = bkw.price(i, "free"), bkw.price(i, "code")
    assert free[0] <= code[0] < (estimator(i) or margins.BEYOND)
    print("%s: %s | %s | %s" % (i["label"], show(free), show(code), "%.1f" % estimator(i) if estimator(i) else "none"))
print("control: free <= code < the estimator's stored price, on each row that has one")

a, b = lock, quoted["lock-each-query"]
print("bits lost with samples for each hash query: %.1f | %.1f | %.1f" % (
    *(bkw.price(a, last)[0] - bkw.price(b, last)[0] for last in ("free", "code")), estimator(a) - estimator(b)))


def levels(price):
    """Levels of the entries of hidden.json that name the lock, at 17 of 25, with the lock at the given price or less."""
    instances, designs = margins.load([os.path.join(DATA, f) for f in ("yardstick.json", "hidden.json")])
    models = margins.models()
    for m in models.values():
        m.table = {**m.table, model.key(lock): {**m.table[model.key(lock)], "given": price}}
    pricers = {name: margins.Pricer(instances, designs, m) for name, m in models.items()}
    named = [d for d in designs if d["setting"].get("T") == 17 and any(t["instance"] == "graupel-lock" for t in d["terms"])]
    return [r["level"] for d in named for r in margins.row(d, pricers, parts=False).values()]


fall = lambda price: max(x - y for x, y in zip(levels(margins.BEYOND), levels(price)))
print("largest fall of a level of Graupel, lock at the count for each hash query: %.2f" % fall(bkw.price(b, "free")[0]))
print("control: the same with the lock at 200 bits: %.2f" % fall(200.0))
