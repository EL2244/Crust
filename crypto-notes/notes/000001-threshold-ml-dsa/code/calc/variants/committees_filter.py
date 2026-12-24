"""What the tighter filter of proofs/glaze-committees.md takes from the chance that hints fit.

Run: python3 committees_filter.py   (about a minute)
The same 500 steered attempts at each hidden width, with the filter's bound at 2,048 (Rime) and at 1,250.
"""
import importlib

from _committees import filter_loss
from _few import PS, _fit

steer, curve = importlib.import_module("_steer"), _fit.hint_curve(65)[0]
print("hidden width | rate at 2,048 | rate at 1,250 | difference | its standard error")
for hidden in (20000, 21000, 22000, 23000, 24000):
    rates = []
    for bound in (2048, 1250):
        steer.FILTER[65] = bound
        rates.append(steer.hint_rate(PS, hidden, 500, 5))
    d = rates[0] - rates[1]
    assert abs(rates[0].mean() - curve(hidden)) < 0.004 and abs(d.mean() - filter_loss(hidden)) < 2 * d.std() / 500**0.5
    print(f"{hidden} | {rates[0].mean():.4f} | {rates[1].mean():.4f} | {d.mean():.4f} | {d.std() / 500**0.5:.4f}")
print("the rates at 2,048 return Rime's measured curve within 0.004, and filter_loss, fitted up to 23,000, meets each difference within two standard errors")
steer.FILTER[65] = 900
low = steer.hint_rate(PS, 21000, 200, 5).mean()
assert low < 0.7
print(f"control seen: at a bound of 900 many attempts have no challenge, and the rate falls to {low:.2f}")
