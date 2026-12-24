"""The windows of kernels.py and kernels521.py at other widths."""
import kernels521
from kernels import KERNELS

for name in [n for n in KERNELS if "window" in n]:      # held: how the state stands for a point; per, extra: doublings in a turn of the loop and outside it
    K = KERNELS[name]; per = 2 if "pair" in name else 1
    if name in kernels521.FORM: K.update(held=kernels521.FORM[name][0], per=per, extra=kernels521.FORM[name][1] - per * K["repeat"])
    for w in (4, 5, 10) * ("window-" in name):
        if (w - K.get("extra", 0)) % per == 0: KERNELS[name.replace("window", f"window{w}")] = dict(K, repeat=(w - K.get("extra", 0)) // per, rounds=2 if w < 10 else 1)
