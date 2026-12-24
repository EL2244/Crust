# A lossy key wrap: code

`bounds.py` evaluates the bounds of [the lossy key wrap](../../../notes/delivery/lossy-key-wrap.md) at the main and long-code parameter sets: the sizes, the sum in Lemma R, the probability of exceeding the cap, the largest $x^2$ that Lemma D allows, and Lemma S's $\delta$. Box sides and the inequality of Lemma D are exact, and the rest is in floating point.

Run it with `python3 bounds.py`; it needs NumPy. Its output is `bounds.out`.
