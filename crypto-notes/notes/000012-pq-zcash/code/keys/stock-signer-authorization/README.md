# Figures for the wrapped form

`bounds.py` evaluates the formulas behind the wrapped form's figures in [the page on hidden authorization](../../../notes/keys/stock-signer-authorization.md), and `bounds.out` is its output. It needs only Python 3.

It prints the number of queries at which the bound on supply integrity reaches 1/2, for classical and for quantum queries, with and without the wrap's extra level. Every hash is given the strength of a random function, and replacing a level's hash by a random oracle is taken to lose nothing ($\delta_l=0$ in the page's transfer theorem). It also counts the hash calls of the padded fold, and evaluates the bound on hiding at the parameters of [the prototype](../../shared/signature-rows), whose own outputs give the page's sizes and times. Last, it finds the number of quantum queries at which the term for seeded randomness passes that bound.
