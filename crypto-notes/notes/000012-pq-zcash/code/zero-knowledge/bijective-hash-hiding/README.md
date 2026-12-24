# Hiding commitments from a bijection: code

These scripts go with [Hiding commitments from a bijection and a random string](../../../notes/zero-knowledge/bijective-hash-hiding.md). Run each as `python3 NAME.py`. The outputs are in [`figures.out`](figures.out) and [`circuit.out`](circuit.out).

- `figures.py` evaluates the bounds of Lemmas 1, 2, 3, 5 and 7 and Theorem 6 at the page's parameters, the size of the salts, and the PRF term under key search.
- `circuit.py` builds the table of Lemma (circuit). Its first branch is knowledge of a preimage under the permutation cut to 8 elements, and its second is an opening of $y_0$. The permutation has the shape of Poseidon2 at width 24, with the cube, 8 full and 23 partial rounds, and test constants. The script draws all the masks, and checks the constraints on every row and the balance of the bus. Both kinds of witness pass, and seven false traces are refused. It also counts the rows.
