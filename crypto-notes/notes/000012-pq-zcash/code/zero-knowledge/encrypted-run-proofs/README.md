# Programs for relaxed proofs of encrypted computation

These programs produce the figures in Sections F and G of [private delegated proving from relaxed proofs of encrypted computation](../../../notes/zero-knowledge/encrypted-run-proofs.md). Each `.out` file is the output of the program of the same name.

| Program | What it does |
|-|-|
| `parameters.py` | Computes the slacks, auxiliary moduli and added bits per level, counts the usable primes, and checks the last switch. For median norms it treats the embeddings as independent Gaussians |
| `server_kernels.c` | Times the server's inner loops: folds, Reed–Solomon encoding (`iNTT+coset`), sums and products over the extension field, the trace of fourth powers, and one product with a key switch |
| `cost_model.py` | Adds these up over a chain of products, counts the levels that whole primes allow, and sizes the proof, the server's memory, the keys and the lattices (about a minute). It reads the two outputs above, and those of `client.c`, `keyswitch.c`, `wide.c` and `client-proofs` in [the folder on private proving](../private-server-proving/) |
| `half_integers.py` | Runs the attack on monomial folds with θ = 1 in a small ring, and the same change with θ = 2 |
| `chosen_constants.py` | Recovers a small key from the client's aborts when the server may choose the run's constants |

The scripts need only Python 3. The kernels need AVX-512 with VNNI, and include [`keyswitch.c`](../private-server-proving/keyswitch.c).

```
gcc -O3 -march=native server_kernels.c -o server_kernels && ./server_kernels
```

They run separately, on random data at degree 2^15, and spot-check the folds, the extension product and the key switch. The ternary kernel is timed with challenges of ±1. In the lines for a product, the switch is timed, and the rest is computed from the timed transforms and an assumed 0.8 cycles per pointwise product. `-DFOLDS=N` changes the number of monomial folds (16), and `-DDEG=N` the degree of the extension (6). The saved run is from one core of a Xeon Platinum 8488C, in ticks of its 2.4 GHz counter.
