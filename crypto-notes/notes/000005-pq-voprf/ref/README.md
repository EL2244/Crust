# Reference code

This second implementation of sections 3 to 9 of [SPEC.md](../writeup/SPEC.md) is written in Python with NumPy. It shares no code with the Rust and writes the known answers in [vectors/](../vectors/README.md) that the Rust must reproduce. It runs slowly and not in constant time.

| Command, in this folder | Purpose |
|---|---|
| `python3 test_ref.py [SUITE ..]` | tests of the reference code itself |
| `python3 gen_vectors.py [--check]` | writes or compares the vectors for primitives, keys and sessions |
| `python3 gen_edge.py [--check]` | writes or compares edge.json, which reaches rare branches through changed bounds and programmed hash values |

The modules in sylv/ follow the sections of the specification; the files edge_*.py hold the cases of edge.json.
