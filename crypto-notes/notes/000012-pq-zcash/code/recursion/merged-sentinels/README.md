# Sizes for merged sentinels

Two programs for Section L of [merged sentinels](../../../notes/recursion/merged-sentinels.md).

`sizes.py` computes the sizes. For Theorem 1 it takes a supposed node proof, given by its length, its extractor's time and the slack in the norm that it extracts. It searches a grid of ring degrees, column counts, digit widths and exponents $\kappa$. For each point it finds the least payload, modulus and Module-LWE rank that meet Section F.1 and the core-SVP estimate, and it keeps the smallest mergeable proof under a cap on the keys per merge. It also prints what the reference extractor asks of a lattice fold. For Theorem 4 it prints the sizes and the losses of the reduction, counting only the two roots of the chain proof toward the payload. Run `python3 sizes.py`; the output is in `sizes.out`.

`carrier_kernel.c` is the inner loop of a merge. It expands a key with AES-256 in counter mode and multiplies it into short columns, modulo a 50-bit prime. It needs an x86-64 processor with AVX-512, VAES and IFMA.

    gcc -O3 -march=native -o carrier_kernel carrier_kernel.c
    ./carrier_kernel        # checks the product against a plain reference: carrier_kernel.out
    ./carrier_kernel time   # carrier_kernel_times.out

`sizes.py` reads the rates in `carrier_kernel_times.out` to estimate the time of a merge.
