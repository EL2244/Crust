# The fraction in the binding theorem

`binding.py` gives the figures in Sections 4 and 5 of [the binding and search lemmas](../../../notes/signing/module-lwe-signature-lemmas.md). It evaluates the fraction in Theorem 3 at ML-DSA-87's parameters and at set II of [the Module-LWE signature](../../../notes/keys/rerandomized-lattice-signature.md), and compares it with what a cube around the target would give. It also prints the ratio that must be below 1 for a count of short vectors to show a uniform key binding.

A *typical* planted secret and error are those whose squared Euclidean norms, or for the cube whose sums of absolute values, equal their means. The bound averaged over all secrets is computed by [the signature's own script](../../keys/rerandomized-lattice-signature/bounds.py).

Run `python3 binding.py`. It needs only the standard library, and its output is in `binding.out`.
