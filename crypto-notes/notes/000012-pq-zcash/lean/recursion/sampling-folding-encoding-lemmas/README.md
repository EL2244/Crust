# Randomized encodings of degree 2, in Lean

These files accompany Part D of [Lemmas on sampling, folding, dithering and randomized encodings](../../../notes/recursion/sampling-folding-encoding-lemmas.md). They prove that every function on bit strings of fixed length has perfectly correct randomized encodings of degree 2 over $`\mathbb{F}_2`$, with privacy error $2^{-s}$ and size $O(s^2)$. All names are in the namespace `RandomizedEncoding`.

The definition to read first is `Deg2RE f ε a b`, in [DegreeTwoEncoding.lean](DegreeTwoEncoding.lean). It asks for $b$ polynomials of total degree at most 2 in the input bits and $a$ random bits. A decoder must recover $f(x)$ from their values, whatever the random bits are. A simulator that sees only $f(x)$ must match their distribution within statistical distance $\varepsilon$. The random bits are used once, and the definition does not bound the running time of the decoder or the simulator. By the triangle inequality, inputs with the same value have encodings within $2\varepsilon$, so the encoder on a fixed such input is itself a simulator, with error $2\varepsilon$. Lean has this as `IsRE.two_inputs`, for the working definition `IsRE`, whose simulator draws uniform coins. Two theorems, `first_gadget` and `all_functions_uniform`, are stated for the gadget's own encoder, decoder and simulator. They use `Quad`, for maps whose bits are sums of products of two affine forms, and `Close`, which `close_iff_tv` shows to be statistical distance.

Everything is built from one encoding of $xyz+m$, the first gadget of the page. It has $\tau\ge 1$ copies of a lock with $n$ pads, and the files often write $\tau=T+1$. Below, the *size* is the number of random and output bits together.

| Theorem | File | What it says |
|-|-|-|
| `first_gadget` | [OneBitLock.lean](OneBitLock.lean) | Theorem D2. For affine $x,y,z$ and quadratic $m$, the encoder `encS` is quadratic, `decS` always decodes, and `simS` simulates within $2^{-\tau}+\tau 4^{-n}/2$. There are $\tau(4n+5)$ output bits and $\tau(4n+5)-2$ random bits. |
| `deg2_encoding_shared`, `gadget_128` | The same | The same bounds as `Deg2RE`, for $xyz+m$ on four bits, and the instance with error $2^{-128}$ and 35,733 output bits. |
| `all_functions_size`, `all_functions` | [AllFunctions.lean](AllFunctions.lean) | Every function has a constant $C$ and, for all $s$, an encoding with error $2^{-s}$ and size at most $C(s+1)^2$. So it has one for every $\varepsilon>0$. |
| `all_functions_uniform` | The same | In these encodings only the gadgets depend on $\tau$ and $n$. The rest of the encoder, the decoder and the simulator is fixed once for the function. |
| `dbp_poly` | [BranchingProgramEncoding.lean](BranchingProgramEncoding.lean) | Corollary D4(b). A deterministic branching program with $l\ge 1$ inner nodes has an encoding with error $2^{-s}$ and size at most $21(l+1)^2(s+1+\lceil\log_2(l+1)^2\rceil)^2$. |
| `bp_poly` | The same | A parity branching program counts paths modulo 2 in a topologically sorted graph on $N$ nodes. For $k$ such programs and error $2^{-s}$, the size is at most $21k(N+1)^3(s+1+\lceil\log_2(k(N+1)^3)\rceil)^2$. |
| `mpre_all`, `Deg2MPRE.joint` | [LocalDegreeReduction.lean](LocalDegreeReduction.lean) | Every finite multiparty functionality has multiparty encodings of degree 2 that are private against every coalition, with error $2^{-s}$ and size $O(s^2)$. The second theorem puts privacy in the form used by [Applebaum, Ishai, Karni and Patra](https://eprint.iacr.org/2022/813). |
| `all_local3` | The same | For every function and every $\varepsilon>0$ there is an encoding of degree 2 with locality 3, so that each output bit reads at most three bits. No bound on size is stated. |
| `no_perfect`, `no_perfect_mpre` | The same | The function $xyz+m$ has no such encoding with $\varepsilon=0$, and no multiparty one in which one party holds the four bits and the other learns the value. |

`no_perfect` and `no_perfect_mpre` show that neither definition holds trivially: both fail for $xyz+m$ at error 0. The examples `dbp_example` and `bp_example` evaluate both kinds of program on a chain that computes the product of four bits.
