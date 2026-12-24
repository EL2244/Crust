# F. Glossary

Listed below are the symbols and terms that [this note](../README.md), on fast constant-time P-384 and P-521, uses in a particular sense or across several chapters, each linked to the section that defines it. Standard terminology is left out. Code, data files and proofs sometimes use other words; these are [mapped to the terms of the text](#names-in-code-data-and-proofs) in a separate table.

[Marks and evidence](#marks-and-evidence) · [implementations and backends](#implementations-and-backends) · [symbols](#symbols) · [terms](#terms) · [names in code](#names-in-code-data-and-proofs) · [instructions](#instructions-and-registers) · [processors](#processors)

## Marks and evidence

The first table lists the words for what is proved and with what evidence. For the scope of the proofs, see [the README of the proofs](../proofs/README.md); for the claims, see [SOUNDNESS.md](../SOUNDNESS.md).

| mark or term | meaning | see |
|---|---|---|
| Lean | A link to a theorem that Lean's kernel accepts using only the standard axioms. | [1](01-problem.md#notation-and-conventions) |
| Lean° | A link to a theorem that trusts compiled evaluation (`native_decide`) as well, and with it the compilers. In the chapters it marks only the exact step counts of an inversion at 384 bits. | [1](01-problem.md#notation-and-conventions), [SOUNDNESS](../SOUNDNESS.md#t2-compiled-evaluation) |
| checked | Established for all inputs by a trusted tool, without a theorem. | [SOUNDNESS](../SOUNDNESS.md#conventions) |
| tested | Run on some inputs. | [14](14-assurance.md#targeted-tests) |
| argued | Proved by hand. | [1](01-problem.md#notation-and-conventions) |
| searched | Within a stated class, a program finds nothing better. | [D](D-bounds.md#computer-searches) |
| assumed | Taken as a hypothesis about the caller, the processor or the data; numbered A1 to A6. | [SOUNDNESS](../SOUNDNESS.md#assumptions) |
| trusted | Taken as given by the proofs: a fault in it would invalidate a claim. Numbered T1 to T13. | [14](14-assurance.md#trusted-components), [SOUNDNESS](../SOUNDNESS.md#trusted-base) |
| processor model | The definitions in Lean, taken from [note 000015](../../000015-processor-model/README.md), of instruction forms of x86-64 and AArch64, including their vector extensions. The theorems on assembly are stated in it. It is trusted, and tested against processors. | [proofs](../proofs/README.md#the-processor-models) |
| Sail, refine | sail-arm and sail-x86 are public processor models written in the language Sail. The processor model is proved to refine patched versions of them on the encodings that its decoders read, under assumptions on the system: each time the model takes a step, Sail's step ends in a related state, for some choice of the values that the model leaves unspecified. The refinement excludes timing and other listed exceptions. | [note 000015](../../000015-processor-model/lean/sail/README.md), [proofs](../proofs/sail/README.md) |
| source text, as text | A theorem on C or Go as text is about the source rather than the compiled code. For C this is the source as our parser reads it, and for Go it is the forms that Go's own front end (go/types, go/ssa) gives. | [14](14-assurance.md#scope-of-the-theorems) |
| LLVM IR | The form in which the [Rust implementation](../code/small/rust/README.md) and part of the [C implementation](../code/small/C.md) are read after inlining and a few simplifying passes, in part for listed cases only. | [14](14-assurance.md#the-c-and-rust-implementations) |
| translation | The Rust implementation's crate as Charon and Aeneas translate it into Lean. Its results on all inputs are proved on the translation, under stated premises. | [14](14-assurance.md#the-c-and-rust-implementations), [SOUNDNESS](../SOUNDNESS.md#t13-charon-and-aeneas) |
| listed cases | In theorems on whole functions of the C and Rust implementations, a case fixes the switches of a compiler and target, a digest length, a CPU feature word and an offset within a cache line (of the work area in C, of the storage of a key or peer in Rust). A result in listed cases is proved only for those cases. | [SOUNDNESS](../SOUNDNESS.md#c-and-rust-as-text-or-ir) |
| headline theorem | A theorem in [the list of theorems](../proofs/THEOREMS.md), which states it in words and gives its axioms. | [proofs](../proofs/README.md#where-to-start) |
| step bound (fuel) | A bound on the steps of a definition, as in some checkers and parsers; on reaching it, a definition gives up. | [SOUNDNESS](../SOUNDNESS.md#t8-step-bounds-fuel) |
| partial | A Lean definition that Lean's kernel does not unfold, which leaves a theorem saying nothing about its body. | [SOUNDNESS](../SOUNDNESS.md#t9-definitions-that-lean-does-not-unfold) |

The words for counts and measurements are in the second table.

| term | meaning | see |
|---|---|---|
| by operation count | Operations are counted, or weighted by their costs, without running any code. | [1](01-problem.md#notation-and-conventions) |
| speedup | The time of the alternative divided by the time with the technique; at 1.25, for instance, the alternative takes a quarter longer. | [15](15-worth.md#measured-gains) |
| equal within about 5% | Versions whose schedules were found by separate searches are not ranked more finely than this. | [1](01-problem.md#timing-settings), [12](12-search-measure.md#comparing-forms) |
| ablation | A comparison, timed interleaved, of versions of a call that differ in just one choice ([bench/ablations](../bench/ablations/README.md)). | [1](01-problem.md#timing-settings) |
| three cores | Ice Lake, Granite Rapids and Zen 4, except where the text names other cores. | [15](15-worth.md#measured-gains) |

## Implementations and backends

| name | meaning | see |
|---|---|---|
| C implementation, Rust implementation | [C](../code/small/C.md) and [a Rust port of it](../code/small/rust/README.md). They share assembly written by a generator, the *shared assembly*. | [1](01-problem.md#implementations) |
| Go implementation | The shared method written in [Go](../go/README.md). It has its own assembly, *Go's assembly routines*, for field operations, table scans, the loops of doublings and of column steps, and the inversion. | [A](A-lifting.md#the-go-implementation) |
| shared method | The signed comb shared by the C, Rust and Go implementations, with trees of additions, the slope plane and column steps. The routines are tested against it. | [1](01-problem.md#implementations) |
| backend | The arithmetic code for one kind of multiplier. In the C and Rust implementations it is the [bytecode interpreter](../code/small/MACHINE.md#backends) with its representation of field elements: portable, mulx, avx2, ifma, ifma128 (no instruction wider than 128 bits), neon, words (P-384 in 64-bit words on AArch64) or sve. When each curve is counted separately, thirteen are in assembly and two are portable. In the Go implementation it is the arithmetic on runs of elements: ifma, avx2, sve2, neon, words or go. | [1](01-problem.md#multipliers-and-backends), [A](A-lifting.md#choice-of-backend-in-c-and-rust), [A](A-lifting.md#the-go-implementation) |
| portable | The backend compiled from C, Rust or Go, without assembly for the arithmetic. | [9](09-field-scalar.md#compiled-c-and-rust) |
| ADX, AVX2, AVX-512F, IFMA-128, -256, -512 | Written in capitals, these name the settings of test kernels. ADX is scalar code on `mulx`, `adcx` and `adox`. AVX2 is four lanes, which work in floating point on P-384 and mostly on integers on P-521. AVX-512F is eight lanes in floating point. IFMA-128, IFMA-256 and IFMA-512 are the 52-bit multiply-add in two, four and eight lanes respectively. | [1](01-problem.md#multipliers-and-backends) |
| `FASTP_TUNED` | The bit of the CPU feature word that lets routines run. Without it the bytecode programs do all the work. | [C](../code/small/C.md#choosing-the-backend) |
| `FASTP_NARROW` | The bit that selects ifma128, for infrequent calls on Ice Lake and for some loads under which later Intel cores lower their clock. It is set by the caller and never by detection. | [C](../code/small/C.md#choosing-the-backend), [A](A-lifting.md#register-width-and-call-rate) |
| formula catalogue | The formula files for short Weierstrass curves, each with its machine-readable program, cost, exceptional cases and theorem. | [formulas](../formulas/README.md) |

Seven terms say where an idea runs, either in the text or in a column *runs in*. The note uses the first of them that applies ([chapter 1](01-problem.md#implementations)). Further calls, other methods and other layouts are [proved in part](../SOUNDNESS.md#further-calls), and experiments and test kernels are tested.

| term | meaning | see |
|---|---|---|
| main calls | Key generation, ECDH, signing and verification, with or without stored tables, by the shared method. On the pages on proofs, the term means these calls with or without routines. | [overview](../code/small/README.md) |
| routine | One of sixteen whole multiplications $[k]G$ or $[k]P$ in the shared assembly, each with its own representation, tables and formulas, chosen by the kind of core. Fourteen of them process secrets, and two use floating point on public numbers. | [MACHINE](../code/small/MACHINE.md#routines), [A](A-lifting.md#design-of-the-routines) |
| further call | One of the calls of C and Rust beyond the main ones: both coordinates of $[k]P$, a test that a point is on the curve, eight keys or signatures at once, decompression, verification with stored multiples or half-size scalars, claims and batches of claims. | [C](../code/small/C.md#further-calls) |
| other method, other layout | One of ten ways to multiply in ECDH (other method) or one of five layouts of combs (other layout) that `fastp_init_with` selects. Each is named in capitals (SEVEN, SPLIT, SUMS), and EIGHT names one method and one layout. They run as bytecode on every backend. | [C](../code/small/C.md#other-methods-and-layouts) |
| experiment | A program in [bench/](../bench/README.md) or [examples/](../examples/schnorr/README.md) that runs a whole operation and is tested and timed. | [1](01-problem.md#implementations) |
| test kernel | One product, step or formula that is tested and timed in isolation. Each file of the formula catalogue is a test kernel and is [run as bytecode](../bench/ablations/catalogue/README.md). Kernels that compare forms are loops without calls, written by one generator and scheduled with the same search effort. | [1](01-problem.md#implementations), [9](09-field-scalar.md#further-reductions-in-the-number-of-word-products) |
| count only | The note gives the technique as a theorem, an argument or an operation count, and there is no program that runs it. | [A](A-lifting.md#techniques-outside-the-calls) |

## Symbols

A name used in a program or in a collapsed block has meaning only there. The table lists the letters that keep one meaning across a chapter or more.

| symbol | meaning | see |
|---|---|---|
| $p$, $n$, $G$, $O$ | The field prime, the prime order of the group, the fixed base point, the point at infinity. | [1](01-problem.md#curves-and-operations) |
| $a$, $b$, $f$ | The curve is $y^2=f(x)=x^3+ax+b$, where $a={-3}$ for P-384 and P-521. | [1](01-problem.md#curves-and-operations) |
| $[k]G$, $[k]P$ | The scalar $k$ times the base point, and times a point $P$ supplied at run time. | [1](01-problem.md#curves-and-operations) |
| M, S, D | A field multiplication and a field squaring; in formula file names, D means two multiplications that share one reduction. | [1](01-problem.md#cost-of-a-formula), [3](03-addition.md#the-symmetric-form) |
| $X,Y,Z$ | Jacobian coordinates, with a prime marking the value after the step. | [1](01-problem.md#comparison-with-edwards-curves) |
| $N$, $L$ | $N=2Y$ and $L=3X^2+aZ^4$, so that the tangent has slope $L/(NZ)$. | [2](02-doubling.md#tangent-coordinates) |
| $g,v,A,D,E$ | Values in a doubling in tangent coordinates $(X,N,Z,L)$, the Jacobian coordinates extended by $L$: $g=N^2$, $v=gX$, $A=L^2$, $D=A-3v$ and $E=D^2$. On [the front page](../README.md), $D$, $N'$ and $Z'$ carry the opposite sign. | [2](02-doubling.md#seven-multiplications) |
| $U,V,F$ | The values that the second seven-multiplication form of the doubling stores instead of $L=UV-F+N^2$. This form saves a multiplication in $L'$. | [2](02-doubling.md#other-seven-multiplication-forms) |
| $\lambda$, $d$, $\sigma$ | A slope, the difference $x-x'$ of $x$-coordinates in a doubling, and the sum of consecutive tangent slopes. | [2](02-doubling.md#the-tangent-identity) |
| $\sigma,t,e$; $w$, $F$ | The state of the slope plane and, from it, $w=e+t$ and $F=\sigma e-w^2$. The slope plane has coordinates formed from tangent slopes and differences of $x$-coordinates, and a doubling in it takes two rounds of four multiplications. | [2](02-doubling.md#coordinates-of-weight-one) |
| $\kappa$, $\eta$ | The scale of a state of the slope plane, which is not stored, and the value that a lane carries to track it, with $\kappa^3=\eta^3\sigma$. | [2](02-doubling.md#recovering-the-scale) |
| $`\psi_m`$ | The $m$-th division polynomial. | [2](02-doubling.md#the-doubling-formula) |
| $F$, $u$ | When not used as above, $F$ is a common denominator, or scale. On the front page, in chapter 2 and in appendix D, $u$ also stands for a scale or a change of scale. | [3](03-addition.md#scales-and-isomorphic-curves) |
| $h$, $l$, $Q$, $W$, $C$ | Within a level of a tree, $h$ is a difference of $x$-coordinates and $l$ is a cofactor. $Q$ is the product of the differences, and $W$ and $C$ are, up to small factors, the square and the cube of that product. | [3](03-addition.md#levels-and-trees) |
| $R$; $T$, $A$, $B$ | The accumulator, and the points that are added to it; often $A$ and $B$ are the sums of the two halves of a comb's column. | [3](03-addition.md#doubling-as-two-sums) |
| $K$ | The odd number being recoded: whichever of $k$ and $n-k$ is odd, or $2k-n$ with the point or the scalar halved. | [4](04-variable-base.md#signed-odd-digits), [5](05-fixed-base.md#signed-combs) |
| $L$, $`e_i`$, $u$ | In chapters 4, 5, 6 and 8, for a recoded scalar: the count of bit positions, their signs $\pm1$, and the number whose bits encode the signs. | [4](04-variable-base.md#signed-odd-digits) |
| $w$ | The bit width of a digit or of a limb. | [4](04-variable-base.md#signed-odd-digits), [10](10-field-vector.md#multiplication-with-ifma) |
| $t$, $c$ | The numbers of teeth and of columns of a comb. | [5](05-fixed-base.md#signed-combs) |
| $\rho$ | The factor giving an ECDH peer's tables their random scale; a rate of shrinking in chapter 7, and a fraction of the full clock frequency in chapter 11. | [4](04-variable-base.md#random-scale) |
| $M$, $S$, $\oplus$ | Masks with ones at a set of bit positions, and exclusive or, in chapter 6. | [6](06-exceptions.md#the-last-addition) |
| $f,g$; $c$; $d,e$ | In an inversion: the shrinking pair of numbers, the counter, and the cofactors. | [7](07-inversion.md#divsteps) |
| $A$, $R$, $(r,s)$ | In verification: the key, the point of the signature, and an ECDSA signature. | [8](08-verification.md#ecdsa) |
| $c$, $(v,u)$, $`w_i`$ | In verification, the challenge, the half-size scalars satisfying $u\equiv vc$, and the weights of a batch. | [8](08-verification.md#half-size-scalars), [8](08-verification.md#batch-verification) |
| $\ell$, $t$ | The limb count of a P-521 element, and the power of two such that $t^\ell=2$ modulo $p$. | [9](09-field-scalar.md#mixed-radix-representations-of-p-521) |
| $\delta$ | In the field of P-384, $2^{384}-p$; in an inversion, the counter $c+1/2$ used by Bernstein and Yang. | [9](09-field-scalar.md#reduction-for-p-384), [7](07-inversion.md#divsteps) |
| $\mathrm{lo}$, $\mathrm{hi}$ | The low and the high 52 bits of a product in IFMA. | [10](10-field-vector.md#multiplication-with-ifma) |

## Terms

Terms with more than one sense get one row per sense.

| term | meaning | see |
|---|---|---|
| accumulator (point) | The point $R$ that a chain, a comb or a final combination adds to, one step at a time. | [3](03-addition.md#additions-between-doublings) |
| accumulator (register) | A register in which multiply-adds build up a sum from an initial value that may be chosen. | [10](10-field-vector.md#accumulator-initialization-and-biased-limbs) |
| alignment | Where code sits with respect to the groups in which instructions are issued. | [12](12-search-measure.md#persistent-state-and-randomization) |
| alternating-bit mask | A mask that flips every other bit of a stored word, to keep a small value from resembling an address. It is applied to the limbs stored by the AArch64 and portable inversions of the C, Rust and Go implementations. In the Go implementation it is also applied to the limbs of a private key. It is further applied to the top words of the products that the AArch64 routine for $[k]P$ on P-384 keeps in general registers. | [13](13-constant-time.md#apple-m2) |
| annotation | A trusted comment in the assembly text that the proofs read. `#@ vl` states the vector length of SVE. | [SOUNDNESS](../SOUNDNESS.md#t6-the-vector-length-of-sve) |
| `AroundSecrets` | The Go implementation's hook for a function that it calls before and after its work on a key, with [listed exceptions](../go/README.md#pinning-the-goroutine), for example to disable speculative store bypass (SSBD). | [Go](../go/README.md#disabling-speculative-store-bypass) |
| assembly kernel, kernel | An inner piece of assembly that carries a contract on limbs and registers, for example a multiplication, a doubling or a loop over these. Lean's kernel is the part of Lean that checks proofs. | [12](12-search-measure.md) |
| back to back, frequent, infrequent | How often calls come: with no pause, close together, or with pauses that are long or unknown. | [A](A-lifting.md#register-width-and-call-rate) |
| base | The point multiplied by a scalar. In a run-time comb, any of the points that the initial doublings produce, such as $2^{96j}P$. | [4](04-variable-base.md#run-time-comb) |
| batch of divsteps, update | A batch performs 48 to 60 divsteps on words (24 to 30 in assembly without IFMA) and yields a matrix. The update then applies that matrix to the multi-word values. | [7](07-inversion.md#divsteps) |
| biased limb | A limb enlarged while the element modulo $p$ stays the same, which keeps later differences non-negative or gives later products a known size. | [9](09-field-scalar.md#unsigned-differences), [10](10-field-vector.md#accumulator-initialization-and-biased-limbs) |
| bit position | The index $i$ of a term $\pm2^i$ in a recoded scalar. | [4](04-variable-base.md#signed-odd-digits) |
| burst | A short run of independent vector operations. In chapter 13 these are multiplications that start on an empty pipeline. | [13](13-constant-time.md#mxcsr-dependent-timing) |
| byte plane, word plane | The same byte or word from every entry of a table, stored together, which lets one shuffle perform many lookups. | [5](05-fixed-base.md#batched-table-scans) |
| bytecode interpreter, program, handler | The interpreter with 33 instructions in the C and Rust implementations, a list of such instructions without any data-dependent branch, and the code for one instruction. Their names in the code are machine, program and unit; in the Go implementation's code a unit is one of Go's assembly routines. | [A](A-lifting.md#the-c-and-rust-implementations), [14](14-assurance.md#the-c-and-rust-implementations) |
| canonical | Said of a P-384 value below $p$, as opposed to any six words; in the routines for P-384 it means at most $p$. | [9](09-field-scalar.md#operand-classes) |
| certificate, checker | A certificate: a list of steps establishing a claim, which an untrusted program finds. A checker: a Lean function that replays the certificate, along with a theorem that the claim holds if the checker accepts. | [14](14-assurance.md#verified-checkers) |
| chain | The doublings and additions of $[k]P$, each depending on the one before. In a wider sense, any sequence of steps of this kind. | [4](04-variable-base.md#additions-on-and-off-the-chain) |
| chain (of a method) | The doubling and the addition of one of the other methods, as a list of bytecode instructions made from formula files. | [C](../code/small/C.md#other-methods-and-layouts) |
| claim | A statement $[s]G=R+[h]A$ of the kind found in Schnorr signatures; two further calls check such statements individually and in batches. | [8](08-verification.md#signatures-that-include-r), [C](../code/small/C.md#further-calls) |
| clearing | Zeroing, before a call on secrets returns, the registers and the stack that it has used. | [13](13-constant-time.md#clearing-secrets) |
| cofactor (addition) | A non-zero factor that multiplies both the numerator and the denominator of a slope. It fixes the scale of the sum. | [3](03-addition.md#levels-and-trees) |
| cofactors (inversion) | The two numbers that go through the same linear maps as $f$ and $g$ and yield the inverse. | [7](07-inversion.md#divsteps) |
| cold | Timed once other work has pushed the call's code and tables out of the first two cache levels (*displaced*) or out to *memory*. | [1](01-problem.md#timing-settings) |
| column (comb) | One position of the teeth, taking an entry from each table. | [5](05-fixed-base.md#signed-combs) |
| column (run-time comb, verification) | The points added at the same doubling. | [4](04-variable-base.md#run-time-comb), [8](08-verification.md#column-sums-off-the-critical-path) |
| column (multiplication) | The sum of the limb products that share a weight. | [9](09-field-scalar.md#representations-and-bottlenecks) |
| column step | The step $R\leftarrow2R+T$ of the shared method, which doubles the accumulator and adds a column through the parabola that is tangent at $R$ and passes through $T$. | [4](04-variable-base.md#one-sign-per-base) |
| combined double-and-add | A doubling and an addition computed together in one formula, by two sums or through a parabola. | [5](05-fixed-base.md#final-combination), [6](06-exceptions.md#ending-with-a-combined-double-and-add) |
| complete call, whole call | Everything from input bytes to affine output bytes, with recoding, tables, inversion and clearing included. | [1](01-problem.md#curves-and-operations) |
| constant time | No branch or address depends on a secret, and secrets enter only instructions whose timing is believed independent of their operands. | [1](01-problem.md#curves-and-operations), [13](13-constant-time.md) |
| contract | The stated conditions of a kernel on limbs and registers. In the proofs, it is the summary of a called piece of code or a loop body, a summary that every call reuses. | [12](12-search-measure.md#searching-for-instruction-schedules), [14](14-assurance.md#symbolic-execution) |
| control | A test of a test or checker on a case with a known outcome, in most cases a fault or a leak that is inserted on purpose and has to be detected. | [14](14-assurance.md#testing-the-model-and-the-parser), [timing test](../bench/ct/README.md#controls) |
| core cycles | Cycles at the frequency the code actually runs at. | [1](01-problem.md#timing-settings) |
| CPU feature word | The processor features, as bits, that the caller passes to the C implementation's `fastp_init`, ordinarily the answer of `fastp_cpu`; in the Rust implementation, the bits of a `Cpu`. | [SOUNDNESS](../SOUNDNESS.md#c-and-rust-implementations) |
| curve structure | The structure of the C and Rust implementations holding the bytecode programs, the tables of $G$ and the choice of backend and routines. Calls only read it. | [A](A-lifting.md#stored-state) |
| cycles at the scalar clock | Time multiplied by the frequency of scalar code, which charges wide vector code for a frequency that it lowers. | [1](01-problem.md#timing-settings) |
| dense (code), threshold | Code counts as dense when its weighted count of operations per cycle goes above the threshold where the frequency drops. | [11](11-machine.md#a-rule-for-frequency-transitions) |
| descent, walks | The two methods we use to search for shorter formulas. | [D](D-bounds.md#computer-searches) |
| detected, confirmed difference | A class of inputs whose times in the [timing test](../bench/ct/README.md), based on dudect, differ from those of ordinary inputs. If the difference recurs in new processes, it is confirmed. | [13](13-constant-time.md#timing-tests) |
| detection limit | The smallest delay that the timing test detects nine times in ten, or, for the finer test and the test of single processes, the size that is flagged half of the time. | [13](13-constant-time.md#timing-tests) |
| digit | The sum of the signed terms at $w$ consecutive bit positions, counting from the lowest. Being odd, it is never zero. | [4](04-variable-base.md#signed-odd-digits) |
| DIT | Arm's mode bit under which the instructions that Arm lists are specified to take a time independent of their data. On a core that has it, any program can set it. | [13](13-constant-time.md#dit-and-landing-pads-on-arm) |
| DOIT, DOITM | Intel's list of instructions with data operand independent timing, and the privileged mode under which the guarantee holds, starting with Ice Lake. | [13](13-constant-time.md#assumptions-about-instruction-timing) |
| double-and-add through a parabola | $2R+T$ obtained from the parabola that is tangent at $R$ and passes through $T$. | [3](03-addition.md#addition-through-a-parabola) |
| doubling as two sums | A doubling and two additions computed as $(R+A)+(R+B)$, without any doubling formula. | [3](03-addition.md#doubling-as-two-sums) |
| driver | The code that surrounds a function of the C, Rust or Go implementation and represents the caller of that function in a theorem on source text or LLVM IR. | [T11](../SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations), [T7](../SOUNDNESS.md#t7-parsers-of-c-llvm-ir-and-go) |
| dummy value | An ordinary scalar or point that is substituted under a mask for a scalar out of range or for an invalid point; the result is masked at the end. A routine is given the scalar 1 after a failed check. | [6](06-exceptions.md#reduction-to-integers), [13](13-constant-time.md#avoiding-repeated-words) |
| dump | A file of programs, constants and tables, written by the code of the C or Rust implementation and read by the proofs. | [SOUNDNESS](../SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations) |
| eight-multiplication form | The doubling in tangent coordinates in 4M + 4S. | [2](02-doubling.md#tangent-coordinates) |
| eight-way batch | Eight independent calls computed as one. Two further calls share the inversions of eight keys or signatures, and lanes and table scans can be shared too. | [4](04-variable-base.md#eight-way-batches), [5](05-fixed-base.md#eight-way-batches) |
| exceptional | Said of an addition with equal, opposite or infinite operands, and of any input on which a formula fails. | [6](06-exceptions.md#reduction-to-integers) |
| exceptional scalar | A recoded scalar that makes some addition of a layout exceptional. | [6](06-exceptions.md) |
| fast path, complete path, slow path | Code for public inputs that runs without tests and is checked at the end, and code that is correct on every input and takes over the decision when that check fails. A call that needs both is on the slow path. | [8](08-verification.md#fast-path-and-complete-path) |
| final combination | The lanes' results summed serially by Horner's rule. | [5](05-fixed-base.md#final-combination) |
| finer test | A timing test that asks whether the mean times of ordinary random inputs differ at all. | [13](13-constant-time.md#loaded-words-on-zen-3-and-zen-4) |
| five-round double doubling | Two doublings in five rounds of four lanes rather than six. | [2](02-doubling.md#four-lanes) |
| fold | Swapping the high part of a value for a shorter multiple of it that is congruent modulo $p$. | [9](09-field-scalar.md#reduction-for-p-384) |
| form (instruction) | In the tests of note 000015, a form is one line of assembly; in the tests on linked code, it is a mnemonic with the kinds of its operands and its immediates. | [note 000015](../../000015-processor-model/test/README.md), [linked code](../proofs/tools-linked/README.md#results) |
| form (kernel) | The graph of operations computed by an assembly kernel. | [12](12-search-measure.md) |
| form that stores the previous line | A doubling in 5M + 3S. Its state keeps the slope of the previous line and two differences of $x$-coordinates. | [2](02-doubling.md#variants-and-related-work) |
| free inputs, targets | Inputs are free if they are independent variables, and a program for them then works on all curves. The targets are the four values a doubling has to produce. | [D](D-bounds.md#computational-model) |
| frequency level, transition | The core runs at one of a few frequency levels, chosen according to the width and density of recent code. A transition is a move to a lower level. | [11](11-machine.md#frequency-levels) |
| half-delta | The divstep rule whose counter starts at $c=0$. | [7](07-inversion.md#divsteps) |
| half-size scalars | Two half-length scalars that take the place of the challenge when $R$ is part of the signature. | [8](08-verification.md#half-size-scalars) |
| hints (checker) | Steps that the arithmetic checker replays, for instance where to split a value. | [14](14-assurance.md#ranges-and-polynomials) |
| hints (scheduling) | `asm` statements, mostly empty, that tie a value to a register or impose an order on the compiler. | [9](09-field-scalar.md#compiled-c-and-rust) |
| homogeneous | A program is homogeneous if every factor of a multiplication has a single weight. | [D](D-bounds.md#homogeneous-programs) |
| idle instruction | A copy of a register to itself. The order search places such instructions in one loop. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| inconclusive | A fast path's third outcome. The complete path then decides. | [8](08-verification.md#fast-path-and-complete-path) |
| inner batch, hand-over | A run of divsteps on two packed words, and the short computation that sets up the next such run. | [7](07-inversion.md#packing-the-matrix) |
| instruction schedule | The order of a kernel's instructions along with its registers, encodings and padding. A searched schedule is one found by timing. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| interleaved timing | Timing two versions alternately in one process. | [12](12-search-measure.md#interleaved-timing) |
| kernel in formula order | A kernel written in its formula's order, without a search. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| landing pad | The marked instruction that an indirect branch has to land on where branch targets are enforced. | [A](A-lifting.md#landing-pads) |
| lane | One of the 2, 4 or 8 slots of 64 bits in a vector register, unless a different size is stated. | [1](01-problem.md#cost-of-a-formula) |
| lane assignment | What the lanes hold: one point per lane, one element across lanes, or one round across lanes. | [1](01-problem.md#lane-assignment) |
| layout | How digits and tables are arranged in a scalar multiplication; for a comb, its tables, teeth and columns. Chapter 6 also counts the order of the additions and their formulas as part of it. | [4](04-variable-base.md#additions-on-and-off-the-chain), [6](06-exceptions.md#the-layout-checker) |
| layout checker, layout file | The verified checker that either lists a layout's exceptional scalars or rejects the layout, and the *layout file* it takes as input, which lists the tables, lookups and group operations. For the routines on P-521 the layout does not come from a layout file: another checker ([Link](../proofs/NistP/Models/Link/README.md)) reads it from the assembly and passes it to this checker. | [6](06-exceptions.md#the-layout-checker), [14](14-assurance.md#formulas-and-scalar-multiplication) |
| level, tree | A level is a set of independent sums computed at one new scale. A tree adds points in pairs, one level after another. | [3](03-addition.md#levels-and-trees) |
| lifting (subtrees) | Putting two subtrees at one scale by multiplying the last cofactors of each by the other's scale. | [3](03-addition.md#cost-of-a-tree) |
| limb window | Four consecutive limbs in ring order, extracted from two registers. | [10](10-field-vector.md#p-521-with-limb-windows) |
| linear operation | An addition, a subtraction or a small multiple of field elements. | [2](02-doubling.md#cost-in-scalar-code) |
| lint | A script that checks text or disassembly against rules without following values. [One](../bench/uarch/lint_loads.py) scans x86-64 code for plain loads, masks and multiplications outside the MXCSR guard. Another checks the parts of the C that the proofs' parser does not see, and others check that the Rust uses only a subset, as its translation requires. | [13](13-constant-time.md#tracing), [T11](../SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations), [T13](../SOUNDNESS.md#t13-charon-and-aeneas) |
| magnitude | A bound, known when the code is written, on the limbs of a value. | [9](09-field-scalar.md#magnitudes) |
| marker | A high power of two added to $g$. The divsteps multiply it by a column of their matrix. | [7](07-inversion.md#packing-the-matrix) |
| matrix operand | The words derived from one factor of a Toeplitz matrix-vector product, which later multiplications by that factor can reuse. | [9](09-field-scalar.md#three-way-splitting) |
| merge | Joining the two accumulators of an IFMA column, the one for low halves and the one for high halves. | [10](10-field-vector.md#multiplication-with-ifma) |
| move, checkpoint | In the schedule search, a small change to a schedule, and an earlier saved version kept for comparison. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| multiplication | A product of two field elements. Squarings are included when multiplications are counted. | [1](01-problem.md#cost-of-a-formula) |
| mutant | A deliberately wrong definition or instruction, which a test must detect. | [14](14-assurance.md#testing-the-model-and-the-parser), [14](14-assurance.md#mutation-testing) |
| MXCSR guard | Running vector code between two fences with MXCSR set to 0x1fbf, then putting back the caller's value. | [13](13-constant-time.md#mxcsr-dependent-timing) |
| odd-digit lemma | Sums of terms $\pm2^i$ over disjoint non-empty sets of bit positions are never equal, opposite or zero. This also holds modulo $n$ as long as their absolute values total less than $n$. | [6](06-exceptions.md#the-odd-digit-lemma) |
| offset (comb) | A constant, built into one table of a comb, which ensures that lanes or columns sharing tables never add equal points. | [6](06-exceptions.md#final-combination-of-eight-lanes) |
| offset limbs | Floating-point limbs with a bias large enough that the leading bit of every product is fixed. | [10](10-field-vector.md#double-precision-floating-point) |
| one sign per base | The run-time comb of the shared method, with six bases, one-bit digits and one table of 32 points. | [4](04-variable-base.md#one-sign-per-base) |
| operand preprocessing | Forming shifted copies or sums of a factor's limbs, which several multiplications can share. | [2](02-doubling.md#comparison-and-measurements) |
| operation (vector) | A vector micro-operation. Loads, stores, copies and zeroings are not included in the counts. | [10](10-field-vector.md) |
| order | The sequence of instructions within a straight piece of the shared assembly. Orders found by timing are stored as data, and the generator rejects any order that places an instruction before one that it depends on. | [12](12-search-measure.md#implementation), [generator](../code/small/gen/README.md#orders) |
| order search | The search that finds the stored orders of instructions, by timing pieces of the shared assembly in the linked code. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| pacing | Spreading the dense parts of vector code over more cycles, by fences or other work, to stay below the threshold where the frequency drops. | [11](11-machine.md#staying-below-the-threshold) |
| paired inversions | The two inversions in signing, modulo $p$ and modulo $n$, run side by side. | [7](07-inversion.md#paired-inversions) |
| paired windows, merged digits | The layout of $[k]P$ that sums the points of neighbouring digits beforehand, off the chain. Paired windows are the two-digit case. | [4](04-variable-base.md#paired-windows) |
| pause | The time a program spends doing other work between two calls. | [11](11-machine.md#server-cost-by-backend) |
| pencil | The linear combinations of two cubics. | [D](D-bounds.md#other-planes-and-tripling) |
| per-key tables | Comb tables for a verification key that are computed once, then kept by the verifier and trusted as the key is. | [8](08-verification.md#per-key-tables) |
| period-three rule | Divsteps whose signs and increments depend on the step number modulo three. | [7](07-inversion.md#divsteps-with-public-signs) |
| pinning | In the Go implementation, keeping the runtime from stopping a goroutine between the first use of a key and the point where everything is cleared, with listed exceptions. | [Go](../go/README.md#pinning-the-goroutine) |
| plain load | `pop`, or `mov` of 64 or 32 bits or `movzx` of the first byte, at a base register plus a constant. | [13](13-constant-time.md#avoiding-plain-loads) |
| plane model, line model | A plane model is a birational map from the surface of pairs $(E,{\pm P})$, up to isomorphism, to the projective plane. Up to linear changes, the line model is the only one other than the slope plane in which doubling has degree four (argued). | [D](D-bounds.md#plane-models) |
| port bound | The lower bound on time set by the execution port with the heaviest load. | [1](01-problem.md#execution-ports-and-latency) |
| precomputed multiple of the key, stored multiples | The point $[2^h]A$, kept for a key $A$, halves the chain of a verification. Two further calls make and use two, three or six multiples, of which the first is the key, as teeth of a comb. The verifier must compute them itself and protect them as it protects the key. | [8](08-verification.md#a-precomputed-multiple-of-the-key) |
| probe | A short timed test of the core's state, for example its clock frequency or its sibling thread. | [12](12-search-measure.md#probes) |
| promise | What a bytecode program is proved to compute, stated in terms of numbers and points. | [14](14-assurance.md#the-correctness-statement) |
| quiet | A core, or a sample, is quiet when its SMT sibling thread is idle. | [12](12-search-measure.md#probes) |
| random scale, seed | In ECDH, the C, Rust and Go implementations keep a peer's point and tables at a scale derived from a seed of 32 random bytes. | [4](04-variable-base.md#random-scale) |
| recoder | An untrusted procedure used in verification. It proposes a list of digits, and the list is checked before it is used. | [8](08-verification.md#fast-path-and-complete-path) |
| reduction | Folding a double-width result back to field size and propagating its carries, done once per sum of products. | [1](01-problem.md#cost-of-a-formula) |
| rescaling | Moving a stored point from scale $F$ to a multiple of $F$. | [3](03-addition.md#scales-and-isomorphic-curves) |
| ring order | P-521's limbs numbered by their exponent in $ℤ[t]/(t^\ell-2)$. | [9](09-field-scalar.md#mixed-radix-representations-of-p-521) |
| round, depth | A round is a set of independent multiplications done in parallel. The depth of a formula is how many rounds it needs when width is unlimited. In a chain of doublings, rounds are counted per doubling, with neighbouring doublings overlapping. | [1](01-problem.md#cost-of-a-formula) |
| rules on loads | In x86-64 assembly on secrets, a secret is never read by a plain load, and a word loaded into a general-purpose register or the flags goes into an address or a conditional jump only if an `lfence` lies between them. The shared assembly adds a third rule for Granite and Emerald Rapids. In the code that is chosen on these cores, no loop reads secrets into general-purpose registers with eight-byte loads at a constant stride. | [13](13-constant-time.md#avoiding-plain-loads), [13](13-constant-time.md#loaded-words-on-zen-3-and-zen-4), [A](A-lifting.md#rules-on-loads) |
| run-time comb | The layout of $[k]P$ as a comb whose tables are built during the call. It begins by doubling, up to a few bases, and then sums their digits in lanes. | [4](04-variable-base.md#run-time-comb) |
| scalar search, vector search | The searches for instruction schedules of scalar and of vector test kernels on x86-64. | [12](12-search-measure.md#searching-for-instruction-schedules) |
| scale, common denominator | A point is at scale $F$ when it is stored as $(xF^2,yF^3)$, an affine point on the isomorphic curve $y^2=x^3+aF^4x+bF^6$. Points sharing a scale add like affine points. | [README](../README.md#background), [3](03-addition.md#scales-and-isomorphic-curves) |
| scale (slope plane) | The common factor of a state of the slope plane. | [2](02-doubling.md#recovering-the-scale) |
| scaled curve | The curve that has $(fx,f^2)$ as a point for $f=f(x)$. It is isomorphic to the original when $f$ is a square, and otherwise to the twist. | [4](04-variable-base.md#ecdh-from-the-x-coordinate), [8](08-verification.md#half-size-scalars-for-ecdsa) |
| selection | The choices that detection makes for a core: a backend, its widths and fences and, on some cores, routines. | [11](11-machine.md#server-cost-by-backend) |
| sequential additions | Affine points added one by one at nine multiplications each, with $Y$ formed only at the end. | [3](03-addition.md#sequential-additions) |
| server cost | The time of a loop containing one call and other work, less the time of that loop without the call. | [1](01-problem.md#timing-settings) |
| set (of routines) | The routines selected for a backend by a CPU feature word that contains `FASTP_TUNED`. | [SOUNDNESS](../SOUNDNESS.md#c-and-rust-implementations) |
| seven-multiplication forms | Doublings in tangent coordinates in seven multiplications. The first form (4M + 3S) saves a multiplication in $N'$, the second (4M + 3S) saves one in $L'$, and the 2.5M + 4.5S form, with more squarings, updates $Z$ once for every two doublings. | [2](02-doubling.md#seven-multiplications), [2](02-doubling.md#other-seven-multiplication-forms) |
| short chain | The doublings and additions that end a run-time comb, applying Horner's rule over the columns. | [4](04-variable-base.md#run-time-comb) |
| single-table windowed method | The layout of $[k]P$ with ordinary windows and one table of odd multiples. | [4](04-variable-base.md#single-table-windowed-method) |
| slope plane | The projective plane of $(\sigma:t:e)$. For $P$ of order above four, the point determines the curve and $\pm P$ up to isomorphism. A doubling in it is two rounds of four multiplications. | [2](02-doubling.md#the-slope-plane) |
| spare bit positions | Bit positions past those the scalar needs. They fix the top signs of a comb. | [6](06-exceptions.md#final-combination-of-eight-lanes) |
| SSBD | Speculative store bypass disable, a per-thread setting. | [13](13-constant-time.md#reload-timing-on-ice-lake) |
| stamp | The word that ties a stored curve structure, key or peer to its backend and layout. | [C](../code/small/C.md#stored-curves-keys-and-peers) |
| stand-in | A function that takes the place of a call in a theorem on source text or LLVM IR: a call of the bytecode interpreter of the C and Rust implementations (`shim` in many proofs) or, in Go, of another package or of a few of the Go implementation's own functions. | [SOUNDNESS](../SOUNDNESS.md#c-and-rust-implementations), [SOUNDNESS](../SOUNDNESS.md#t12-interface-between-layers-in-the-go-implementation) |
| start | The point $2P$ at which the accumulator begins. For multiples of one point it keeps the column steps free of exceptional cases. The combs of the Go implementation begin there. In the C and Rust implementations, the combs for a point used in one call and most of verification begin there. | [6](06-exceptions.md#starting-from-2p) |
| step bound (inversion) | A number of divsteps proved to suffice for every reduced input, as distinct from the [step bound of a definition](#marks-and-evidence). | [7](07-inversion.md#step-bounds) |
| stored peer tables | Comb tables for an ECDH peer's point, computed just once at a random scale and kept private. | [4](04-variable-base.md#stored-peer-tables) |
| stub | A short function that represents the caller in a theorem about the shared assembly. | [SOUNDNESS](../SOUNDNESS.md#c-and-rust-implementations) |
| symbolic executor | The checker that executes assembly on symbols. On secrets it accepts only when every address is a pointer plus a constant and every branch condition and observed value is a constant or a pointer. | [14](14-assurance.md#symbolic-execution) |
| symmetric form | The chord formula evaluated from the midpoint of its inputs, at five multiplications for each sum of a level. | [3](03-addition.md#the-symmetric-form) |
| `SysV`, `Strict`, `Ordered`, `Aapcs` | The statement proved about an x86-64 function (result, memory, trace, clearing), two stricter statements, and the AArch64 counterpart of the first. | [14](14-assurance.md#the-correctness-statement), [14](14-assurance.md#stricter-statements-and-aarch64) |
| table lookup, table scan | A lookup by a secret index reads every entry of the table. A scan is such a pass through an entire table, and a batched scan does many lookups. | [5](05-fixed-base.md#batched-table-scans) |
| tag bit | Bit 15, which is set in stored digits to keep four small digits in a word from passing for an address. The Go implementation sets it for secret digits, and the C and Rust implementations set it in the AArch64 assembly and the portable code. | [13](13-constant-time.md#apple-m2) |
| tangent coordinates | $(X,N,Z,L)$, Jacobian coordinates extended by the numerator of the tangent slope. | [2](02-doubling.md#tangent-coordinates) |
| tangent identity | $`f'(x_3)=(x_3-x_1)(x_3-x_2)-2\lambda y_3`$. Through it, the line that produces a point yields the numerator of that point's tangent slope. | [2](02-doubling.md#the-tangent-identity) |
| three-point addition | Three points added in one step, through a parabola. | [3](03-addition.md#addition-through-a-parabola) |
| tooth, row | A tooth is one of the evenly spaced bit positions that jointly index a table of a comb. When the bit positions are laid out in columns, every tooth gives a row; in a run-time comb, every base does. | [5](05-fixed-base.md#signed-combs), [A](A-lifting.md#design-of-the-c-and-rust-implementations) |
| tower | The ring of P-521's limbs expressed as one small ring over another, which lets a multiplication split in each. | [9](09-field-scalar.md#vector-assisted-multiplication-for-p-521) |
| trace, observer | The trace is the list of what an observer records of a call: instruction and memory addresses, and values that time may depend on. These include the words of plain loads on x86-64, whereas no loaded word is observed on AArch64. | [14](14-assurance.md#the-correctness-statement), [13](13-constant-time.md#proofs) |
| 2M + 6S form | The doubling in four rounds of two multiplications. | [2](02-doubling.md#two-lanes) |
| warm | Timed with calls back to back. | [1](01-problem.md#timing-settings) |
| warm-up period | The time for which wide vector code runs slowly after a pause in which the wide vector units were powered down. | [11](11-machine.md#power-down-and-warm-up-of-wide-units) |
| weight (formula) | The power of $u$ that multiplies a value when the scale ($Z$ in Jacobian coordinates) is multiplied by $u$. | [2](02-doubling.md#weights-and-lower-bounds) |
| weight (limb) | The power of two, or of $t$, at which a limb or a column stands. | [9](09-field-scalar.md#mixed-radix-representations-of-p-521) |
| weight (batch) | In batch verification, the random multiplier applied to one signature's relation. | [8](08-verification.md#batch-verification) |
| width (vector) | The size of a register: 128, 256 or 512 bits. | [11](11-machine.md#warm-timings-by-register-width) |
| window | A few doublings of the accumulator followed by the addition of one table entry. | [3](03-addition.md#additions-between-doublings) |
| word product, limb product | A multiplication of two 64-bit words giving 128 bits, or a multiplication of two limbs. | [9](09-field-scalar.md#representations-and-bottlenecks) |
| work area, workspace | The scratch memory that a caller provides when calling the C or Rust implementation, and the scratch memory that a call of the Go implementation draws from a pool. | [A](A-lifting.md#stored-state), [A](A-lifting.md#the-go-implementation) |

## Names in code, data and proofs

Identifiers, comments, CSV rows and Lean files contain some words that the text either does not use or uses with a different meaning. The words occurring in the ids of formula files are listed in the formula catalogue's READMEs ([lanes](../formulas/catalogue/lanes/README.md), [shipped](../formulas/catalogue/shipped/README.md)), and the page on the bytecode interpreter of the C and Rust implementations has [a list of its terms](../code/small/MACHINE.md#terms-used-in-the-code).

| word | term in the text |
|---|---|
| small, small code, `Small` | the C and Rust implementations. In rows of times, `small` denotes the C implementation unless the compiler is rustc, `small-rust` denotes the Rust implementation, and an extra word names a build or setting, as in `small-no-routines` |
| Go package, `small-go`, `GoSmall` | the Go implementation |
| field (ifma, avx2, portable and so on) | backend of the C, Rust or Go implementation |
| machine, program, unit | in the C and Rust implementations, the bytecode interpreter, a program and a handler; in the Go implementation, a unit is one of Go's assembly routines; in the proofs, `Isa` is the processor model of note 000015, and `Machine` is what this note adds to it |
| harness | benchmark program |
| product, square | multiplication, squaring |
| frame, over F | scale, common denominator; in the C, Rust and Go implementations, `frame` is an allocator for elements |
| free factor | cofactor |
| running sum | accumulator |
| ladder | in the family [`shipped`](../formulas/catalogue/shipped/README.md) of the formula catalogue, the chain of $[k]P$, which is not a Montgomery ladder; in the family `addition`, a ladder step without a table |
| join | final combination; in the C, Rust and Go implementations, the column steps |
| step, `STEP`; `TWICE`; `BASE`, `TIMES` | in the C and Rust implementations, step is the column step and `STEP` is the instruction that repeats it; `TWICE` is the instruction that repeats the doubling in the slope plane; `BASE` and `TIMES` are the instructions that call a routine for $[k]G$ and for $[k]P$ |
| side | in the C, Rust and Go implementations, one of the combs that a scalar multiplication reads (one, or two in verification); in the AArch64 generator of the shared assembly, the vector lanes or the general registers |
| kept; once, seen | in the C, Rust and Go implementations, a comb stored across calls; the run-time comb of a point used in one call |
| fused step | combined double-and-add |
| run, `run-of-nine` | sequential additions; a run of doublings means a chain of consecutive doublings |
| `textbook`, `modified`, `seven-first`, `seven-second`, `six-squares`, `five-round-pair`, `plane` | the standard doubling, doublings that carry a power of $Z$ (modified Jacobian among them), the first and second seven-multiplication forms, the 2M + 6S form, the five-round double doubling, the slope plane |
| `seven-squares`, `seven-pair` | seven-multiplication forms in 3M + 4S, and pairs of doublings in fourteen multiplications, the 2.5M + 4.5S form among them |
| `textbook`, `tangent`, `seven` in the rows `doubling` of `vector.csv` | the best of [several families](../bench/ablations/vector/races.py): `textbook` with `modified`, `tangent` with `five-round-pair`, and all four `seven-` families |
| shape | layout |
| schedule, schedule file | layout, layout file; for formulas, an assignment of multiplications to rounds |
| order | instruction schedule; in the generator of the shared assembly, the sequence of the instructions in a piece |
| plain, `PLAIN=1` | kernel in formula order; the shared assembly in the generator's order |
| race | interleaved timing |
| phase | alignment; in `layouts.csv`, a part of a call |
| split, split scalar | run-time comb; the name of gen/split521.go refers to something else, the cutting of words into halves |
| one table | single-table windowed method |
| look-up | table lookup |
| `mul_base`, `mul`, `mul2`; `x8` | in rows of times and in the proofs (where the first is `mulBase`), $[k]G$, $[k]P$ and double-scalar multiplication respectively; in names of layout files, eight-way batch |
| core, `Cores`; `Shell` | in the proofs, a whole $[k]G$ or $[k]P$ ([shared modules](../proofs/NistP/Cores/README.md)); a model of the code around such multiplications, with dummy values and masks |
| `fastp_prepare_key`, `fastp_verify_prepared` | per-key tables |
| `fastp_multiples`, `fastp_verify_multiples` | stored multiples of the key |
| `fastp_prepare_peer`, `fastp_ecdh_prepared` | stored peer tables |
| pass, group, joint | batch of divsteps, inner batch, hand-over |
| veil | alternating-bit mask |
| mark | in the Go implementation, tag bit |
| doubles; open | double-precision floating point; for public numbers, in floating point (but gen/open521.go writes integer arithmetic for secrets) |
| close, ripple | carry propagation, full carry chain |
| raise, raised | bias, biased limbs |
| `11-plain`, `one-cut`, `two-cuts` | no, one and two levels of Karatsuba |
| park | in the AArch64 generators, storing values that have to wait |
| reader | parser |
| flag, `stands`, limit | detected difference, confirmed, detection limit |
| `cold-l2`, `cold-mem` | cold, displaced and from memory |
| wake | power-down and warm-up |

## Instructions and registers

| name | meaning |
|---|---|
| `mulx` | A 64 × 64 → 128-bit product that can write to any two registers and does not change the flags (BMI2). |
| `adc`; `adcx`, `adox` | Addition with carry; additions carrying through two distinct flags (ADX). |
| `bzhi` | Clears the high bits of a word from a variable position upward (BMI2). |
| `lfence` | A fence that holds later instructions until all earlier ones are complete. |
| `vpmuludq` | A 32 × 32 → 64-bit product in each lane. |
| IFMA, `vpmadd52` | Adds the low or the high 52 bits of a 52 × 52-bit product to each lane (AVX-512). |
| FMA | A double-precision fused multiply-add; the result is rounded once. |
| `pshufb` | A byte shuffle within 16 bytes: each output byte is either the byte named by its control or zero. The Arm counterpart is `tbl`. |
| `vpermd`, `vpermi2d`, `vpermb` | Permutations of 32-bit words drawn from one or two registers, and of bytes. |
| `valignq` | Extracts a run of consecutive lanes from two concatenated registers. |
| `vpternlogq` | Computes any bitwise function of three inputs. |
| `vzeroupper` | Sets to zero the bits above the low 128 of vector registers 0 to 15. |
| MXCSR | On x86-64, the control register for vector floating point; it holds the rounding mode and six exception flags. |
| AMX | Intel's matrix registers; any thread that has used them receives larger signal frames. |
| `mul`, `umulh` | The low and the high half of a 64 × 64-bit product on Arm. |
| `smlal` | Multiplies two pairs of signed 32-bit limbs and accumulates the products in two 64-bit sums (NEON). |
| `mla`, `sqrdmlah` | Add to each lane, respectively, the low word of a product and the rounded high word of twice the product (SVE2). |
| `sb`; `dsb`, `isb` | The speculation barrier of Arm, and the pair used in its place where it is missing; a call runs one after it has set DIT. |
| `bti c`, `endbr64` | Landing pads on Arm (branch target identification, BTI) and on x86-64. |

## Processors

Each core's clock and timing properties listed below were measured on one to three hosts ([clock](../bench/clock/README.md), [benchmark](../bench/RESULTS.md#machines)). Frequency levels vary with the part as well as with the core. The discussion of clock frequency and register width is based largely on Cascade Lake, Ice Lake and Granite Rapids.

Chapter 1 covers [execution ports](01-problem.md#execution-ports-and-latency). [Frequency levels](11-machine.md#frequency-levels) and the [other cores](11-machine.md#other-cores) are treated in chapter 11. For guidance on [register width and call rate](A-lifting.md#register-width-and-call-rate) and [data-dependent timing](A-lifting.md#processors), see appendix A. The timings are collected in [appendix E](E-results.md), and the routines are listed for each core in [a table](../code/small/MACHINE.md#routines).

| core | maker | relevant properties |
|---|---|---|
| Cascade Lake | Intel | no IFMA; idle wide units are powered down, and even dense 256-bit code lowers the frequency |
| Ice Lake | Intel | IFMA; idle wide units are powered down, and the frequency drops with 512-bit code and, at times, with dense 256-bit code |
| Sapphire Rapids | Intel | IFMA; no unit is powered down [within 5 ms](../bench/clock/README.md#sapphire-rapids), and the frequency is 3% lower for 4 ms after dense code |
| Emerald Rapids | Intel | IFMA; the frequency [drops by the same step](11-machine.md#sapphire-and-emerald-rapids) as on Sapphire Rapids, but after fewer kinds of call; signs of a [data-dependent prefetcher](13-constant-time.md#granite-and-emerald-rapids) |
| Granite Rapids | Intel | IFMA; no warm-up period is observed after [pauses of 10 µs to 1.5 ms](../bench/clock/README.md#granite-rapids) on the one host where pauses were timed, and the frequency tracks the load; signs of a prefetcher with the same trigger |
| Zen 2 | AMD | no IFMA |
| Zen 3 | AMD | no IFMA; register width triggers [no frequency transition](../bench/clock/README.md#zen) on Zen 3 to 5 |
| Zen 4 | AMD | IFMA; 512-bit instructions take two cycles |
| Zen 5 | AMD | IFMA; 512-bit instructions take one cycle |
| Neoverse N1 | Arm | one word product in seven cycles; no DIT |
| Neoverse V1, V2 | Arm | a word product every cycle; DIT; V2 has SVE2 |
| Neoverse N3 | Arm | DIT; SVE2 |
| M2, M4 | Apple | DIT; a [data-dependent prefetcher](13-constant-time.md#apple-m2), which DIT stops on the M4 but not on the M2 ([runs](../bench/ct/results/marked-apple.txt)) |
