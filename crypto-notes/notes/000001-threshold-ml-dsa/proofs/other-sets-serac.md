# Serac on ML-DSA-44 and ML-DSA-87

The present file extends [Serac](serac.md) from ML-DSA-65 to the other two parameter sets of FIPS 204; [the page on other sets](../ideas/across/other-sets.md) relies on it. Its theorem bounds a forger against Serac on ML-DSA-44 or ML-DSA-87, with keys made by a dealer or by key generation, by key-only forgery against ML-DSA itself with the same parameter set. The proof is done on paper, against static corruption and classical attackers. It consists of a list of changes to the ML-DSA-65 proofs in three files: [the base](serac.md); [the joined file](serac-keys.md), which adds key generation; and [Serac's robust form](serac-robust.md) (below, the robust file). Each set goes by its number: 44, 65 or 87.

Moving to ML-DSA-87 changes the constants and how the key is drawn. Beside these, it takes the rules on profiles and formats of section 1. In ML-DSA-44 the commitment is rounded to 44 arcs, which is not a power of 2. With 16 arcs the four top digits of a [core](cores.md) wrap automatically, but with 44 they do not, and section 2 gives the top a new form. In that form the arc is represented separately modulo 4 and modulo 11, sums modulo 11 come from adders and a closing table, and the dither has to be uniform modulo 11 as well as modulo 4. Section 2 also finds three cheaper forms that leak (one leaks the key) and offers an option where the first dither piggybacks on the core. Both sets need key coefficients on five values, and keys of this form are drawn in section 4. One short table of 16 magnitudes is enough for all three sets. Section 5 extends the robust form to these sets. In that form, on ML-DSA-44, every dealer additionally proves its value modulo 11 through its own tie, and audits read the picks. Sections 6 and 7 list the changes to the specification and what dropped rules expose.

Tables A to D are [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They list only the rows that differ. All other steps and tests are as in the three files and [the specification](../specs/serac.md).

## 1. Constants

$`N \le 25`$. A set has $`n_z`$ places of $`\mathbf{z}`$, $`n_w`$ places of $`\mathbf{w}`$ and $`\mathsf{a} = (q - 1)/2\gamma_2`$ arcs. The prime $`P`$, the coin, the kit and its 64 cells are those of the base. A row names a table of variance $`\sigma_{\rm t}^2`$, a ring of $`n`$ bits and a scale $`k`$. Put $`\Delta = kq/2^n`$, $`g = (P - 1)/2kq = 330 \cdot 2^{16}/k`$, $`L = 2^n/\sigma_{\rm t}^2\Delta`$ and $`B = \nu_0/\sigma_{\rm t}\Delta`$. The level $`\Lambda`$ is $`9.05B`$, rounded up so that $`64\Lambda/L`$ is a multiple of $`2^{-20}`$, which the rounding of Table 2 covers. The noise has $`h_0V_1 \ge V_{\rm s} + (\Sigma_0)_1`$. The key test asks $`\Gamma_0 \le y_1`$ and $`\sum_{i = 1}^{127}\Gamma_i^2 \le y_2`$, a challenge is admitted if $`\sum_{i = 1}^{127}(cc^\ast)_i^2 \le y_3`$, and $`\tau y_1 + 2(y_2y_3)^{1/2} \le \nu_0^2`$. **In $`\mathsf{T}(c)`$ read $`\tau`$ for 49.** With 49 left in, signatures verify and the bound is void: on 44 a signature verifies although the test has missed $`\theta`$ by $`10g\Gamma_0`$.<sup>[measured](../code/calc/variants/sets_serac_inputs.py)</sup> **A tag modulo $`q`$ joins only the values of $`\psi'`$ at a slot of the NTT, four or eight.** The window is $`[\kappa'^+ + \mathsf{a}\beta, q - \kappa'^- - \mathsf{a}\beta)`$.

**Two tables.** The *long* table is the base's: 32 magnitudes, $`\sigma_{\rm t}^2 = 9`$, 60 compared bits and $`V_{\rm s} = 1.7\Delta^2`$. The *short* table is made by the same rule on 16 magnitudes, with $`\sigma_{\rm t}^2 = 16/5`$, masses in units of $`2^{-56}`$, four index bits, 52 compared bits and $`V_{\rm s} = 2.4\Delta^2`$. Its value is $`\sum_{i \lt 4}2^i(m_i \oplus \mathsf{s}) - 15\mathsf{s}`$, with bit $`i`$ lifted modulo $`2^{n - i}`$ and $`\mathsf{s}`$ modulo $`2^n`$. In a ring of 16 bits it takes 67 gates (11 products of index bits, 52 carries and four bits of the magnitude) and 74 bits of squares (16 + 15 + 14 + 13, and 16 for the sign) per place, against 91 and 92 for the long table on 17 bits. Read $`2^n`$ for $`2^{17}`$ and $`2^{n - 1}`$ for $`2^{16}`$ in all three files where they belong to the ring of the nonce, and not in $`P`$ and $`g`$. At $`n = 16`$, $`\lfloor Pr/2^n\rceil`$ is $`660qr + \lfloor r/2^{15}\rfloor`$.

**Table 1.** Constants of the protocol.<sup>[computed](../code/calc/variants/sets_serac_table.py)</sup>

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| $`n_z`$; $`n_w`$; $`\mathsf{a}`$ | 1,024; 1,024; 44 | 1,280; 1,536; 16 | 1,792; 2,048; 16 |
| $`\tau`$; $`\beta`$ | 39; 78 | 49; 196 | 60; 120 |
| $`y_1`$; $`y_2`$; keys that pass | 2,200; 749,400; 0.992 | 9,125; 10,212,485; 0.991 | 3,780; 1,274,398; 0.991 |
| $`y_3`$; challenges that pass | 1,300; 0.999 | 1,700; 0.985 | 3,000; 0.998 |
| $`\nu_0`$ | 385 | 843 | 592 |
| $`\Sigma_0`$; least $`h_0V_2`$ | $`(4 \cdot 930^2, 930^2)`$; $`940^2`$ | $`(32 \cdot 1183^2, 1183^2)`$; $`1200^2`$ | $`(32 \cdot 941^2, 941^2)`$; $`950^2`$ |
| long table: $`n`$; $`k`$; $`L/B`$ | 16; 40, 48, 55, 64; 56.7 | 17; 320, 384, 480; 51.8 | 17; 320, 480; 73.8 |
| short table: $`n`$; $`k`$; $`L/B`$ | 16; 80, 88; 95.2 | 17; 640, 660; 86.9 | 16; 220, 264, 320; 61.9 |

**Sizes of the engine.** The *sizes* are $`\ell`$ and $`\ell'`$, the degrees $`d`$ of $`\mathbb{F}`$ over $`\mathbb{F}_q`$ and $`d'`$ of $`\mathbb{P}`$ over $`\mathbb{F}_P`$, the sums $`n_\rho`$ of a link, the cap on the numbers of a dealer, and the lengths of keys and digests. All that follows holds at the sizes of the base and at any others for which the engine's theorem holds, if $`n_\rho \le d`$ and $`d`$ is at least 4 on 44 or 8 on 87. ML-DSA-65 keeps the sizes of the base. We also bound two more lists, from [the file on the machinery](other-sets-machinery.md): $`(\ell, d, d', n_\rho) = (192, 9, 4, 6)`$ with $`2^{17}`$ numbers for ML-DSA-44, and $`(272, 12, 6, 9)`$ for ML-DSA-87, with $`\ell' = \ell`$. **Profiles and terms follow [the rule on profiles](other-sets-machinery.md#7-changes-of-specification) (item 7), and keys the rule on formats (item 8).** This replaces $`n_\rho = 9`$ and $`\ell, \ell' \ge 256`$ in the joined file. Else a key of ML-DSA-87 signs on seeds of 26 bytes, either on a set-up for ML-DSA-44, where it also rests on ML-KEM-768, or, if the rule on pairs of set and sizes is left out, on one that names ML-DSA-87 with the sizes for ML-DSA-44.<sup>[measured](../code/calc/variants/sets_serac_inputs.py)</sup> With points in $`\mathrm{GF}(32)`$, $`\ell`$ and $`\ell'`$ rise to a multiple of 5. Let $`\mathsf{k}_{\min}`$ be the least of $`2^\ell`$, $`2^{\ell'}`$, $`q^d`$ and $`P^{d'}`$.

**Table A.** The profile, in each role. It comes from the caller. A party refuses it at a failed test, and then stores nothing. The rows on 44 use the terms of section 2.

| Part of the profile | Read as | Source and test |
|-|-|-|
| set, sizes, forms of set-up and streams | tested | items 5 and 7; the terms of the set-up and of the run for pair keys name the same four |
| table, $`n`$, $`k`$ | tested | one entry of the last two rows of Table 1, in the column of this set |
| all other constants | formed | from set, table, $`n`$, $`k`$ and $`h_0 \le 24`$: lengths, $`\tau`$, $`\beta`$, $`y_1`$ to $`y_3`$, $`g`$, $`\Lambda`$, the tables of the coin, the second form, both chains of the noise, rings, tags, windows, and groups of rows and of weights by item 1 |
| stages and blocks | tested | they cut the $`n_w`$ places, each once, and each signer opens half of them or more, beside the bounds on cores |
| contexts that are kept for other roles | trusted; tested | item 8; the list holds all strings of that item |
| on 44: $`j`$, $`j_2`$, form of the top | tested | $`1 \le j_2 \le j \le 11`$ and $`j_2 \le b`$; binary |
| chains of $`\mathbf{E}`$ and $`\mathbf{E}'`$, and the part that words of four bits take | tested; formed | **both matrices are formed from their chains,** beside the tests on cores for $`\mathbf{E}`$, and the named part gives the same lines; widths, constants of complements, $`n''`$, $`n_c`$ and ranges follow from the chain by section 2 |
| adders and closing tables | tested | one plan for each line or pair of lines that a batch can meet; each bit enters one adder or the table; **on all inputs a table gives one word for each residue,** distinct residues have distinct words, and the word names the weighted sum of its columns |
| form of the dither; the option | trusted | plain or through a chain; with the option or without; one for the life of the key |
| $`\mathbf{E}'`$ | tested | **it keeps its rank modulo 11** for the $`f`$ of the key, and has $`T`$ columns at most |
| rules for roles and groups | tested | from $`S`$, turn and place they give $`f`$ distinct holders of the $`l_j`$ in $`S`$, one signer for each column, all distinct, and **groups that cut the places of an attempt, each place once,** inside one slot, where **each place of a group takes a line of its own** |
| the option | tested | $`\mathbf{E}`$ **keeps its rank modulo 11,** all dealers are signers, the dither runs through $`\mathbf{E}' = \mathbf{E}`$ on its groups and lines with the dealer of each column as its signer, and the form is not the robust one; at $`k' = 1`$ the $`f`$ leaders are signers, and they and their set count as $`f + 1`$ columns |
| values modulo 11 | tested | not on layout (d) with strings of four bits |

## 2. The rounding on 44 arcs

A core sums hidden numbers in binary, and on 16 arcs its top four digits wrap by themselves. On 44 arcs we let the low digits run with no modulus, so that their carries form a small integer, and we keep the arc modulo 4 and modulo 11 apart, both in bits. Write $`[x, y] = 33x + 12y \bmod 44`$ for the residue in $`[0, 44)`$ that is $`x`$ modulo 4 and $`y`$ modulo 11.

**The ideal step.** $`\mathcal{F}^{44}_{\mathsf{core}}`$ is [F<sub>core</sub>](cores.md#1-what-the-signers-assume) on blocks only, with 44 for 16, 1,024 for 1,536 and 512 for 768. A row has $`j_2 \le j \le 11`$ in place of $`r_2 - 4`$ and $`r - 4`$. A cell has the width $`\Gamma_{\rm c} = (q - 1)/(44 \cdot 2^j)`$, $`\mathbf{J}`$ lies in $`\mathbb{Z}_{44 \cdot 2^j}`$ **on multiples of** $`2^{j - j_2}`$, and $`\mathbf{x} = \xi' + 44\Gamma_{\rm c}\mathbf{J}`$. In step 3 the parts of the dither that no party of $`C^+`$ knows have a public joint distribution that reads no item and no other attempt, and given the other parts $`\mathbf{U}'`$ modulo 44 is uniform on all places together. **Step 7 opens $`\psi' = \mathbf{x} - 44c^\ast\mathbf{s}_2`$, and 44 stands for 16 in each $`\sigma_v`$, in tags, in the terms, in the points and the window of a stage, in the second wire of Release and in hop 8.** Lemma 1 on cores reads no modulus.

**Sums modulo 11.** Since $`2^5 \equiv -1`$, a bit of weight $`\pm2^i`$ goes to *column* $`i \bmod 5`$, as it is or as its complement beside a public constant. An adder takes two or three bits of a column, leaves their sum there and puts their carry into the next column, in one Show. A *closing table* turns the last five or six bits into a *code word* of four bits, one word for each of the 11 residues, in four to six Shows of degree two. The profile fixes the adders and the table for each line of $`\mathbf{E}`$, or for each pair of a line of $`\mathbf{E}`$ and a line of the matrix $`\mathbf{E}'`$ below. The tables are [listed](../code/calc/variants/_sets_serac_top.json) and hold on all inputs.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup> **The word must be a function of the residue,** since other bits would show the carry. A matrix *keeps its rank modulo 11* if each combination of its lines with coefficients in $`\mathbb{Z}_{11}`$, not all zero, has more than $`f`$ nonzero entries modulo 11. Sums and differences of lines are not enough as a test: the five listed matrices that lose their rank modulo 11 pass it.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup>

**A new block.**
1. Dealer $`p`$ inputs $`B_p`$ with its tie, as on cores. For $`a_p = -\xi_p \bmod 44`$ it inputs bit 1 of $`a_p \bmod 4`$, with an own claim (bit 0 is linear), and the four bits of $`\alpha_p = a_p \bmod 11`$, with no claim. Put $`i_p = \lfloor B_p/2^{23 - b}\rfloor`$.
2. The chain of $`\mathbf{E}`$ adds the $`i_p`$ over the integers. Each sum has as many digits as its largest value needs, and a subtraction complements a word on its own digits. On words of zeros a line gives $`2^bn'' - n_c`$ with $`0 \le n_c \lt 2^b`$. Write its output as $`2^bC + I`$ with $`I \lt 2^b`$. Keep the top $`j_2`$ digits of $`I`$ with their products, as on cores.
3. Keep the two bits of $`\sum_pE_pa_p + C - n'' \bmod 4`$. The upper one takes one Show, of the second symmetric form of the lower column.
4. The $`\alpha_p`$ pass through the same chain, or through the part of it that the profile names, and join the bits of $`C`$ in the columns. **A word of four bits counts as 15 in all sums and complements of a chain,** here and for the picks below, since cheaters can enter such words. Adders leave at most seven bits, which stand for $`\sum_pE_p\alpha_p + C - n''`$ modulo 11.

With leaders, their set gives $`B_0`$, $`a_0 \bmod 4`$ and $`\alpha_0`$ as values of the set. A carried block brings $`\xi'`$, the kept digits with their products, the two bits and the kept columns, at addresses that name line, column and index.

**An attempt.**
1. *Dither.* At each place the profile names $`f`$ signers, each with two bits $`l_j`$ known to it, and their set gives $`l_0`$ as a value of the set. $`\mathbf{U}'`$ is the integer sum of the parts below, and $`u'_0`$ is held modulo $`q`$ too.
   - *Plain.* These signers also have a *picked* number $`h_j`$ each, the set gives $`h_0`$, uniform under 11 by the engine's rule for a value modulo $`m`$, and the parts are $`u'_j = [l_j, h_j]`$.
   - *Through a chain.* The profile fixes a matrix $`\mathbf{E}'`$ with its chain, and its rule gives groups of places of one attempt and slot, the line of each place, and distinct signers for the columns of $`\mathbf{E}'`$. Each of these signers picks one $`h_j`$ for the group, and on line $`l`$ the parts are $`u'_j = [l_j, E'_{l,j}h_j]`$ (with $`l_j = 0`$ if it has none) and $`u'_0 = [l_0, 0]`$.
   - **Layout (d) of the engine does not serve values modulo 11 on strings of four bits,** where it costs $`2^{-55}`$ per value. At fixed positions such a value reads four bytes under $`11\lfloor2^{32}/11\rfloor`$, modulo 11, with the spares of that layout.
2. *Picks.* For its $`n_{\rm p}`$ picks in a slot of a batch a signer has $`\lfloor16n_{\rm p}/11 + 10n_{\rm p}^{1/2}\rfloor + 64`$ *candidates* of four bits known to it. **Candidates and the $`l_j`$ sum over all sets without their owner.** In round 1 it notes one flag for each, which is set if the candidate is under 11. Pick number $`i`$ is the $`i`$-th candidate with a flag. An honest note has fewer than $`n_{\rm p}`$ flags with chance under $`2^{-114}`$.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup>
3. Signer $`j`$ forms $`\mathbf{d}_j = \mathbf{W}_j + (\mathbf{u}'_j + L_j(\mathbf{u}'_0 - \xi')(j))/44 + \mathsf{pad}_j`$. The reply is $`\mathbf{J}/2^{j - j_2}`$. The carry $`\varsigma`$ out of the kept digits and $`\mathbf{J} \bmod 2^j`$ is formed as on cores.
4. One Show adds the two kept bits, $`\varsigma`$ and the $`l_j`$ modulo 4. Adders and a closing table sum the kept columns, $`\varsigma`$ and the $`h_j`$, which first pass through the chain of $`\mathbf{E}'`$ as the $`\alpha_p`$ pass through that of $`\mathbf{E}`$. $`\mathsf{W}`$ is these six bits, $`\rho(\mathsf{W}) \in \mathbb{Z}_{44}`$ is the residue that they name, and $`\mathbf{w}_1 = \rho(\mathsf{W}) + \lfloor\mathbf{J}/2^j\rfloor \bmod 44`$.

Top opens the six bits. There is no ring form.

**Table B.** Batches of attempts on 44, and signing. A refusal in a batch is a stop of the engine, a refused reply in signing closes the attempt, and a refused request changes nothing. The last three rows hold on all sets.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| request | roles, groups, lines, plans, each $`n_{\rm p}`$, counts and positions of candidates | formed | from profile, $`S`$, turn, counts and the record of each carried block, also for void attempts; the cap on the numbers of a dealer is that of the sizes; one list for each signer, slot and use; each $`l_j`$, value of a set and candidate has a position of its own |
| | carried block | as the base | its wires at the addresses above; code and lines from the item, and with the option the holder of each column, and $`v_0`$ with the set of leaders |
| round 1 | bits of $`B_p`$, $`a_p \bmod 4`$ and $`\alpha_p`$ of others | as the base; free | tie and own claim; any four bits for $`\alpha_p`$ |
| | notes of flags | free | one flag for each candidate; its own note stands. **A party stops if a note has fewer than $`n_{\rm p}`$ flags,** at its own note before its term |
| picks | none | formed | from the notes in its view. **Picks are numbered attempt by attempt, and a candidate serves one pick** |
| term | parts $`\mathbf{u}'_j`$ | formed | **on its own flags and never on a reply;** with the option $`v_j`$ from the block, and new picks exactly if the request carries the block |
| reply to the terms | $`\mathbf{J}/2^{j - j_2}`$ | free | one form in bytes; **a party refuses an entry of $`44 \cdot 2^{j_2}`$ or more** |
| reply to Top | six bits a place | tested | fill bits zero. **A signer closes the attempt if a reply holds a word that is no code word** |
| | $`\rho(\mathsf{W}^\ast)`$, $`\mathbf{w}_1^\ast`$ | formed | by the plan for the lines of this place, from its record |
| tags, first wire of Release | rows | formed | all six bits of each place |
| Top | context | tested | none that item 8 keeps; the test reads the approval only |
| reply to Top | $`c^\ast`$ | formed | $`\tau`$ signs; admitted under $`y_3`$ |
| stage, Mask, Check, Release | $`\mathsf{a}c^\ast\mathbf{s}_2`$, window, $`\mathsf{T}(c^\ast)`$, $`j_0(D^\ast)`$ | formed | from the profile that is stored with the key |

**Lemma A (lift).** Let all rows, ties and own claims be true, and put $`v_p = [0, \alpha_p + \xi_p]`$, for $`\xi_p`$ in $`[0, q)`$. Then $`\mathbf{w}_1`$ is a rounding of the $`X'`$ that is $`\mathbf{x}`$ modulo $`q`$ and $`\sum_ju'_j + \sum_pE_pv_p`$ modulo 44, with the parts read on the bits that the adders take, whatever bits dealers and signers enter. Its range is that of [Lemma 3 on cores](cores.md#3-the-batch-on-seeds) with 44 for 16, and the lift reads the $`B_p`$ and $`\mathbf{J}`$ only. An honest dealer has $`v_p = 0`$.<sup>proof; [computed](../code/calc/variants/sets_serac_top.py) gate by gate, but for the carry out of the kept digits, which is an integer sum</sup>

*Proof.* Let $`a_p`$ be the residue that the bits name. Since $`q \equiv 1`$, $`X_p = qa_p + \xi_p`$ is $`v_p`$ modulo 44, and it lies in $`(-1, 2^{23 - b})`$ above $`qa_p + i_pq/2^b`$. No sum of the chain reaches its modulus, so $`\sum_pE_pi_p = 2^b(C - n'') + I + n_c`$. Also $`44\Gamma_{\rm c}\mathbf{J} = (q - 1)\mathbf{J}/2^j`$ lies in $`(-44, 0]`$ above $`\mathbf{J}q/2^j`$. No sum of words of four bits wraps either, since the chains are sized for 15, and an adder keeps the weighted sum modulo 11 on any bits. So $`X' - q\mathbf{w}_1`$ is $`q/2^b`$ times the index that is left under the carry $`\varsigma`$, plus $`n_cq/2^b`$ and the gaps, as in the cited proof. □

**Lemma B (program).** This batch is sealed and meets (W1) to (W3), on one slot or several. $`\mathcal{F}_{\mathsf{run}}`$ on it realizes steps 1 to 5 of $`\mathcal{F}^{44}_{\mathsf{core}}`$, and the messages of Lemma 2 on cores realize steps 6 to 8.<sup>proof</sup>

*Proof.* Follow [Proposition 4 on the engine](seed-engine.md#7-the-programs) for a batch with no nonce. Three points are new. *Notes.* A note reads candidates, which are known sources with no matched piece, and no view. $`\mathcal{F}_{\mathsf{run}}`$ forms and shows it, and picks are coefficients that read it as a public value. Given the flags, the candidates with a flag are independent and uniform under 11. So for a signer outside $`C^+`$ the simulator draws the flags itself, and its picks are uniform given them. The sum place stays fixed, since a term reads its sender's own values. A false note changes a digest, so nobody passes, and each kept place has its own mask on any replies. *The hidden parts.* If $`C^+`$ is the set of the $`f`$ signers, the values of this set read the hidden stream, and else one of the signers lies outside $`C^+`$. This gives a hidden uniform part modulo 4 at each place, and modulo 11 in the plain form. Through a chain, the rank makes the sums of the picks outside $`C^+`$ uniform on all lines of a group together, so on its places. *Unchecked bits.* The $`\alpha_p`$ of dealers in $`C^+`$ are inputs of round 1, which the simulator reads with the $`B_p`$, before it names $`\mathbf{J}`$. It keeps $`\sum E_pv_p`$ over these dealers with the block. In each attempt on the block it adds this sum to $`\upsilon`$, and reads a part of $`C^+`$ on the named bits and flags. Lemma A gives step 4. Given $`\mathbf{J}`$, the six bits and $`\mathbf{w}_1`$ fix each other, and Lemma 2 on cores reads only that they are bits. On slots candidates and bits lie in the slot of their place, and $`u'_0`$ modulo $`q`$ is a second form in slot 1. *Other fields.* The entries of $`\mathbf{J}`$ are those of $`\mathcal{F}^{44}_{\mathsf{core}}`$ by the test on their range. Roles, groups, plans and positions are formed from the name, so all honest parties read one program, and each hidden bit serves one place or group of one attempt. A refusal reads public values only, so a refused try shows nothing. A word that is no code word is a false value of Top. □

Three cheaper forms of the top all leak. First, the value modulo 11 could be left as four bits with no pick. If so, some arcs are twice as likely under one carry as under the other.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup> Second, the dither could be maintained modulo 4 only; the carry can then be read off the opened top.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup> Third, the dither could pass through a matrix whose rank drops modulo 11, or two places within a group could share a line. Five of [the listed matrices](../code/calc/variants/_cores_matrices.txt) lose their rank modulo 11, among them five lines on 17 dealers and six on 21 at $`f = 8`$.<sup>[computed](../code/calc/variants/sets_serac_top.py)</sup> Such a matrix is still allowed as $`\mathbf{E}`$. If the dither passes through it, seven cheaters learn each wrap, and after $`2^{18}`$ openings all 256 coefficients of a polynomial of $`\mathbf{s}_2`$ were known. If two places of a group share a line, the coordinator can read the wraps unassisted: 254 coefficients were known after $`2^{18}`$ openings and all of them after $`2^{19}`$. Fewer than 50 were recovered in the controls. The runs go gate by gate over unshared values, with one key.<sup>[measured](../code/calc/security/attacks-serac-wraps-44.py)</sup> This third form makes the key recoverable. Table A excludes it in two ways: the rank of $`\mathbf{E}'`$ is tested modulo 11, and no two places of a group may share a line.

**An option: the first dither rides on the core.** Let all dealers be signers. A dealer *picks* $`\alpha_p`$, from a list of its own and in place of the input, and keeps $`v_p`$, read modulo 11, with the block. An entry also reads the $`v_j`$ that its signer keeps with a carried block, a fifth change to (J4). It reads sources with no matched piece, after the signer's own pass. All preparers keep with the block which signer holds which column of $`\mathbf{E}`$, and terms and adders read this record, not the turn of a request. Dithers run through the chain of $`\mathbf{E}' = \mathbf{E}`$, on its groups and lines, with $`u'_j = [l_j, E_{l,j}(v_j + h_j)]`$. In the batch that makes the block all $`h_j`$ are 0 and no adder reads them. **In each later attempt on the block every dealer of a group picks a new $`h_j`$.** With leaders their set does the same on values of the set, its part $`[0, v_0 + h_0]`$ joins $`u'_0`$ in step 3, and a carried block brings $`v_0`$.

**Lemma C.** Lemma B holds with this option.<sup>proof</sup> *Proof.* For dealers outside $`C^+`$ the $`v_p`$ are uniform, and independent of the $`\xi_p`$ and of the lift. So in the first attempt the rank serves as in Lemma B. In a later attempt each part that reads such a $`v_p`$ reads it as $`v_p + h_p`$ with a new uniform $`h_p`$. So $`(v, h)`$ and the parts of all attempts on a block fix each other one to one, and the parts of different attempts are independent. Lemma A holds with $`\sum_ju'_j`$ for its two sums, up to the shift of dealers in $`C^+`$. □ The robust form cannot take the option, since its blocks pass to other signers.

## 3. The theorems

**Lemma D (verdict and table).** Lemmas 1, 3 and 4 of the base hold on each row of Table 1, with $`\theta = -(2\Delta\langle\mathbf{x}, \pmb\nu\rangle + \lVert\pmb\nu\rVert^2)/2\sigma_{\rm t}^2\Delta^2`$, entries of size at most $`\beta`$ and the values of Table 2.<sup>proof; values [computed](../code/calc/variants/sets_serac_table.py)</sup> *Proof.* Lemma 1 reads $`n \le 17`$ and that the weight of the sign is odd. In Lemma 3, $`\mathsf{T}/P \equiv -\theta/L + \langle c, \eta\rangle/P`$ up to $`\nu_0^2/2kqP \lt 2^{-60}`$, for any $`\sigma_{\rm t}`$ and $`n`$. Known errors are at most $`2^{-17.5}`$ nat, since $`L \le 2.01`$ and $`n_0 \le \binom{25}{12}`$. The hidden piece leaves $`\tau L/2P + L/2^{42}`$. The ends of the cells are fractions of $`L`$ and do not change. The program for Lemma 4 runs over all $`\beta`$ sizes of an entry, and both tables lie under the Gaussian off 0. □ On ML-DSA-44 the long table admits smaller orders at small scales: at $`k = 40`$ and $`\alpha = 1024`$ the bound on $`\Xi_\alpha`$ rises to $`2^{-28}`$.<sup>[computed](../code/calc/variants/sets_serac_table.py)</sup>

**Table 2.** Constants of the bound, and bits lost at $`Q_{\rm t} = 2^{65}`$ and the best order. On ML-DSA-65 the theorems of the base print the looser $`2^{-217}`$ for $`\varepsilon_A`$, the figure that Lean proves.<sup>[computed](../code/calc/variants/sets_serac_table.py)</sup>

| | 44, $`k \ge 64`$ | 44, $`k \lt 64`$ | 65, long | 65, short | 87, short | 87, long |
|-|-|-|-|-|-|-|
| largest order $`\alpha_0`$ | 1,024 | 512 | 1,024 | 1,024 | 2,048 | 1,024 |
| $`\Xi_\alpha/\alpha^2`$ | $`2^{-80}`$ | $`2^{-80}`$ | $`2^{-81.5}`$ | $`2^{-82}`$ | $`2^{-81.5}`$ | $`2^{-82.5}`$ |
| $`\lvert\mathsf{N} - 1\rvert`$ | $`2^{-60}`$ | $`2^{-67.5}`$ | $`2^{-69.5}`$ | $`2^{-61.5}`$ | $`2^{-61.5}`$ | $`2^{-70.5}`$ |
| $`\lambda_0`$ | $`2^{-69}`$ | $`2^{-68.5}`$ | $`2^{-68.7}`$ | $`2^{-70}`$ | $`2^{-69.5}`$ | $`2^{-70}`$ |
| $`\varepsilon_{\rm t}`$ | $`2^{-40.5}`$ | $`2^{-40.5}`$ | $`2^{-41.5}`$ | $`2^{-41}`$ | $`2^{-41.5}`$ | $`2^{-41.5}`$ |
| far end $`\varepsilon_{\rm far}`$ | $`2^{-221}`$ | $`2^{-221}`$ | $`2^{-167}`$ | $`2^{-724}`$ | $`2^{-287}`$ | $`2^{-470}`$ |
| matrix $`\varepsilon_A`$ | $`2^{-273}`$ | $`2^{-273}`$ | $`2^{-242}`$ | $`2^{-242}`$ | $`2^{-290}`$ | $`2^{-290}`$ |
| unseen arcs $`\omega_0`$ | $`2^{-2795}`$ | $`2^{-2795}`$ | $`2^{-3072}`$ | $`2^{-3072}`$ | $`2^{-4096}`$ | $`2^{-4096}`$ |
| loss at $`2^{-128}`$; $`2^{-150}`$ | 0.40; 0.43 | 0.47; 0.52 | 0.31 | 0.26 | | |
| loss at $`2^{-192}`$; $`2^{-256}`$ | | | 0.38 | 0.33 | 0.31; 0.34 | 0.31; 0.37 |

**Theorem.** Take a row of Table 1, cores by section 2 on ML-DSA-44 and else as in the base, and keys by section 4 (on ML-DSA-65 by the joined file) or from the dealer of the joined file. Each signer opens half of the places or more. Then Theorem 3 of the joined file holds for $`2 \le \alpha \le \alpha_0`$, in the form

```math
\Pr[\mathsf{win}] \le \varepsilon_{\mathsf{eng}} + \varepsilon_{\mathsf{keys}} + \varepsilon_{\mathsf{open}} + Q_h^22^{-511} + n_{\mathsf{key}}\kappa e^{\Lambda_{\rm n}}\Big(\varepsilon_A + 2Q(Q_h + Q)\omega_0 + 2Q\varepsilon_{\rm far} + e_{\rm s}^{3Q}e^{Q_{\rm t}\Lambda_\alpha}\big(\mathsf{Adv}_{\mathsf{KO}} + 2^{-320}\big)^{1 - 1/\alpha}\Big),
```

for key-only forgery of the stock scheme of this set, with $`\kappa \lt 1.0044`$ and $`\Lambda_{\rm n} = QT2^{-88.5}`$. Here $`\varepsilon_{\mathsf{call}} = 14(2^{-\ell} + 3 \cdot 2^{-\ell'} + q^{-d} + P^{-d'})`$, the term $`(Q_h + Q_\Sigma)2^{-250}`$ of $`\varepsilon_{\mathsf{open}}`$ becomes $`4(Q_h + Q_\Sigma)/\mathsf{k}_{\min}`$, tags cost $`Q_\Sigma T/(q^d - Q_\Sigma) + Q_\Sigma T/(2^{\min(\ell, \ell')} - Q_\Sigma)`$, $`\varepsilon_{\mathsf{link}} = q^{-n_\rho} + (q + 1)2^{23 + n_0}/(2^\ell - 1)`$ at $`2^{n_0}`$ numbers, each term for a key, a digest or a tested MAC reads its length, as in [Proposition 1 on the machinery](other-sets-machinery.md#1-levels-and-sizes), and values modulo 11 at fixed positions add $`2^{-990}`$ each to $`\varepsilon_{\mathsf{keys}}`$. With the forms of item 4 there, $`\varepsilon_{\mathsf{keys}}`$ takes Lemma 3 or 3′ on the machinery for Lemma 1 on pair keys, with its terms for forging if ciphertexts are signed, and streams from a cipher take [Theorem 4 (b) of a further file](other-sets-serac-adaptive.md#3-the-theorems), under its premises on set-ups and layouts and a cap on the names that callers join.<sup>proof</sup>

*Proof.* Table 3 lists what each step reads of the set. All other steps read none of it. □

None of the new constants is in the Lean development. [That further file](other-sets-serac-adaptive.md#3-the-theorems) takes the bound to adaptive corruption and to quantum queries, separately and together. In its setting, holders take only set-ups that they run on the whole list, each with its own run for pair keys, and [callers cap them](other-sets-serac-adaptive.md#1-setting). Against adaptive corruption its proof either sets the engine's PRF or guesses the corrupt set, and against quantum queries it takes one profile and caps on batches.

**Table 3.** The steps that read the set.

| Step | It reads | On the two sets |
|-|-|-|
| joined file, steps 1 to 3 | lengths of keys, digests and fields; in step 2 also the programs of batches and of key generation | the sizes; Lemmas B and C on 44, Lemma D and section 4 |
| step 4: cores; nonces and kits | Proposition 4 on the engine; Lemma 1 of the base | Lemma B on 44, or Lemma C with the option, and on 87, 2,048 places for 1,536; Lemma D |
| step 4: tags | the values of a slot of the NTT fit one element of $`\mathbb{F}`$ | four or eight values, and the least $`d`$ of the three lists of sizes is 9; $`K'_v`$ has $`\lceil6144/\ell\rceil`$ or $`\lceil8192/\ell\rceil`$ elements on one slot, and 36 on nine at the lists for 44 and 87 |
| step 4: Lemma 2 of the base | weights, hidden keys, blinds | $`2^{-\ell} + q^{-d}`$ (or $`2^{-\ell'} + q^{-d}`$) and $`1/\mathsf{k}_{\min}`$ per call; $`2/2^\ell + 2/P^{d'}`$ per kit; groups of $`\ell`$ bits and of $`d`$ or $`d'`$ residues |
| step 5 | Proposition 1 there | section 4 |
| step 6 | chains of at most 12 and 4 draws | the same caps hold for $`h_0 \le 24`$; $`2^{-89.7}`$ and $`2^{-88.7}`$ per signer and attempt, and $`2^{-89.2}`$ with the short table on 65<sup>[computed](../code/calc/variants/sets_serac_keys.py)</sup> |
| hops 1, 9 | $`tr`$ and $`\mu`$ have 64 bytes | the same; set inputs have 832 or 1,088 bytes |
| hop 2 | $`\mathbf{A}`$ is good at $`\Sigma_0`$ and $`2^{-111}`$ | [Rime's bound](rime.md#62-game-4-brings-smoothing) gives means of $`2^{-384}`$ and $`2^{-401}`$ |
| hop 3 | Poisson summation; $`h\Sigma \succeq \Sigma_0`$ | variances over 36,000; Table 1 |
| hop 4 | unseen places of $`\mathbf{w}_1`$ | $`44^{-512}`$ and $`16^{-1024}`$ |
| hops 4, 7, 8 | the dither | only that $`\mathbf{U}'`$ is uniform modulo $`\mathsf{a}`$ on all places together, and that unseen parts have a public distribution, which can be sampled given their sums |
| hops 5, 6 | Lemmas 3 and 4; $`\alpha\varepsilon`$ is small | Lemma D; $`\alpha\varepsilon \lt 2^{-29}`$ |
| hops 7, 8 | the pair $`(\mathbf{w}_1, \psi')`$ on $`\mathbb{Z}_{\mathsf{a}q}`$; $`\lvert c\mathbf{s}_2\rvert \le \beta`$ | $`q \equiv 1 \pmod{\mathsf{a}}`$, and $`\mathsf{a}c\mathbf{s}_2 \equiv 0 \pmod{\mathsf{a}}`$ |
| step 7 | at most $`2^{12}`$ draws per attempt | 2,048 and 3,840 Gaussians |

Calls of $`H`$ for signed set-ups are read as those for claims in section 5.

**Rungs and loss.** Core and machinery stay on rung 1, now under the unforgeability of ML-DSA-44 or ML-DSA-87. From real messages the loss is that of Table 2 plus 0.007 bit, beside $`\log_2n_{\mathsf{key}}`$. The terms of the bracket that read no call are under $`2^{-152}`$ per key on 44 and $`2^{-218}`$ on 87, against $`2^{-98}`$ on 65: the shift is shorter, so the far end moves away. Links then lead. At the two lists of sizes they cost $`2^{-128.9}`$ and $`2^{-205.4}`$ per batch, so about $`2^{-67}`$ and $`2^{-143}`$ over $`2^{62}`$ batches, against $`2^{-128}`$ at the sizes of the base. A call costs $`2^{-186.0}`$ and $`2^{-266.1}`$ in $`\varepsilon_{\mathsf{call}}`$, and $`2^{-248.6}`$ at the sizes of the base, which binds before ML-DSA-87 does.<sup>[computed](../code/calc/variants/sets_serac_keys.py)</sup>

These losses concern key-only forgery. On 44, [the step to the standard's own game](low-bits.md) adds $`2^{-127}`$ at $`2^{24}`$ queries, which exceeds both advantages of Table 2. On 87 it adds $`2^{-255}`$ at $`10^7`$, just above the second. A stock key's seed adds $`Q_h(2^{-256} + 2^{-512})`$. This step is proved in [Corollary 5 (a) of another file](other-sets-serac-adaptive.md#3-the-theorems). The levels and long streams are treated in [the file on the machinery](other-sets-machinery.md). On 87, streams from AES without whitening fall short of the level, because [a single search covers all their hidden keys](other-sets-machinery.md#4-streams-from-a-whitened-cipher). [Item 5 on the machinery](other-sets-machinery.md#7-changes-of-specification) rules them out there, so streams come from Keccak or from whitened AES. [The lemma on whitening](other-sets-machinery.md#4-streams-from-a-whitened-cipher) reads AES as an ideal cipher and does not cover the robust form.

On ML-DSA-44, $`\lVert c\mathbf{t}_0\rVert_\infty`$ can reach $`\gamma_2`$. A hint then fails to return $`\mathbf{w}_1`$, Verify refuses, and the coordinator goes on. The proof does not read this case, since a release is simulated whether or not it verifies.

## 4. Keys on five values

Both sets draw coefficients from $`[-2, 2]`$. Five divides $`P - 1`$ once and does not divide $`q - 1`$, so the two parts of the key take two rules. They replace step 1 of the joined file's program.
- *Modulo $`P`$.* Draw $`a`$, keep $`a^2`$, keep $`a^3 = a^2a`$ and $`a^4 = a^2a^2`$, and open $`y = a^2a^3`$. With $`\mathsf{c} = y^{14{,}499{,}381{,}824{,}717}`$ and $`\zeta = a/\mathsf{c}`$, the coefficient of $`\mathbf{s}_1`$ is $`\lambda_1(\zeta - \zeta^4) + \lambda_2(\zeta^2 - \zeta^3)`$, for $`\lambda_1 = 328{,}116{,}083{,}070{,}366`$ and $`\lambda_2 = 6{,}678{,}158{,}738{,}984`$.
- *Modulo $`q`$.* A candidate is a bit $`\mathsf{b}`$ and a trit $`\mathsf{t}`$. Open $`\mathsf{b}(\mathsf{t} + \mathsf{t}^2)/2`$, where $`\mathsf{t}^2`$ is linear in the drawn residue and its kept square. The first $`n_w`$ candidates with the reply 0 give $`\mathsf{t} + 3\mathsf{b} - 1`$. There are 1,312 or 2,560.

In step 2, $`\bar{e}`$ lies in $`[-2, P - 2)`$ and the ring is $`\mathbb{Z}_{2^n}`$. Step 3 takes $`y_1`$ and $`y_2`$ of Table 1.

**Table C.** Keys on 44 and 87. A refusal ends the run, and nothing is stored.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| key generation | replies to kept powers | as the base | rows of the check |
| | $`y`$ | tested | a zero takes the next spare; **a party stops unless $`y`$ is a fifth power,** and if spares run out |
| | replies on candidates | tested | one for each candidate, which has a bit and a trit of its own; **a party stops if too few pass or a reply is not a bit** |
| | coefficients, $`\bar{e}`$, forms of $`\mathbf{s}_1`$, each $`\sigma_v`$ | formed | roots and picks from its view; forms modulo $`q`$ and, in each slot, $`2^n`$; $`\mathsf{a}`$ in $`\sigma_v`$ |
| deal, at a dealer | key, polynomials | formed | coefficients uniform on $`[-2, 2]`$, the key test of Table 1, and the same forms |
| start; take a key, in other roles | set, sizes and forms | trusted | read from the stored or published profile, never from the length of a key or message |

**Proposition E.** Proposition 1 of the joined file holds with $`[-2, 2]`$ and $`\kappa = (1 + 2^{-24})^{n_z}(P/P')^2 \lt 1.0043`$.<sup>proof; [computed](../code/calc/variants/sets_serac_keys.py)</sup> *Proof.* The new open places are bare, each kept place has its mask, and roots and picks read public values. On true replies $`\zeta`$ is a fifth root of unity, uniform given $`y`$, and the form maps the five roots onto $`[-2, 2]`$. Given the reply 0, the pair $`(\mathsf{b}, \mathsf{t})`$ is uniform on the five pairs other than $`(1, 1)`$. The simulator draws fifth powers as those of uniform residues, the replies on candidates as for uniform pairs, and each $`e`$ from a range of $`2^{26} + 4`$ values. $`Y_1 \le 7{,}168`$ and $`Y_2 \lt 2^{33}`$. A false reply dooms the run, whether or not a test of Table C stops it. □

The rounds do not change. A party sends 36 to 39 kB on 44 and 63 to 68 kB on 87 among $`3f + 1`$, 55 to 56 and 95 to 96 kB among $`2f + 1`$, and 88 to 222 or 139 to 317 kB with tags. Among 25 with 12 corrupt it expands 0.2 to 0.9 TB of streams on 44 and 0.3 to 1.3 on 87. Too few candidates pass in under $`10^{-5}`$ of the runs.<sup>[computed](../code/calc/variants/sets_serac_keys.py)</sup>

## 5. The robust form

In the robust file, 1,280, 1,536, $`2^{17}`$ and 16 (where 16 counts arcs) become $`n_z`$, $`n_w`$, $`2^n`$ and $`\mathsf{a}`$. Tokens, locks, their hashes, salts of leaves and tallies, noise keys and term keys have the length of a hidden string or of $`\mathbb{K}`$. $`k_B`$ and the caps on a spot of a key dispute are set as in [item 6 on the machinery](other-sets-machinery.md#7-changes-of-specification), and the profile fixes ten indices. Beside the first two rows of Table D, nothing else changes on ML-DSA-87. On ML-DSA-44, $`\alpha_p`$ is checked because a false one would spoil releases with no name. An audit also reads the picks.

**Calls for claims.** Calls of $`H`$ for claims stay apart from the calls of the theorem of section 3. On both sets the calls of $`H`$ for a claim have the lengths of set inputs. The stop at a forged claim occurs in step 1 and sets no value, and a set input begins with a $`\mu`$ under the group's key, so hop 1, applied to the calls for claims as well, separates the two.

**Own tie modulo 11.** As 11 divides $`2^{10} - 1`$, $`\gamma(B_p)`$ is the low ten bits of $`B_p`$ modulo 11. For every number of a dealer, $`V' \le 70`$ denotes the integer form on these bits and on those of $`\alpha_p`$, weighted by $`2^i \bmod 11`$. Expanding the link's first coin also yields weights $`\lambda'_{t,l}`$, uniform in $`[0, 11)`$, for $`t \le n_{11}`$. In the next round the dealer inputs the bits of $`k'_t = \sum_l\lambda'_{t,l}V'_l/11`$, six more than the logarithm of the cap on its numbers. $`\varepsilon'_t = \sum_l\lambda'_{t,l}V'_l - 11k'_t`$ enters the exponent under a separate weight $`\chi'_t`$.

**Lemma F (own tie).** [Theorem 1 on the engine](seed-engine.md) holds with such ties, with $`11^{-n_{11}}`$ more in $`\varepsilon_{\mathsf{link}}`$, and a pass gives $`v_p = 0`$ for all dealers.<sup>proof; one and two sums [computed](../code/calc/variants/sets_serac_top.py)</sup> *Proof.* The inputs have their masks, nothing is noted or opened, and an honest dealer has $`\varepsilon'_t = 0`$. In Lemma 4 there, call the first coin lucky also if the first dealer with some $`V'_l \not\equiv 0`$ has all $`n_{11}`$ sums at 0 modulo 11. Its bits stand before the coin. Else some $`\varepsilon'_t`$ is a nonzero integer under the bound on $`\varepsilon_t`$, and the proof goes on as for a false tie. □ We take $`n_{11} = 40`$, or 58 at the sizes of the base. The tie costs a dealer 0.1 to 0.2 kB per batch and four more leaves per number.

**Further changes on 44.**
- (a) A further signer takes the place of the set in the dither.
- (b) Notes and cells have tests of their own at the coordinator.
- (c) In (A2) a signer sends its $`l_j`$ and, per slot, a *run*. A run consists of every candidate that follows the last pick of all earlier attempts in this list, up to the last one this attempt takes, and it is empty if the attempt takes none. These bits are read by the weighted sum of (A3).
- (d) *Clean* also asks that these flags are those of honest code.
- (e) Step 9 also shows these candidates.
- (f) The coordinator passes a reply with a word that is no code word on, and starts the audit of refusals at once. Else one opener could end each attempt at Top with no name.

**Table D.** The robust form: rows beside Tables A to F of the robust file, whose captions say what a refusal does. Tables A to C above hold too, but where a row here replaces theirs. All rows but the first two are for 44.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a profile | keys for claims, lengths, indices, rings | tested | of the scheme and at the lengths that the sizes give, and trusted to be no key of a group (item 8); ten indices; it lists the ring modulo $`2^n`$ of this key for accounts |
| key dispute, (D3) | points of $`k_B`$ | formed | of both elements, where $`k_B`$ has two |
| take a profile | dither, plans, $`n_{11}`$ | tested | $`f + 1`$ **distinct holders in** $`S`$, in place of the $`f`$ holders and their set; plans for the lines of the codes of all $`M`$; 40 or 58, by the sizes |
| link | $`\lambda'_{t,l}`$, $`\chi'_t`$ | formed | from the first coin, after all bits of $`B_p`$ and $`\alpha_p`$, and from the second, after all $`k'_t`$; one weight for each $`t`$ and number, and one for each $`t`$ |
| | bits of $`k'_t`$ | tested | count and width are formed; the last own claim of the link |
| reply to Top | six bits a place | tested | **an attempt that a signer closes at a word that is no code word stays *held*,** as one that is closed at the challenge |
| (A2), (A3) | ends of each run | formed | **each signer keeps the notes of all pickers while an attempt of the batch is ready, held or under audit, and forms the ends of each run from them,** never from a request; **runs of one list are disjoint** |
| (A3), single points | elements | formed; picked | **an element holds bits of one run only,** or of one signer's $`l_j`$ for this attempt, with zeros as fill; its weight lies at a position for picker, slot and index |
| sign for a certificate | a point on a run | picked | it also names picker, slot, ends and the index of the element, from its record |
| coordinator, reply to Top | six bits a place | tested | at a word that is no code word it acts by (f) |
| coordinator, round 1 | notes; cells | tested | it names the sender of a short note, so this test and the one on $`\mathbf{J}`$ stop no honest party; **a string for two cells of $`(44 \cdot 2^j)^2`$ or more is malformed** |
| coordinator, (A2) | $`l_j`$, runs | tested | lengths and ends from the notes in its record; it names a signer whose flags differ from its candidates, and forms $`\mathbf{u}'_j`$ from the noted flags |
| judge | a claim on a run | tested | signed points name picker, slot, ends and index; a false flag stays local, since notes are not signed |

**Corollary G (the robust form).** For streams from $`F`$, [Theorems 6 and 7 of the robust file](serac-robust.md#5-the-theorems) hold on both sets, on the theorem of section 3, with their terms at the sizes in use, EUF of the scheme that signs claims (ML-DSA-65 in the list for 44), and on 44 $`11^{-n_{11}}`$ in $`\varepsilon_{\mathsf{link}}`$ and $`2^{-114}`$ per note in Theorem 7.<sup>proof</sup>

*Proof.* Calls for claims are treated above. Lemmas 1 and 2 there read no constant of the set but $`n`$. In Lemma 3 take Lemma B, where a spoil also shows all candidates. In Lemma 5 read 44 for 16. The simulator draws a candidate with no flag uniformly from 11 to 15. Runs and elements are formed from the one view of the batch, so they hold bits of this attempt only, and candidates of other attempts are independent. In Theorem 7 (c) true own ties give $`v_p = 0`$, so dealers' bits move a lift only outside the window, and a false own tie leaves a false own claim of its dealer, as a false tie does. A word that is no code word is a false value of Top, which Lemma 4 and part (c) treat as any other. In (e) a false flag counts as a false cell. It also shifts the later picks of its list, so a cheater can choose among its parts, at one attempt that is not clean for each choice. It can so raise its true voids up to elevenfold, at one audit each. Read $`p_{\rm f}`$ at the worst parts of $`C`$, which move $`\mathbf{w}`$ by under one unit each, or by one cell at up to one place in $`\Gamma_{\rm c}`$. □

The loss is unchanged on 44. On 87 a key for claims is no stronger than the group's key, which is why [its term dominates](other-sets-machinery.md#3-pair-keys) that of the core. When pair keys are carried by hand, the $`N`$ terms for claims together with the core's term place the bound for one set-up 2.4 bits above one stock advantage with 4 holders and 4.7 with 25. That is $`\log_2(N + 2^{0.35})`$ with the loss of Table 2. Under ML-KEM-1024, pair keys remain dominant in gates ([margins](other-sets-machinery.md#6-margins)).<sup>estimated</sup>

Because more attempts pass on these sets, false noise is released with probability 0.35. At $`\rho = 1/64`$ a cheater spoils on average 22 or 23 releases, compared with 17 or 18 on 65. When nobody cheats, between 1.5 and 4.6% of releases are followed by disputes. Ten indices then run out in fewer than 0.5% of batches, and eight in 0.5 to 3%.<sup>[estimated from counts](../code/calc/variants/sets_serac_costs.py)</sup>

## 6. Changes of specification

*Both sets.* The tests of Tables A to D; a version and a name for the set in the profile; lengths of all vectors, of $`\tilde{c}`$ and of the group; Table 1; $`\tau`$ for 49 in $`\mathsf{T}(c)`$; $`n`$ for 17 in the check ring, the small source and the stored and dealt forms of $`\mathbf{s}_1`$; the fraction in $`j_0(D)`$; the coin's tables for each new $`L`$; chains for the noise; the short table, with four index bits and the second form $`660qr + \lfloor r/2^{15}\rfloor`$; a star on four or seven polynomials; the layout of tags; a dealer's coefficients on five values; steps 1, 2 and 5 of key generation; and [the changes of the engine](other-sets-machinery.md#7-changes-of-specification).

*On 44 in addition.* Cells of $`44 \cdot 2^j`$ values, two to a string of $`2j + 11`$ bits, with sums modulo $`44 \cdot 2^j`$, the offset $`2^{j - 1} + \lfloor T/2\rfloor`$ and $`\lfloor\Gamma_{\rm c}/2\rfloor`$ in the term of the first signer; chains with growing words, where a word of four bits counts as 15; notes on candidates, and picks by a note whose values the owner knows; values of a set modulo 11; adders and closing tables for each line; six bits in Top; 44 for 16 in the terms, in the points and the window of a stage, in each $`\sigma_v`$ (shares, dealer and key generation) and in the second wire of Release; $`\mathbf{E}'`$ with its groups, and the test of rank modulo 11; and for the robust form the own tie and changes (a) to (f).

The specification keeps whole polynomials in a stage, which allows one, two or four stages on both sets. The proof also allows stages that cut polynomials.

## 7. What dropped rules give away

[A toy](../code/calc/variants/sets_serac_inputs.py) plays the moves of Table 4 against the tests of Tables A to D. In it gates, ties, pads, openings, nonces, Mask, Release and tallies are ideal steps on values.

**Table 4.** Moves of a lying coordinator and up to $`f`$ corrupt signers, among three to five holders, or 17 for two rows on listed matrices. Each move works with the rule of its row dropped and fails under the rule, in 53 plays on 49 rules. *Shows* means that a guess of the hidden dither, or of a sum of several, beat chance by six deviations.<sup>[measured on a toy](../code/calc/variants/sets_serac_inputs.py)</sup>

| Part | Rule that is dropped | What follows |
|-|-|-|
| A | set and sizes of the set-up; a listed pair of set and sizes | a key of 87 signs on seeds of 26 bytes, twice |
| | a listed table and ring; $`j \le 11`$ | on a ring of 10 bits the test misses $`\theta`$ by the whole circle, and a signature verifies; lifts leave their range |
| | one word for each residue; distinct holders (the adders take the two bits of one that is named twice two times, and the dither shows modulo 2); distinct columns; a line for each place; a group for each place; $`\mathbf{E}'`$ from its chain; the rank of $`\mathbf{E}'`$; the rank of $`\mathbf{E}`$ in the option; words count as 15 | shows |
| B | bits over all sets; positions for values of a set; one pick for a candidate; new picks on a carried block; the own note | shows |
| | the range of $`\mathbf{J}`$; columns from the item; the plan from the record; six bits in the first wire | a lift leaves its range, once in 2.4 million places at $`b = 21`$; a top that is false by the parts of honest signers; a release under a false top, twice |
| | kept contexts; $`y_3`$; $`\tau`$; the margin | the group signs a claim; a longer challenge goes on; the test misses $`\theta`$ by a multiple of $`\Gamma_0`$; a false lift is released |
| B, C | 44 in the second wire; 44 in $`\sigma_v`$ | $`\mathbf{s}_2`$, on linear forms, from the bare points of claims in the robust form and from tags |
| C | picks from the view; a bit for each candidate | a constant $`\mathbf{s}_2`$; $`\mathbf{s}_2`$ on three values |
| D | $`f + 1`$ distinct holders | shows |
| | the own tie; its count of sums; weights after the bits; one for each number; one for each sum; the width and the count of the $`k'_t`$ | a false $`\alpha_p`$ passes; with no tie it spoils a release, and audits name nobody |
| | ends of a run; one run in an element | picks of the next attempt show |
| | held at a word; the audit at such a word; a short note; the string for two cells; cells and parts against $`\mathbf{d}_j`$; flags against candidates; the sum of (A3) on runs; ends of a run at the coordinator; $`\mathbf{u}'_j`$ from the noted flags | an attempt or a batch ends, or a false cell, flag or dither passes, with no name |

For seven further rules, the toy finds no play when any one of them is dropped and the others are kept. Lemmas B and D read three of them: a listed scale, the term on own flags and the stop at a short note. The close at a word that is not a code word and the three tests in key generation ensure that honest code stays defined.

Longer runs drop three of the rules: the margin of the window, the listed ring and the test. Without a margin in the window, a coordinator that reads false lifts near the ends obtains all of $`\mathbf{s}_2`$, and a forgery. This takes $`2^{18}`$ releases on 44 (three signers, $`b = 17`$) and $`2^{20}`$ on 87 (17 signers, $`b = 19`$). With the margin, no false lift is released and a fifth of the coefficients are guessed correctly. If the ring has fewer bits than Table 1 lists, the far end comes within reach. On 87 the long table on 15 bits at $`k = 80`$ reveals all of $`\mathbf{s}_1`$, and a forgery, after $`2^{20}`$ tests. If no test is run at all, the response leans along $`c\mathbf{s}_1`$ by about seven deviations of the mean after $`2^{18}`$ releases on 44 and $`2^{20}`$ on 87, which did not give the key at these counts. The runs retain only the steps the move reads and use floats for Gaussians.<sup>[measured on a toy](../code/calc/variants/sets_serac_toy.py)</sup>

## 8. Limits and credit

On 87 the level of the entire bound is set by pair keys from ML-KEM-1024. In gates at 17 of 25 it is 8 to 14 bits under one stock key ([margins](other-sets-machinery.md#6-margins)). The limits stated in the three files still apply, with section 5's figures for the robust form. Corollary G covers static corruption, classical queries and streams from $`F`$, and [the sealed form](resets-seeds.md) applies to ML-DSA-65 only. Closing tables smaller than those of section 2 may exist.

The sums modulo 11 use the residue generators of [Piestrak, 1994](https://doi.org/10.1109/12.250610), which work on the half-period of the powers of two with complemented bits and carries. They are described for moduli $`2^n + 1`$ in sections II-B and III-A of [Piestrak and Patronik, 2025](https://arxiv.org/abs/2505.11928). [Triptych](../references.md#triptych) uses a division on shared bits to round to 44 arcs (Figure 16). The fifth roots of section 4 are computed along the lines of [Cascudo and Schnyder](../references.md#cascudo-schnyder), and the bits from squares and from candidates under an opened flag along those of [Damgård et al.](../references.md#dfknt06) The lift read modulo $`\mathsf{a}`$ is borrowed from [Azouaoui et al.](../references.md#abc22) (Algorithm 7, for 16 arcs) and [Coron et al.](../references.md#cgtz23). [Quorus](../references.md#quorus) recasts their form for MPC, reducing modulo 44 in the exponent of a subgroup of order 44 (section 4.3.1). The joined file cites the sources of the move under an integer mask.
