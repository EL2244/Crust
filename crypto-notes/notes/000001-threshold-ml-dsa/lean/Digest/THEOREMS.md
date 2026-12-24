# Theorems of this folder

Design or topic: The extractable digest.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`decoding`](Main.lean#L18) | [`Decoding`](Statement.lean#L93) | Under a trapdoor for one key in a set of at most 4,096, every opening of the module digest has the decoded digits at that key. | 79 |
| [`planting`](Main.lean#L19) | [`Planting`](Statement.lean#L126) | A uniform matrix written into a uniform hash output leaves it uniform, and a written matrix is read back unless the output gave no matrix. | 41 |
| [`rarelyShort`](Main.lean#L20) | [`RarelyShort`](Statement.lean#L134) | A uniform hash output gives no matrix with a chance of at most 2^-240. | 27 |
| [`hides`](Main.lean#L21) | [`Hiding`](Statement.lean#L183) | Telling the planted table from a uniform one costs at most two advantages against the digest's own Module-LWE (rank 16, a 46-bit modulus, two samples for each address), which is not ML-DSA's instance. | 80 |
| [`worldTrapdoor`](Main.lean#L22) | [`WorldTrapdoor`](Statement.lean#L190) | The planted table, marked at one address, gives a trapdoor for that address in any set of at most 4,096 distinct addresses that holds it. | 73 |
| [`rounding`](Main.lean#L23) | [`Rounding`](Statement.lean#L221) | Digits in range open the digest that an honest party computes. | 83 |
| [`packing`](Main.lean#L24) | [`Packing`](Statement.lean#L265) | For each bound on the loops of FIPS 204, an ML-DSA-65 signature that its internal verifier accepts under this bound packs under it into digits in range, which unpack to the signature under the same key, message and bound. | 553 |
| [`familyDecoding`](Main.lean#L26) | [`Decoding`](Family/Statement.lean#L78) | If the modulus holds one decoding step for each digit value and the worst noise stays under half a step, then under a trapdoor for one key in a set within the limit on signers every opening has the decoded digits at that key. | 79 |
| [`familyDecodingNarrow`](Main.lean#L27) | [`DecodingNarrow`](Family/Statement.lean#L82) | If the modulus holds one decoding step for each digit value, and the summed sizes of a trapdoor for one key and of its errors keep the noise under half a step, every opening for a set of any size has the decoded digits at that key. | 77 |
| [`familyHides`](Main.lean#L28) | [`Hiding`](Family/Statement.lean#L138) | For any parameters, telling the planted table from a uniform one costs at most one advantage against Module-LWE at those parameters for each lower row, each with one sample for each column of each matrix in the table. | 91 |
| [`familyHidesMarked`](Main.lean#L29) | [`HidingMarked`](Family/Statement.lean#L143) | For any parameters, telling the planted table with one fixed place marked from a uniform one costs at most one advantage against Module-LWE at those parameters for each lower row, each with one sample for each column of each matrix in the table. | 93 |
| [`familyWorldTrapdoor`](Main.lean#L30) | [`WorldTrapdoor`](Family/Statement.lean#L148) | For any parameters, the planted table, marked at one place, gives a trapdoor for that place in each set of distinct places that holds it and stays within the limit on signers. | 78 |
| [`members`](Main.lean#L31) | [`Members`](Family/Statement.lean#L189) | The modulus holds one decoding step for each digit value in all three forms, and the worst noise stays under half a step for the module form at 4,096 signers, the ring form exactly up to 1,988 and its shown part exactly up to 355. | 46 |
| [`ringDecodes`](Main.lean#L32) | [`RingDecodes`](Family/Statement.lean#L193) | Over the draw of the planted table and its trapdoor, the ring form decodes every opening at the marked address for every set of at most 4,096 of up to 2^64 addresses, but for a chance of at most 2^-2800. | 124 |
| [`shownDecodes`](Main.lean#L33) | [`ShownDecodes`](Family/Statement.lean#L195) | Over the draw of the planted table and its trapdoor, the shown part of the ring digest decodes every opening at the marked address for every set of at most 1,008 of up to 2^64 addresses, but for a chance of at most 2^-680. | 126 |
| [`ringStreams`](Main.lean#L34) | [`Streams`](Family/Statement/Formats.lean#L35) | For any counts of draws and values, values written into a stream are read back unless it was short, and uniform values leave a uniform stream uniform; 8,192 values are one key's pair in the ring forms, and 8,600 uniform draws fall short of them with a chance of at most 2^-240. | 57 |
| [`ringInterleaving`](Main.lean#L35) | [`Interleaving`](Family/Statement/Formats.lean#L52) | The digits of a signature go into one polynomial and back, within their ranges. | 49 |
| [`ringRounding`](Main.lean#L36) | [`Rounding`](Family/Statement/Formats.lean#L72) | Digits in range open their rounded sum, in the ring form and in its shown part. | 87 |
| [`moduleAgrees`](Main.lean#L37) | [`ModuleAgrees`](Family/Statement.lean#L198) | The family's module form has the opening relation, trapdoor, decoder, planted table, mark and Module-LWE assumption of the digest in Digest.Statement. | 192 |
| [`full`](Witness/Decode.lean#L38) | [`IsTrapdoor`](Statement.lean#L75) | A trapdoor and an opening at the worst noise exist together for 4,096 indices. | 76 |
| [`Witness.too_many`](Witness/Decode.lean#L66) |  | Control: with 6,000 indices at the worst noise, decoding fails. | 69 |
| [`unplanted`](Witness/Decode.lean#L75) |  | Control: under a zero matrix one digest has two openings that differ. | 56 |
| [`gap_pos`](Witness/Hiding.lean#L55) |  | Control: an unbounded test on either lower row tells the planted table from a uniform one with an advantage above zero. | 59 |
| [`first_needed`](Witness/Hiding.lean#L61) |  | Control: the second reduction has no advantage with the test on the first row, so the first term of hiding is needed. | 68 |
| [`second_needed`](Witness/Hiding.lean#L69) |  | Control: the first reduction has no advantage with the test on the second row, so the second term of hiding is needed. | 66 |
| [`world_full`](Witness/World.lean#L11) |  | A planted table on 4,096 distinct addresses has a trapdoor. | 67 |
| [`same_address`](Witness/World.lean#L17) | [`IsTrapdoor`](Statement.lean#L75) | Control: two indices with one matrix have no trapdoor for one of them. | 48 |
| [`past_the_end`](Witness/Pack.lean#L63) |  | Control: the value 524,092, one past the range of z, is not read back from digits in range. | 11 |
| [`RingForm.too_many`](Witness/RingForm.lean#L71) |  | Control: in the ring form, decoding fails with 2,010 indices at the worst noise. | 75 |
| [`wide_world`](Witness/RingForm.lean#L89) |  | Control: some planted table of the ring form is not narrow, so the tail bound has content. | 93 |
