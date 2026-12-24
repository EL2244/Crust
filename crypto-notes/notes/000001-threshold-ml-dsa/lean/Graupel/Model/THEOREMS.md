# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`model_constants`](Main.lean#L11) | [`Constants`](Statement.lean#L29) | The modulus chain has 34 distinct numbers, each 1 modulo 197,120 (the claim does not say that they are prime), 48 of the table's rows lie in the ring of the evaluation key, and the plaintext modulus's fourth powers, the unit F, γ₀ (between 4.2309 and 4.231) and the step maps' end values are the specification's. | 85 |
| [`model_slot_constants`](Main.lean#L12) | [`SlotConstants`](Statement.lean#L36) | The constants C and D of the key rows, computed from their definitions modulo 769^4, have the specification's values 1,335,847 and 340,837,298,064; what they mean at the slots is not proved here. | 24 |
| [`model_key_rows`](Main.lean#L13) | [`KeyRows`](Statement.lean#L38) | The payload of the five key rows does not read the evaluation key sk, while the payload of some row of the kind that holds sk² does (a control, not tied to the table's own row). | 146 |
| [`model_high_bits`](Main.lean#L14) | [`HighBits`](Statement.lean#L44) | The high bits that the offset pick reads are not FIPS 204's HighBits: at w = 261,888 they give 1 where HighBits gives 0. | 62 |
| [`model_embeddings`](Main.lean#L15) | [`Embeddings`](Statement.lean#L47) | The ring of the opening key has 15,360 embeddings, and an error of Euclidean norm at most 2^-122.55 Q over its coefficients can have Euclidean norm above 2^-118.55 Q over the embeddings. | 27 |
| [`model_test_rate`](Main.lean#L16) | [`TestRate`](Statement.lean#L52) | A key passes the key test with positive chance. | 32 |
| [`model_layout`](Main.lean#L17) | [`Layout`](Statement.lean#L54) | The table's layout of a lock secret reads back the 960 coefficients on which such a secret is drawn. | 17 |
| [`model_secret_norm`](Main.lean#L18) | [`SecretNorm`](Statement.lean#L56) | A lock secret can have a norm above 27, the specification's bound, which the model's draw does not apply. | 19 |
| [`model_decodes`](Main.lean#L19) | [`Decodes`](Statement.lean#L59) | The sum of the signers' encoded strings plus an error below half a step at each place decodes to each signer's string. | 33 |
| [`model_decode_edge`](Main.lean#L20) | [`DecodeEdge`](Statement.lean#L64) | With one signer and the zero string, adding exactly half a step at every place of the lock changes the decoded unlock string, so the decoder's bound on the error must be strict. | 32 |
| [`model_sparse`](Main.lean#L21) | [`Sparse`](Statement.lean#L67) | The sparse ternary draw is 0 with chance 15/16, and 1 or -1 with chance 1/32 each. | 6 |
| [`model_mix_scales`](Main.lean#L22) | [`MixScales`](Statement.lean#L69) | The mixing multiplies the sum of squares by 20,480, so its matrix has orthogonal rows. | 31 |
| [`model_all`](Main.lean#L23) | [`All`](Statement.lean#L71) | The twelve checks on the definitions of Graupel's model (constants, key rows, high bits, embeddings, key test, lock secret, decoder, sparse draw and mixing) hold together. | 394 |
