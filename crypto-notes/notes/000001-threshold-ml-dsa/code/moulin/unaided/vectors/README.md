# Test vectors for unaided Moulin

These files give a byte-exact specification of unaided Moulin, covering the layout of each session, the engine's programs, the session layer and complete runs. Lines are name–value pairs. Long values appear as their byte length and their SHA3-256 hash. Names and symbols match those of the [protocol](../../../../specs/moulin-unaided.md) and [engine](../../../../specs/moulin-unaided-engine.md) specifications. The tests compare their output with these files. If WRITE_VECTORS=1 is set, they write the files from scratch.

Vectors for the engine itself, including the tapes of engine.txt, are [next to its crate](../../mpc/vectors/README.md).

## Encodings

Values mod P, residues and fields use their wire packing. A value modulo a product of primes is written as one vector per prime, with the primes in order. *Words* (8 bytes) and *triples* (24 bytes) are both little-endian signed integers.

## Layouts (layouts.txt)

The file gives, session by session:

- the numbers of ciphertexts, pairs and opened slots;
- the pairs, with the lower ciphertext of each first;
- for every run of opened places, its first place and the first place after it, as words.

Places are numbered through the ciphertexts first and then through the pairs, and a run ends where its pair ends.

## Programs (programs.txt)

The programs have a lone holder, at rank 0, which holds every value and adds the constants without a pad. The four kinds of program are key (the standard key), wide (the small set of the lopsided key), batch4 (four attempts, with the small set of the standard key) and reshare. Their tapes are those of engine.txt.

- Slots: the slots of all ciphertexts, in order, are given by P("program KIND slots"). A pair's slot is the product of its two factors, even for an opened pair.
- Set sources: some sources are set, after the draw, to 1 (bit 1) or −1 (bit 0). In key, the bits of candidate 0 are all 1 and those of candidate 1 are all 0, so the first TestBit encounters r = 0. In batch4, the bits are all 1 in candidate 0 of attempt 1 and in both candidates of attempt 2, which makes attempt 2 void.
- Toss 4 is formed the same way as in engine.txt. In the line cv, cv_1 to cv_6 appear in sequence.
- Weights: P("program KIND weights") gives a weight per opened value, in opening order, from round 3 onward.

Each program is written out in the lines below.

| Lines | Value |
|-|-|
| round R field F | the opened values, with their first 16 bytes; in round 4 of key, wide and reshare, field 0 holds the six sums of C9 |
| round R entry E | the part of the round that entry E of [the engine's Table 6](../../../../specs/moulin-unaided-engine.md#54-what-the-three-programs-open) opens; "then" marks an entry's second kind |
| weights to round R | the weights on all variables, ciphertexts and then pairs, from the values opened up to round R |
| weights ciphertext j; weights pair j; tot | the last weights before Unslot, and tot in decimal |

## Session layer (sessions.txt)

A name's *tape* is SHAKE256 of that name with no other input, read as bytes or, using rejection sampling, as values. Any value of 128 bytes or fewer is written out in full. "64 × 4" means 64 bytes of value 4. An *identity* on a 64-byte seed reads G(identity, seed) as the 64 bytes d, z for ML-KEM followed by hk.

The cases are cumulative. Formats and coins come first, then one key generation (Tools), which the cases after it reuse.

- Formats: committee o, of order number o = 1 or 2, has T = 2, N = 3, key set 0 and label 32 × 7, and party i has the seed of tape "identity o i". The key's ρ and t are read from tapes "rho" and "t". The share belongs to party 2 in committee 1. Its name is 64 × 2 and its CRS seed 64 × 3, sh and sq come from tapes "sh" and "sq", and the keys are 96 bytes of tape "keys" with its own 32 set to zero. The key file gives order number 1. The stored mark, on a line of its own, is the mark on this share under party 2's identity in committee 1. Both tasks give committee 1, S = {1, 3} and that name, and committee 2 is the target of the resharing.
- Coins: all parties have hk = 64 × 4 and st = 64 × 5.
- Tools, from sid onward: party 2 in a key generation on S = {1, 2, 3}, with 64 × 1 as the committee's hash in its task. Nonces are taken from the start of tape "nonces", and k_ij, for i < j, is the first 32 bytes of tape "key i j". All lines use dg after round 0, and zero-shares have five values each. The dither's second attempt and part take number 3 (streams 12 to 15), with 1,536 values. In the commitment line, the commitment is followed by rnd, which comes from tape "rnd".
- Rows on a tape: a set of rows is read mod P as the three coordinates of each row's key, then all masks, then one element of F for each mask's MAC. For Reveal, tape "mac" supplies two rows of three bare masks, each opened as one element of F, and tape "y" the six returned values.
- Digests: the weights are computed from sid and twelve values of tape "sd" and enter dg. Two picks, none and "abc", then enter that digest.
- Dealing: the same session, with committee 1's keys and with its hash as the context. Under the pair keys generated just before, party 2 deals its wide integers and the 5,901 values of tape "masks". Step 4, under toss 4 with the total 64 × 6, reads only its own points.
- Online: the same session on S = {1, 2}, with the small set, attempt 0 and the message "abc" under an empty context. Its task names this S and its nonces are the first 128 bytes of tape "nonces", so that sid and dg differ. Party i's digit rows (256 of 3 masks), test row (3,201), cell row (120) and cover rows (429 of 1) are read from tape "attempt i", in that order. The ties of the test row, the cell row and cover rows 4 to 429 are read from tape "ties", and the remaining ties are all 0. The sums of loading are on tapes "D" and "dw", the zero-share on the nonce on "zero i", and the additive share mod q on "s1 i". Each of the parties takes dithers 0 and 1. The rows are arbitrary, so the run ends without a signature.
- Wider cases: Deal at T = 3 has the same masks and wide integers but takes its pair keys from the tapes. The file has, for each parameter set, g_1, g_2, Λ_1, Λ_2, both caps, both ends of the window, and party 2's dithers 0 and 1 in the key generation of Tools, on dg after round 0, at 16 bytes per value.
- More requests: attempt 1 takes its data from tapes "second attempt i", "second ties", "second dw" and "second zero i", and uses dithers 2 and 3. "Two attempts" asks for attempts 0 and 1 on "abc". For the message "3214492", attempt 0 picks the last of its 16 offsets. For "113734970" it picks nothing, whether run alone or together with attempt 1.

## Complete runs (runs.txt, lattice-run.txt, carried-run.txt, varied-run.txt)

Every run has a name. The standard run (key set 0) and the lopsided run (key set 1) use the plain engine, which is described at the end of this section. The lattice run (key set 0) uses the engine of the specification. The file carried-run.txt holds the run called carried (key set 0), which uses [products by carries](../../../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional) and tasks starting with moulin-c.

The seed S(purpose, p, c) is the first 64 bytes of SHAKE256 of the concatenation of "harness/seed", c as 8 little-endian bytes, and the text "name/purpose/p".

| Session | Parties | Seeds |
|-|-|-|
| committees 0 and 1 | T = 2, N = 3, label 32 × 0, order number 0 or 1 | party i of committee o has the identity on S(identity, i − 1, o) |
| key generation c | committee 0 | st = S(keygen, i − 1, c) |
| resharing c | S = {1, 3} of committee 0, to committee 1 | st = S(reshare, i − 1, c) at old party i, S(reshare, i + 2, c) at new party i |
| batch c, four attempts | S = {2, 3} of committee 1 | st = S(batch, i + 2, c) |
| batch c attempt a | one request for each attempt in rising order, until one signs | the message is 8 × 0 with an empty context |

The "opens" line contains the task or the request. "Messages" is the concatenation of what the parties send in a round. The "replies" line is the concatenation of what each reader receives, common part first and private part second. Both follow increasing order of place, with old parties ahead of new ones. For the lopsided run the files give the results and nothing else.

In the run "varied 6" (key set 0, plain engine), both committees have T = 3 and N = 4, and every session uses S = {1, 2, 3, 4}. Hence the parties of committee 1 use p = i + 3 in the seeds of the resharing and the batch, while keeping S(identity, i − 1, 1). Its first key generation fails C10, and its round 29 receives no reply. Batch 952 is the only batch it runs, and in it attempt 0 is void. Attempts 1 and 2 share one request, and one of the two signs. Attempt 3 signs the key file.

Across every run, a session passes when none of its checks fails, and a request passes when one attempt or more signs.

### The plain engine

The plain engine hides nothing and is for tests only. It retains the rounds and the tosses. Its streams are G(draw, dk, name, 0 in two bytes), where dk is the engine's dk of round 1 or 3.

- In round 1 the engine has a single summed field of values mod P, which contains the party's shares of all ciphertext slots, drawn from the stream upload.
- Round 2 and the final check have no engine field. In them the messages either hold the other fields or are empty.
- In round 3 there is a single field with a value mod P per slot of every pair. That value is the product at rank 0 and 0 elsewhere. At each hidden slot the next value of the stream products is added to it, and the party retains the negative of that stream value. At opened slots no value is read.

As in Multiply, the coordinator opens the sums and distributes them.
