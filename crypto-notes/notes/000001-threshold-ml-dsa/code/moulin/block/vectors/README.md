# Test vectors for one block

These files specify one block of [Moulin in blocks](../../../../specs/moulin-block.md). The layout and linear maps of the block are in block.txt. Each of run.txt, lattice-run.txt and wide-run.txt contains a complete run of it. Each line records a name, the length in bytes of a value and the SHA3-256 hash of that value. The names match those in the [specification](../../../../specs/moulin-block.md). Encodings, seeds and the plain engine are shared with [the vectors of moulin-unaided](../../unaided/vectors/README.md). [engine-run-long.txt](../../mpc/vectors/README.md) fixes three of the engine's constants. The tests compare their output with these files. They regenerate the files when WRITE_VECTORS=1 is set.

## block.txt: layout and linear maps

The tape for a name is the output of SHAKE256 with the name as its only input. Slot c of ciphertext j is numbered 16,384 j + c. In this numbering, the slots of the pairs come after those of all ciphertexts. Except in the line "pairs", numbers are encoded as four little-endian bytes.

- *counts* records, in decimal, the number of ciphertexts, the number of pairs and the number of opened squares.
- *pairs* lists the two ciphertexts in each pair, two bytes apiece. [block.py](../../../calc/moulin/block.py) prints the same hash.
- *opened* lists, pair by pair, the first slot of each run of opened slots and the slot just after that run's last slot.
- *copy slots* lists the copy slots that are used, in ascending order. For each one, *copy entries* gives the number 256 b + k of the mask of x that it is used for. The value in the copy is entry 255 − k of polynomial b, which run.txt fixes.
- The lines on masks, sources and bits list slots in the program's reading order. *masks of MACs* lists those of m″.
- For each set, *places of rows* gives the first place of its first row and the first place of its last row. The sets come in this order: the key rows; attempt by attempt, the test row, cell row and digit rows; the product row; the cover rows of each attempt.
- *public signs* concatenates bytes_0 through bytes_17 of toss 1. In that toss, sid and total are the first 64 bytes of the tapes "sid" and "total".
- Under these public signs, *sums* maps 4,953,953 values of tape "inputs" (points, first and second own signs) to all the short sums and then all the long sums. *mixer* takes 670,400 values of that tape to the 670,208 kept values. Each line "transposed" applies a map's transpose to as many values of tape "weights" as that map has outputs. Values are drawn modulo P by rejection sampling, with each input beginning at the start of its tape, and are packed in 44 bits.

## run.txt, lattice-run.txt and wide-run.txt: complete runs

The seeds are all named "vectors". Key generation runs on the plain engine, with committee 0 of the moulin-unaided vectors and key set 5. It tries number 0, then the numbers after it in order, until one passes. The stored shares are on the first lines. Signers 1 and 3 go on to run a block with st = S(block, i − 1, 3), either on the plain engine (run.txt) or on the lattice engine (lattice-run.txt). The last eight remaining attempts go into one request, for the message of eight zero bytes with an empty context. wide-run.txt repeats run.txt with key set 6, so that two signers take the second row of Table 1 of the specification.

A line "Offline step r to i" contains what party i receives before sending its round-r message (the task, when r = 0). A line "from i" is that message. Online step numbers start at 0, which is round 1. "void" lists the void attempts. "signatures" is all the signatures produced, concatenated.
