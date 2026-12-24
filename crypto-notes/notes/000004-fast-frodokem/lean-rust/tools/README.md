# Tools of the translation

[The folder above](../README.md#layout-and-build) says what each script does. [edits.sh](edits.sh) changes the source of [Aeneas](https://github.com/AeneasVerif/aeneas) at the commit that [tools.sh](tools.sh) pins. It works by line numbers and checks the SHA-256 sum of the files before and after.

The Keccak in [Cosim.lean](Cosim.lean) performs ρ and π in a single pass over the lanes, as [RFC 9861](https://www.rfc-editor.org/rfc/rfc9861#appendix-A.1) does, and steps the shift register of the round constants on a byte. Both are methods of the Keccak team.
