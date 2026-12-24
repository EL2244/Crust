# Reference program for Graupel's test vectors

Written in Python, this program rebuilds Graupel's test vectors, working almost entirely from the text of the specification, and checks them against the files. For five vector files ([core](../vectors), [fhe](../../fhe/vectors)) it calculates every line but one (see Usage) without ever opening a vector file, then matches the result against the corresponding line in the file. It implements all the steps of [the specification](../../../../specs/graupel.md) other than the homomorphic evaluation of section 8.

## Sources

The program was written using the specification, one clause of [key generation](../../../../specs/graupel-keygen.md) and the READMEs of the vector folders. From the Rust code it takes only the following:

- two lines dealing with the mark and the checksum;
- the calls that form table.txt and four more lines of the vectors (four constants of the dealer and the order of a block's ciphertexts).

In these calls, the functions and constants used are those of the rest of the program.

Where the wording of the specification can be read in more than one way, the vectors decide which reading is intended. In those places the program follows the reading that agrees with the vectors.

## Usage

    python3 all.py              # each line, then planted changes, each of which must make a line fail (minutes)
    python3 all.py --lines      # the lines alone
    python3 all.py --readings   # other readings of the text and small changes, each with the lines that it makes fail

The dependencies are numpy, mpmath and pycryptodomex, in the versions listed in [calc/requirements.txt](../../../calc/requirements.txt). One line of [the expected output](../../../calc/graupel/reference.out) is marked as not run. That line, certificate steps, pins the floating-point output of the code to the last bit. The specification leaves these bits open, and [the crate's own test](../../fhe/tests/vectors.rs) checks the line.

## Limitations

Since no line of these five files depends on the call that joins BlockHash to the engine's ciphertexts and bounds, the program does not check that call independently.

The same goes for the bounds of Table 4 and the cut of Round: no draw in the vectors reaches them, so none of the lines the program computes depends on them.

The program is slow and not constant-time, and it does nothing to protect secrets.

## Modules

| Module | Part of the specification |
|-|-|
| hashes, params, ring | sections 2 to 4 |
| block | sections 5 and 6 |
| table, refdealer | section 7, Appendix B |
| ops, appendix | section 9, Appendix A |
| samplers | sections 10 and 11 |
| protocol, mldsa | section 12, FIPS 204 |
| vec_core, vec_run, vec_fhe | the lines, formed with no vector file open |
| changes | the planted changes and the other readings |
