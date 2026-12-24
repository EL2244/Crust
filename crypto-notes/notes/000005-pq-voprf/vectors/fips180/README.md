# Test vectors for SHA-256

Each line of sha256.txt gives a digest and its message in hex. These are NIST's CAVP vectors for byte-oriented messages, all 65 of ShortMsg and four of LongMsg, as [note 000014](../../../000014-standards/vectors/Fips180/README.md) stores them. They are read by the test code/tokens/tests/cavp.rs.
