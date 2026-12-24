# Second implementation of glaze-lasting-levers

Sections 2 to 5 of [the specification](../../../../specs/glaze-lasting-levers.md) are implemented here, with section 8 of [the specification on samples](../../../../specs/glaze-lasting-samples.md) in pools.py. The program follows the specification's text and recomputes the [vectors](../vectors) a line at a time.

## Usage

- `python3 check.py FILE` takes `ring.txt` or `coins.txt` and recomputes it line by line.
- `python3 runs.py FILE` recomputes the lines of `session.txt` or `signing.txt`. In `session.txt`, the set, the sid, the bytes of party 0, the digests and the bytes of the toss come from the line as written.

## Dependencies

The program reuses parts of three other implementations:

- hashes, draws, combs, pools and the driver for pools and calls from [the lasting-key implementation](../../lasting/reference);
- stores, samples, Check and the proof of a score from [the implementation for samples](../../lasting-samples/reference);
- keys and a party's own draws from [the glaze-joined implementation](../../joined/reference), which lists the parts that follow the code. keyed.py forms the keys of the tests, on groups from [the programs next to the specifications](../../../../specs/reference).

## Limitations

The program carries out only the steps of honest parties. It runs their tests on honest messages alone, plays no refusal, and is not constant-time.

In classes 1 to 3 of `session.txt` no step reads the digest given after round 1, so a wrong value on that line is not caught.
