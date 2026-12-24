# ACVP vectors for SLH-DSA-SHA2-128s

`slh-dsa-sha2-128s.jsonl` holds the tests for this parameter set, other than those with a pre-hashed message, from the folders `SLH-DSA-keyGen-FIPS205`, `SLH-DSA-sigGen-FIPS205` and `SLH-DSA-sigVer-FIPS205` of NIST's [ACVP server](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files). Each line is one test and keeps its `tcId`. A signature to be generated is given by its SHA-256 hash; a null context marks the internal interface. [`acvp.py`](../acvp.py) runs the tests.
