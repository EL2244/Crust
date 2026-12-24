# Comparison with the reference code

A cell gives the cases in which both sides said yes, and those in which both said no. No case had different answers.

| Case | EM-128f | 128f | EM-128s | 128s |
| --- | --: | --: | --: | --: |
| changed: a signature of the other variant | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: coefficients | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: corrections | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: counter | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: gate corrections | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: hidden commitments | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: iv_pre | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: last challenge | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: length | 0 / 10240 | 0 / 10240 | 0 / 10240 | 0 / 10240 |
| changed: masked witness | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: message | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: nodes | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: padding | 0 / 1675 | 0 / 1788 | 0 / 1370 | 0 / 1359 |
| changed: public key | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| changed: u tilde | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| key: ours, valid | 1425 / 623 | 1428 / 620 | 1393 / 655 | 1417 / 631 |
| key: theirs, with our public key | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signature: accepted | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signature: accepted where the PRG counter wraps | 1 / 0 | 1 / 0 | 1 / 0 | 1 / 0 |
| signature: equal | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signature: equal where the PRG counter wraps | 1 / 0 | 1 / 0 | 1 / 0 | 1 / 0 |
| signature: theirs, with rho of any length | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signer: a later counter | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signer: a long opening | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: a long opening, cut | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: a wrong bit of y | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: a wrong coefficient | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: a wrong correction | 17 / 2031 | 18 / 2030 | 0 / 2048 | 1 / 2047 |
| signer: a wrong correction, leaf 0 hidden | 128 / 0 | 128 / 0 | 128 / 0 | 128 / 0 |
| signer: a wrong gate correction | 1038 / 1010 | 1037 / 1011 | 1026 / 1022 | 972 / 1076 |
| signer: a wrong leaf commitment | 16 / 2032 | 13 / 2035 | 1 / 2047 | 2 / 2046 |
| signer: a wrong leaf commitment, that leaf hidden | 128 / 0 | 128 / 0 | 128 / 0 | 128 / 0 |
| signer: a wrong u tilde | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: a wrong witness bit | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: any root and iv_pre | 2048 / 0 | 2048 / 0 | 2048 / 0 | 2048 / 0 |
| signer: both low bits of the key set | 0 / 623 | 0 / 620 | 0 / 655 | 0 / 631 |
| signer: one grinding bit set | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| signer: one grinding bit set, cleared in the signature | 0 / 2048 | 0 / 2048 | 0 / 2048 | 0 / 2048 |
| digest of our signatures | 711ad57d | 4f660053 | fffbc791 | a7d05ffa |

| Planted fault | Found by |
| --- | --- |
| the padding is not checked | changed: padding |
| the parser ignores trailing bytes | changed: length |
| the last comparison leaves out the grinding bits | signer: one grinding bit set, cleared in the signature |
| the parser takes a long opening | signer: a long opening |
| a key may have both low bits set | key: ours, valid |
| only 600 bytes of the message are hashed | signature: equal |
| the counter of the PRG carries into the next word | signature: equal where the PRG counter wraps |
| the verifier reads 24 bits of the grinding counter | changed: counter; signer: a later counter |
| the verifier refuses to have leaf 0 of vector 1 hidden | signer: a later counter; signer: a wrong correction, leaf 0 hidden; signer: any root and iv_pre |
