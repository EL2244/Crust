# Comparison with the reference code

A cell gives the cases in which both sides said yes, and those in which both said no. No case had different answers.

| Case | gf16-fast-ct | gf16-short-ct |
| --- | --: | --: |
| changed: alpha_1 | 0 / 2048 | 0 / 2048 |
| changed: correction | 0 / 2048 | 0 / 2048 |
| changed: counter | 0 / 2048 | 0 / 2048 |
| changed: hidden commitment | 0 / 2048 | 0 / 2048 |
| changed: length | 0 / 10240 | 0 / 10240 |
| changed: message | 0 / 2048 | 0 / 2048 |
| changed: nodes | 0 / 2048 | 0 / 2048 |
| changed: public key | 0 / 2048 | 0 / 2048 |
| changed: salt | 0 / 2048 | 0 / 2048 |
| changed: sig_id | 0 / 2048 | 0 / 2048 |
| key: equal | 2048 / 0 | 2048 / 0 |
| signature: accepted | 2048 / 0 | 2048 / 0 |
| signature: equal | 2048 / 0 | 2048 / 0 |
| signer: a later counter | 2048 / 0 | 2048 / 0 |
| signer: a wrong alpha_0 | 0 / 2048 | 0 / 2048 |
| signer: a wrong alpha_1 | 9 / 2039 | 0 / 2048 |
| signer: a wrong alpha_1, leaf 0 hidden | 128 / 0 | 128 / 0 |
| signer: a wrong bit of the solution | 0 / 2048 | 0 / 2048 |
| signer: a wrong bit of y | 0 / 2048 | 0 / 2048 |
| signer: a wrong correction | 6 / 2042 | 2 / 2046 |
| signer: a wrong correction, leaf 0 hidden | 128 / 0 | 128 / 0 |
| signer: a wrong leaf commitment | 4 / 2044 | 1 / 2047 |
| signer: a wrong leaf commitment, that leaf hidden | 128 / 0 | 128 / 0 |
| signer: a wrong node | 0 / 2048 | 0 / 2048 |
| signer: any roots | 2048 / 0 | 2048 / 0 |
| signer: just enough zero bits | 2048 / 0 | 2048 / 0 |
| signer: one zero bit too few | 0 / 2048 | 0 / 2048 |
| signer: too few zero bits | 0 / 2048 | 0 / 2048 |
| digest of our signatures | 5e910947 | 8de51fe6 |

- gf16-fast-ct: 100 known answers
- gf16-short-ct: 100 known answers

| Planted fault | Found by |
| --- | --- |
| the verifier ignores one trailing byte | changed: length |
| the verifier asks for one zero bit less | signer: one zero bit too few |
| only 600 bytes of the message are hashed | signature: equal |
| 24 bits of the grinding counter are encrypted | signer: a later counter |
| the verifier refuses the point zero | signer: a wrong alpha_1, leaf 0 hidden |
