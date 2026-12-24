# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`toLattices`](Main.lean#L7) | [`ToLattices`](Statement.lean#L20) | With ideal draws and classical calls to a random oracle, the chance of forging under an ML-DSA-65 key, given all of t and no signature, is at most the sum of advantages against ML-DSA-65's own instances of MLWE and SelfTargetMSIS (in the form with two hash calls). | 362 |
| [`toStock`](Main.lean#L8) | [`ToStock`](Statement.lean#L26) | With ideal draws and classical calls to a random oracle, forgery of ML-DSA-65 given all of t and no signature is at most its EUF-CMA with t1 alone public, for a signer of 814 to 2^64 passes, plus 2^-199, by a forger that asks for 2^38 signatures and solves linear programs in uncounted time. | 395 |
