# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Certificate

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`key_tails`](Certificate/Main.lean#L5) | [`Tails`](Certificate/Statement/Keys.lean#L27) | A ternary key of degree 61,440 with one nonzero coefficient in 16, on ideal draws, leaves the bound 650 on its size at some embedding, the bound 2,255,000 on the sum of its squared sizes over some set of 256 embeddings that agree on the roots of unity of orders 5, 7 and 11, and the bound 231,800,000 on that sum over one embedding of each conjugate pair, with chance at most 2^-137.3, 2^-142.1 and 2^-140.1. | 61 |
| [`bad_keys`](Certificate/Main.lean#L6) | [`Rare`](Certificate/Statement/Keys.lean#L58) | In Graupel with no key cycle, one draw of the dealer (39 large keys, the opening key, 48 seed values, the errors of 316 rows, a signing key that passes the key test, Γ and the lock secrets, on ideal draws) leaves its bounds with chance at most 2^-130.9; the step from these bounds to the premise on the evaluator is not covered. | 654 |
| [`bounds_met`](Certificate/Main.lean#L7) | [`Met`](Certificate/Witness/Spec.lean#L9) | Witness: some draw of the dealer lies within all bounds of Graupel.Acyclic.Certificate.bad_keys, with 39 keys that are not 0. | 652 |
| [`bounds_left`](Certificate/Main.lean#L8) | [`Left`](Certificate/Witness/Spec.lean#L11) | Control: some key that the dealer may draw leaves all three bounds of Graupel.Acyclic.Certificate.key_tails. | 58 |
