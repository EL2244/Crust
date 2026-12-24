import HelpersCores.Statement.Values
/-! # Outside helpers on cores: the statements

`M` helpers with no share of the key prepare for `T` of `N` outside holders, who make stock ML-DSA-65 signatures. The statements follow proofs/stored-value-cores.md.
No helper and no share occurs in the game, so it is no proof for either threshold. The game of `Wire` has both.

* `Statement.Locks`: the two locks of an honest signer under lasting keys.
* `Statement.Signers`: marks and steps of the signers, the game, the reduction, and steps 2, 3 (for covers) and 5 of the proof of Theorem 1 there.
* `Statement.Values`: the stored value, the sums of rows and messages, and single messages. -/
