import Pingo.Coin.Statement.Rows
import Pingo.Coin.Statement.Coin
import Pingo.Coin.Statement.Masks
import Pingo.Coin.Statement.Lack

/-! # Pingo: the coin, the window and the lack

A signature must not show the key, so an attempt is released by rejection sampling: with a chance in proportion to
`e^(δ n)`, for the sum `n` of the scores of its signers. The test adds a secret coin `E` with nearly geometric masses to this sum,
and passes if `n + E` lies in a window. Scores and coin travel under masks, so the test shows only `n + E`.

The files hold the rows of parameters (`Rows`), the coin as a function of fair bits (`Coin`), the masks of scores (`Masks`), and
the window with the lack (`Lack`). Section 2 and Lemma 9 (a), (c) and (d) of proofs/pingo.md are stated here, and "the specification" is specs/pingo.md. The
folder holds no reduction and no assumption. It does
not bound the mean mass of the lack, and it does not model the engine that computes the coin. -/
