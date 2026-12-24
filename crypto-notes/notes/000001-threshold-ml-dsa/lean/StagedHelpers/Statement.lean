import StagedHelpers.Statement.Honest
import StagedHelpers.Statement.Identity
import StagedHelpers.Statement.Translator
/-! # Staged openings on three helpers: the definitions

Three helpers keep an ML-DSA-65 key in three pieces and prepare batches for any named set of `T` or more signers, who then make stock signatures. One helper, `T - 1`
listed signers and the coordinator may be corrupt. The files follow proofs/stored-value.md, sections 2 and 3, on proofs/nunatak-helpers.md, and
*the specification* is specs/stored-value.md, which fixes the late form alone. `HelpersCores` reads definitions and lemmas of this folder. The theorems here prove
`Identity`, `StoredHides`, `Solves` and `RowsLocal`, and the witnesses show that the games over the ideal steps and on messages can be played, won and lost. No
theorem gives a bound on forgery in these games, or says that an honest run on messages signs.

**Limits of the games.** A message is the formatted `M'`. Key generation, registration, PRFs, ML-KEM and links are ideal. All helpers share one `T`,
where the specification lets them differ and the least one binds. Corruption is static, calls are classical, and running time is not counted.

**The work of the solvers.** No theorem reads the translator, the reduction to the online game or the terms of their bounds. In the proof on paper the solvers of MLWE run the translator. As written it draws
whole records, searches lists in order and forms the rows of a batch again at each move. The margins
of proofs/stored-value.md, section 1, also need records drawn field by field, rows kept for each batch, and a hidden seed fitted only when an honest party first
uses its request. None of this is
proved here.

* `Statement.Identity`: the stored value, with Lemmas 1 and 2 of proofs/stored-value.md.
* `Statement.Steps`: the ideal steps with stray openings, their game, and the reduction to Nunatak's online game.
* `Statement.Values` and `Statement.Parties`: the hand-off and signing on messages, over ideal batches, in four forms.
* `Statement.Translator`: the translator from messages to the ideal steps.
* `Statement.Honest`: the rows of a helper, and honest runs. -/
