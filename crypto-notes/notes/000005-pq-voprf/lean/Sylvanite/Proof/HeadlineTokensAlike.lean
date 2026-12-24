import Sylvanite.Witness.Tokens.Alike
/-! Facts on runs of the client (Proof/Defs/Tokens/Alike.lean), without assumptions on the OPRF. -/
namespace Sylvanite.Headline
open Tok Impl.Tok

/-- A fitting token is shown after a read and a swap of the wallet. -/
theorem tokens_direct : Runs.Direct := Cl.direct

/-- With common lists: the same key or none in a period, and one address. -/
theorem tokens_same_choice : Runs.SameChoice := Cl.same_choice

/-- With record 0 honest and the swaps for a cell in the order of their periods: one note for it in a period. -/
theorem tokens_one_try : Runs.OneTryEach := Cl.one_try_each

end Sylvanite.Headline
