import Refine.Rime.Statement.Adaptive
import Refine.Rime.Statement.Bodies
import Refine.Rime.Statement.Bound
/-! # The crate rime computes the model of Rime

The claims cover key generation, recovery and signing in the masked form of ML-DSA-65, with stock or Gaussian pieces (the
suites 1 and 5, also with wanted attempts), and with accept bits first (suite 2, up to five parties), each with or without
the option of fewer attempts, for the parties and for the coordinator. The model's main game has no Respond, coordinator or reasons, so the tie defines these.
Statement/World evaluates the model at fixed functions, Statement/Outside names what
is asked of the calls that are not translated, Statement/Bytes and Statement/Blame add encodings and reasons of refusal,
Statement/Coordinator adds the honest coordinator, Statement/Picks reads what a signer hands to it, Statement/Calls holds one claim for each call, and Statement/Game plays
the forgery game with the translated calls. Statement/Bound holds Rime's bounds for this game, with
SHAKE256 and SHAKE128 as random oracles, and under wanted attempts for the weak win alone.
Statement/Adaptive does the same under adaptive corruption. Statement/Reasons, which has a claim of its own, shows the
adversary why a call refused. Statement/Bodies shows that hash.rs and the calls of ML-DSA-87 meet their laws
at the standards' functions. Statement/Sized and Statement/Written, also with a claim of their own, say when a description is written, and Statement/Host what the calls of host.rs and the frames of link.rs return. The claims for bound sessions are in Statement/Gated, and Refine.Rime.Gated proves them. -/
namespace Rime.Tie
def Claim : Prop := (∀ [Form], Form.bound = false → Refines ∧ Carries ∧ Unique ∧ Follows ∧ Judged ∧ Bounded ∧ Lifts ∧ Exact ∧ ExactNamedRnd ∧ Assembles ∧
  Determined ∧ Adaptive.Claim) ∧ Counted ∧ Optioned ∧ Bodies
end Rime.Tie
