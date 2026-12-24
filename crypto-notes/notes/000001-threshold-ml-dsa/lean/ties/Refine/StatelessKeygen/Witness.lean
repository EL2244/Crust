import Refine.StatelessKeygen.Witness.Coordinator
import Refine.StatelessKeygen.Witness.Kept
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # The claims are not empty

Under outside calls with toy hashes, constant MACs and streams, and signatures that always verify, the laws are met, and the crate's
own calls reach a first view, a repaired end, a new coordinator and one that is Kept. None is an honest run, none meets
PlentyKeygen, and none has a coordinator send a request or name a party. Witness/Loads, Own, PartB, Refuses and Restart hold more. -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Result Common Rust nunatak_stateless
open Refine.Stateless (Words64)

/-- Some outside calls meet Laws and KemRuns, with no premise. -/
def LawsMet : Prop := ∃ X C k, @Laws X C ∧ @KemRuns X k
theorem lawsMet : LawsMet := ⟨outside, calls, _, laws, kem⟩
/-- new gives a party, and its answer to a List leaves a state with a view. -/
def ViewReached : Prop := Words64 → ∃ X E u sk f x rq b x' p, @Laws X E.toCalls ∧
    @keygen.Party.new X 0#usize u sk f = ok (.Ok x) ∧ @keygen.Party.answer X x rq = ok (.Ok b, x') ∧ Holds E x' p ∧
    p.view.isSome
theorem viewReached (h : Claim) : ViewReached := fun w =>
  let ⟨u, sk, f, x, rq, b, x', p, g⟩ := viewed h roundTrips_hold w
  ⟨outside, env, u, sk, f, x, rq, b, x', p, laws, g⟩
/-- new, an answer to a Repair and finish leave a final state, and the party then gives stored keys. -/
def EndReached : Prop := Words64 → ∃ X E u sk f x rq b x' d x'' p c, @Laws X E.toCalls ∧
    @keygen.Party.new X 0#usize u sk f = ok (.Ok x) ∧ @keygen.Party.answer X x rq = ok (.Ok b, x') ∧
    @keygen.Party.finish X x' d = ok (.Ok (), x'') ∧ Holds E x'' p ∧ p.final.isSome ∧
    @keygen.Party.stored X x'' = ok (some c)
theorem endReached (h : Claim) : EndReached := fun w =>
  let ⟨u, sk, f, x, rq, b, x', d, x'', p, c, g⟩ := ended h roundTrips_hold w
  ⟨outside, env, u, sk, f, x, rq, b, x', d, x'', p, c, laws, g⟩
/-- One complaint proves the accused false and another does not, one check passes and another fails, and one published key
passes where another fails. -/
def TestsDecide : Prop := ∃ X, ∃ E : Setting, @Laws X E.toCalls ∧
    (∃ h L c c', E.Proves h L c ∧ ¬ E.Proves h L c') ∧
    (∃ γ ws p p' e o, Passes 0 γ ws p e o ∧ ¬ Passes 0 γ ws p' e o) ∧
    ∃ u x x', (E.shows u 3 x).isSome ∧ E.shows u 3 x' = none
theorem testsDecide : TestsDecide :=
  ⟨outside, env, laws, ⟨_, _, _, _, (proves_iff 0).2 (by decide), fun h => (proves_iff 96).1 h rfl⟩,
    ⟨0, _, _, _, _, _, (passes_iff 0 0).2 rfl, fun h => one_ne ((passes_iff 0 1).1 h)⟩,
    _, _, _, Option.isSome_iff_exists.2 ⟨_, shows_some [] []⟩, shows_none [] [] []⟩
/-- No purpose is served in which an identity key is 1952 bytes of 0 or of 255. -/
def BlankRefused : Prop := ∀ (C : Calls) (u : Purpose) (b : Fin 256), b = 0 ∨ b = 255 → .replicate 1952 b ∈ u.ids → ¬ C.Serves u
theorem blankRefused : BlankRefused := blank_refused
/-- A coordinator starts. -/
def CoordinatorStarts : Prop := Words64 → ∃ X C c, @Laws X C ∧ @Steered X 0 c
theorem coordinatorStarts : CoordinatorStarts := fun w =>
  let ⟨c, h, _⟩ := coordinator_starts w; ⟨outside, calls, c, laws, h⟩

end Refine.StatelessKeygen.Witness
