import MoulinHelped.Proof.CallLateLast
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {key : KeyInfo × List Bytes} {z : St G}

theorem loading_ending (t : Task G) (i key word told) : Ending (fun p : ReadyBatch => ∀ τ, p.image τ ≠ none → told τ ≠ none)
    (openMaskedKey t i key word told) := by
  unfold openMaskedKey
  rw [spread_bind]
  intro _ e
  dsimp only
  cases fit G.point t.parties t.f e
  · trivial
  intro _ e'
  dsimp only
  cases fit G.point t.parties t.f e'
  · trivial
  exact fun A τ h u => h (by simp only [u]; rfl)
theorem ending_signing {P : Unit → Prop} (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes) : Ending P (signing t i p ts msg) := by
  rw [signing_eq]
  intro _ _ _
  refine ending_bind _ fun z => ?_
  unfold signGv
  refine ending_bind _ fun pick => ending_bind _ fun _ => ending_bind _ fun v => ?_
  unfold signAcc
  refine ending_bind _ fun acc => ?_
  unfold signEnd
  exact ending_bind _ fun _ => fun _ _ => trivial
end MoulinHelped.ByteBlame.Road
