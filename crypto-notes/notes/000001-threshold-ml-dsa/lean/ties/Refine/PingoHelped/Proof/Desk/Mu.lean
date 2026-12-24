import Refine.PingoHelped.Proof.Desk.Base
/-! # A session keeps its mu -/
noncomputable section
namespace Refine.PingoHelped
open Classical
open Common (Bytes)
open _root_.Pingo
variable {σ β δ ι : Type} {I : σ → Prop}

/-- The step keeps I, whether it replies or refuses. -/
def Stays (I : σ → Prop) (x : Q σ β) : Prop := ∀ s, I s → I (x.run.run s).2
theorem Stays.pure (a : β) : Stays I (pure a) := fun _ h => h
theorem Stays.get : Stays I (get : Q σ σ) := fun _ h => h
theorem Stays.must (c e) : Stays I (must c e) := fun s h => by rw [Q.run_must]; split <;> exact h
theorem Stays.modify {f : σ → σ} (h : ∀ s, I s → I (f s)) : Stays I (modify f : Q σ PUnit) := h
theorem Stays.bind {x : Q σ β} {f : β → Q σ δ} (h : Stays I x) (g : ∀ a, Stays I (f a)) : Stays I (x >>= f) := fun s q => by
  have := h s q
  rw [Q.run_bind]
  rcases e : x.run.run s with ⟨_ | a, s'⟩ <;> rw [e] at this
  exacts [this, g a s' this]
theorem Stays.each (l : List ι) (f : ι → β → Q σ (ForInStep β)) (h : ∀ i b, Stays I (f i b)) (b : β) : Stays I (forIn l b f) := by
  induction l generalizing b with
  | nil => exact .pure _
  | cons i l ih => rw [List.forIn_cons]; exact (h i b).bind fun a => by cases a; exacts [.pure _, ih _]

theorem keepsMu : KeepsMu := by
  refine fun Γ K D m => ⟨fun x V ctx msg y e => ?_, fun y steer k => ⟨?_, ?_, ?_⟩⟩
  · unfold Signer.asks at e
    split at e
    · split at e <;> cases e
      assumption
    · cases e
  · unfold Signer.revealed
    rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.set_bind]
    split_ifs
    · refine (?_ : Stays (fun s : Asked => s.mu = y.mu) _) _ rfl
      repeat' first
        | exact Stays.must _ _
        | exact Stays.pure _
        | exact Stays.get
        | (apply Stays.modify; exact fun _ h => h)
        | refine Stays.each _ _ (fun _ _ => ?_) _
        | refine Stays.bind ?_ fun _ => ?_
    all_goals rfl
  · unfold Signer.scored
    rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.must_bind, Q.lift_bind]
    split_ifs <;> try rfl
    split <;> try rfl
    rw [Q.lift_bind]
    split <;> try rfl
    split <;> rfl
  · unfold Signer.proved
    rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.orFail_bind]
    split_ifs <;> try rfl
    cases y.call <;> rfl

end Refine.PingoHelped
