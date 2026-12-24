import Rime.Proof.OpenSessions.Spec
open Common
noncomputable section
namespace Rime.Sess
open Classical Function Shared.Games Common Rime.Open
theorem codes_hold : Codes := by
  intro j hj
  have one {Q' Z G : Type} {R' : Q' → Type} {V : Z → Type} [AddCommGroup G] (e : (y : Q' ⊕ Z) → Common.Two R' V y → G) (z : Z)
      (f : V z → G) : Hop.Ends (onSide fun _ => true) e (.ask (.inr z) fun r => .ret (f r)) j :=
    ⟨rfl, by rw [if_neg (by omega)]; exact ⟨hj, fun _ => trivial⟩⟩
  refine ⟨fun ℓ W G _ code => ⟨fun | .h x => code _ | .pad _ _ _ d => fun r => code (Dig × Wraps ℓ) (d, r), fun h z h' => ?_,
    fun t x hx => ?_⟩, fun S T G _ code => ⟨fun z => code _, fun _ _ h => h, fun _ x hx => ?_⟩⟩
  · cases z with
    | h x => exact h'
    | pad g i S d => exact fun a b e => (Prod.mk.inj (h (.s (.cm g i S 0)) rfl e)).2
  · cases x with
    | s x =>
      refine .inr ?_
      cases x <;> simp only [reads, overlaid, split] <;> try exact one _ _ _
      all_goals rcases t _ with _ | v <;> [skip; trivial]
      · exact one _ _ _
      · exact one _ _ _
      · refine ⟨rfl, ?_⟩
        rw [if_neg (by omega)]
        refine ⟨hj, fun r => ⟨rfl, ?_⟩⟩
        split
        · exact ⟨0, fun r => by rw [zero_add]; rfl⟩
        · exact ⟨by omega, fun _ => trivial⟩
    | f y => exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
    | _ => cases hx
  · cases x with
    | s x => exact .inr (one _ _ _)
    | f y => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
    | _ => cases hx
end Rime.Sess
