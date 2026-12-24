import Rime.Proof.Adaptive.MoveDefs
import Rime.Proof.Claims
open Rime.Encoding
noncomputable section
namespace Rime.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n) (w : Wire (setting ρ W))

theorem code_mv (z : Ora (signer ρ W)) : (code (wire cs w)).code (mvOra cs z) = (code w).code z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem sized_mv (x : Point (setting ρ W)) : Sized (mvPt cs x) ↔ Sized x := by
  cases x <;> first | exact Iff.rfl | (rename_i u; cases u <;> exact Iff.rfl)
theorem own_mv (z : Ora (signer ρ W)) : (code (wire cs w)).Own (mvOra cs z) ↔ (code w).Own z := by
  have e := code_mv cs w z
  rcases z with x | r | x | y
  · exact and_congr (sized_mv cs x) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
  · exact and_congr (by cases x <;> exact Iff.rfl) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
theorem reading_mv (o : Encoding.Stream) (z : Ora (signer ρ W)) :
    backOra cs z ((code (wire cs w)).reading o (mvOra cs z)) = (code w).reading o z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem packing_mv (z : Ora (signer ρ W)) (a) : (code (wire cs w)).packing (mvOra cs z) a = (code w).packing z (backOra cs z a) := by
  revert a
  rcases z with x | r | x | y
  · cases x <;> first | exact fun _ => rfl | (rename_i u; cases u <;> exact fun _ => rfl)
  · exact fun _ => rfl
  · cases x <;> exact fun _ => rfl
  · exact fun _ => rfl
theorem owned_mv (y : Bytes) :
    (∃ z, (code (wire cs w)).Own z ∧ (code (wire cs w)).code z = y) ↔ ∃ z, (code w).Own z ∧ (code w).code z = y :=
  ⟨fun ⟨z, a, b⟩ => ⟨mvOra (W := recast W cs) (W.C, W.h) z, (own_mv (W := recast W cs) (W.C, W.h) (wire cs w) z).2 a,
    (code_mv (W := recast W cs) (W.C, W.h) (wire cs w) z).trans b⟩,
  fun ⟨z, a, b⟩ => ⟨mvOra cs z, (own_mv cs w z).2 a, (code_mv cs w z).trans b⟩⟩
theorem wired_mv (hw : Wired w) : Wired (wire cs w) := ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, hw.2.2⟩
theorem own_one (hρ : ρ ∈ allowed) (hw : Wired w) {z z' : Ora (signer ρ W)} (a : (code w).Own z) (b : (code w).Own z')
    (e : (code w).code z = (code w).code z') : z = z' := by
  have one := oneMasked ρ hρ W w hw.1 hw.2.2
  rcases z with x | r | x | y <;> (try exact a.elim) <;> rcases z' with x' | r | x' | y <;> (try exact b.elim)
  · exact congrArg _ (Sum.inl.inj (one (x₁ := .inl x) a (x₂ := .inl x') b e))
  · exact nomatch one (x₁ := .inl x) a (x₂ := .inr x') b e
  · exact nomatch one (x₁ := .inr x) a (x₂ := .inl x') b e
  · exact congrArg _ (Sum.inr.inj (one (x₁ := .inr x) a (x₂ := .inr x') b e))
variable {w}
theorem sort_mv (hρ : ρ ∈ allowed) (hw : Wired w) (y : Bytes) : (code (wire cs w)).sort y = mvOra cs ((code w).sort y) := by
  have o := owned_mv cs w y
  unfold Whole.Coding.sort Whole.Coding.Rooted
  by_cases e : ∃ z, (code w).Own z ∧ (code w).code z = y
  · rw [dif_pos e, dif_pos (o.2 e)]
    exact own_one _ hρ (wired_mv cs w hw) (o.2 e).choose_spec.1 ((own_mv cs w _).2 e.choose_spec.1)
      ((o.2 e).choose_spec.2.trans ((code_mv cs w _).trans e.choose_spec.2).symm)
  · rw [dif_neg e, dif_neg (mt o.1 e)]
    simp only [e, mt o.1 e, not_false_eq_true, and_true]
    split <;> rfl
theorem shown_mv (hρ : ρ ∈ allowed) (hw : Wired w) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (wire cs w)) false y o = Whole.shown (code w) false y o := by
  show (code (wire cs w)).fill _ ((code (wire cs w)).reading _ ((code (wire cs w)).sort y)) 0 = (code w).fill _ _ 0
  rw [sort_mv cs hρ hw]
  funext i
  unfold Whole.Coding.fill
  rw [packing_mv, reading_mv]
  rfl
theorem shown_any (whole : Bool) (hs : whole = true ∨ ρ ∈ allowed ∧ Wired w) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (wire cs w)) whole y o = Whole.shown (code w) whole y o := by
  cases whole with
  | true => rfl
  | false => exact hs.elim nofun fun c => shown_mv cs c.1 c.2 y o
variable (w)
def reads (z : Ora (signer ρ (recast W cs))) : Prog Whole.Hash (Whole.Hash.Ans (code w).L) z.Ans := (code (wire cs w)).text z
theorem text_at (z : Ora (signer ρ W)) (hz : ∀ r, z ≠ .a r) : (code w).text z =
    .ask (.o ((code w).code z)) fun o : B (code w).L => .ret ((code w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
theorem text_mv (z : Ora (signer ρ W)) : (ren cs z).via (reads cs w) = (code w).text z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show ((code (wire cs w)).text (mvOra cs z)).bind (fun a => .ret (backOra cs z a)) = _
    rw [text_at w z hz, text_at _ (mvOra cs z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv cs w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv cs w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    rfl
end Rime.Model.Adaptive.Moves
