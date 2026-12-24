import Rime.Mldsa87.Masked.Proof.HashBytes.One
import Rime.Mldsa87.Proof.Game.MoveBase
import Rime.Mldsa87.Statement.Claims
open Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n) (w : Wire (setting ρ W))

theorem code_mv (z : Ora (signer ρ W)) : (code (wire h w)).code (mvOra h z) = (code w).code z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem sized_mv (x : Point (setting ρ W)) : Sized (mvPt h x) ↔ Sized x := by
  cases x <;> first | exact Iff.rfl | (rename_i u; cases u <;> exact Iff.rfl)
theorem own_mv (z : Ora (signer ρ W)) : (code (wire h w)).Own (mvOra h z) ↔ (code w).Own z := by
  have e := code_mv h w z
  rcases z with x | r | x | y
  · exact and_congr (sized_mv h x) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
  · exact and_congr (by cases x <;> exact Iff.rfl) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
theorem reading_mv (o : Encoding.Stream) (z : Ora (signer ρ W)) :
    backOra h z ((code (wire h w)).reading o (mvOra h z)) = (code w).reading o z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem packing_mv (z : Ora (signer ρ W)) (a) : (code (wire h w)).packing (mvOra h z) a = (code w).packing z (backOra h z a) := by
  revert a
  rcases z with x | r | x | y
  · cases x <;> first | exact fun _ => rfl | (rename_i u; cases u <;> exact fun _ => rfl)
  · exact fun _ => rfl
  · cases x <;> exact fun _ => rfl
  · exact fun _ => rfl
theorem owned_mv (y : Bytes) :
    (∃ z, (code (wire h w)).Own z ∧ (code (wire h w)).code z = y) ↔ ∃ z, (code w).Own z ∧ (code w).code z = y :=
  ⟨fun ⟨z, a, b⟩ => ⟨mvOra (W := counting W h) W.h z, (own_mv (W := counting W h) W.h (wire h w) z).2 a,
    (code_mv (W := counting W h) W.h (wire h w) z).trans b⟩,
  fun ⟨z, a, b⟩ => ⟨mvOra h z, (own_mv h w z).2 a, (code_mv h w z).trans b⟩⟩
theorem wired_mv (hw : Wired w) : Wired (wire h w) := ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, hw.2.2⟩
theorem own_one (hρ : ρ ∈ allowed) (hw : Wired w) {z z' : Ora (signer ρ W)} (a : (code w).Own z) (b : (code w).Own z')
    (e : (code w).code z = (code w).code z') : z = z' := by
  exact (Joined.sound hρ hw).one a b e
variable {w}
theorem sort_mv (hρ : ρ ∈ allowed) (hw : Wired w) (y : Bytes) : (code (wire h w)).sort y = mvOra h ((code w).sort y) := by
  have o := owned_mv h w y
  unfold Whole.Coding.sort Whole.Coding.Rooted
  by_cases e : ∃ z, (code w).Own z ∧ (code w).code z = y
  · rw [dif_pos e, dif_pos (o.2 e)]
    exact own_one _ hρ (wired_mv h w hw) (o.2 e).choose_spec.1 ((own_mv h w _).2 e.choose_spec.1)
      ((o.2 e).choose_spec.2.trans ((code_mv h w _).trans e.choose_spec.2).symm)
  · rw [dif_neg e, dif_neg (mt o.1 e)]
    simp only [e, mt o.1 e, not_false_eq_true, and_true]
    split <;> rfl
theorem shown_false (hρ : ρ ∈ allowed) (hw : Wired w) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (wire h w)) false y o = Whole.shown (code w) false y o := by
  show (code (wire h w)).fill _ ((code (wire h w)).reading _ ((code (wire h w)).sort y)) 0 = (code w).fill _ _ 0
  rw [sort_mv h hρ hw]
  funext i
  unfold Whole.Coding.fill
  rw [packing_mv, reading_mv]
  rfl
theorem shown_mv (hρ : ρ ∈ allowed) (hw : Wired w) (whole : Bool) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (wire h w)) whole y o = Whole.shown (code w) whole y o := by
  cases whole
  · exact shown_false h hρ hw y o
  · rfl
theorem face_shown (hρ : ρ ∈ allowed) (hw : Wired w) (whole : Bool) (o : (both (code w) whole).O) :
    (both (code (wire h w)) whole).shown o = (both (code w) whole).shown o := by
  rcases o with p | y
  · rfl
  · exact congrArg (· <$> Wide.bytes (code w) (.o y)) (funext (shown_mv h hρ hw whole y))
theorem text_at (whole : Bool) (z : Ora (signer ρ W)) (hz : ∀ r, z ≠ .a r) : (both (code w) whole).text z =
    .ask (.inr (.o ((code w).code z))) fun o : B (code w).L => .ret ((code w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
theorem face_text (whole : Bool) (z : Ora (signer ρ W)) :
    (ren h z).via (both (code (wire h w)) whole).text = (both (code w) whole).text z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show ((both (code (wire h w)) whole).text (mvOra h z)).bind (fun a => .ret (backOra h z a)) = _
    rw [text_at whole z hz, text_at whole (mvOra h z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv h w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv h w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    exact bind_pure ((both (code w) whole).text (.a r))
end Rime.Mldsa87.MaskedForm.Model.Moves
