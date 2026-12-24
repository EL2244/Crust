import Rime.BoundSessions.Proof.ByteRead
import Rime.BoundSessions.Proof.Game.MoveBase
import Rime.BoundSessions.Proof.Game.Sessions.MoveCode
open Rime.BoundSessions.Encoding Rime.Encoding
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Stream Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Wired counting wire)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Moves

end Rime.BoundSessions.Model.Moves
namespace Rime.BoundSessions.Whole
export Rime.Whole (Wired stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Stream fill of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n) (w : Wire (setting ρ W))

theorem code_mv (z : Ora (signer ρ W)) : (code (wire h w)).code (mvOra h z) = (code w).code z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem sized_mv (x : Point (setting ρ W)) : Encoding.Sized (mvPt h x) ↔ Encoding.Sized x := by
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
theorem own_one (hρ : ρ ∈ allowed) (hw : Wired w) {z z' : Ora (signer ρ W)} (a : (code w).Own z) (b : (code w).Own z')
    (e : (code w).code z = (code w).code z') : z = z' := by
  exact (Whole.sound hρ w hw.1 hw.2.2).one a b e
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
theorem shown_mv (hρ : ρ ∈ allowed) (hw : Wired w) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (wire h w)) false y o = Whole.shown (code w) false y o := by
  show (code (wire h w)).fill _ ((code (wire h w)).reading _ ((code (wire h w)).sort y)) 0 = (code w).fill _ _ 0
  rw [sort_mv h hρ hw]
  funext i
  unfold Whole.Coding.fill
  rw [packing_mv, reading_mv]
  rfl
theorem face_shown (hρ : ρ ∈ allowed) (hw : Wired w) (o : (_root_.Rime.BoundSessions.Model.both (code w)).O) :
    (_root_.Rime.BoundSessions.Model.both (code (wire h w))).shown o = (_root_.Rime.BoundSessions.Model.both (code w)).shown o := by
  rcases o with p | y
  · rfl
  · exact congrArg (· <$> Wide.bytes (code w) (.o y)) (funext (shown_mv h hρ hw y))
theorem text_at (z : Ora (signer ρ W)) (hz : ∀ r, z ≠ .a r) : (_root_.Rime.BoundSessions.Model.both (code w)).text z =
    .ask (.inr (.o ((code w).code z))) fun o : B (code w).L => .ret ((code w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
theorem face_text (z : Ora (signer ρ W)) : (ren h z).via (_root_.Rime.BoundSessions.Model.both (code (wire h w))).text = (_root_.Rime.BoundSessions.Model.both (code w)).text z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show ((_root_.Rime.BoundSessions.Model.both (code (wire h w))).text (mvOra h z)).bind (fun a => .ret (backOra h z a)) = _
    rw [text_at z hz, text_at (mvOra h z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv h w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv h w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    exact bind_pure ((_root_.Rime.BoundSessions.Model.both (code w)).text (.a r))
end Rime.BoundSessions.Model.Moves
