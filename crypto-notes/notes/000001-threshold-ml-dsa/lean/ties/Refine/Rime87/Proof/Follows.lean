import Refine.Rime87.Proof.Unique
/-! # The front answers as the layers of the model's own games -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
open Classical Function Aeneas Aeneas.Std Rust Rime.Mldsa87.Encoding
open Common hiding fixed
omit [Form] in
theorem decode_only {α : Type} {P : α → Prop} {y} (h : P y) (one : ∀ z, P z → z = y) : decode P = some y := by
  unfold decode; rw [dif_pos ⟨y, h⟩]; exact congrArg some (one _ (Exists.choose_spec ⟨y, h⟩))
omit [Form] in
theorem update_pair {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq (α × β)] (f : α → β → γ) (a b v) :
    (fun x : α × β => update f a (update (f a) b v) x.1 x.2) = update (fun x : α × β => f x.1 x.2) (a, b) v := by
  funext ⟨a', b'⟩
  by_cases h : a' = a
  · subst h
    by_cases h : b' = b
    · subst h; simp
    · simp [h]
  · simp [h]
theorem follows : Follows := fun φ ρ hρ κ vk m b s => by
  refine ⟨fun S y d sg hy => ?_, fun want hw => ?_⟩
  · have e : decode (ReadsSign (φ := φ) (κ := κ) (handle b) S (bytes b.val)) = some y := decode_only hy fun _ a => sign_unique a hy
    refine ⟨fun f => ?_, fun f => ?_⟩
    · simp only [front, d, sg, Option.bind_some, e]
      refine congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret ?_)
      cases r with
      | none => rfl
      | some z => simp only [shown, f, Front.hold, Option.map_some, Option.elim_some, update_pair]; rfl
    · simp only [front, d, sg, Option.bind_some, e]
      refine congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret ?_)
      cases r with
      | none => rfl
      | some z => show some (shown _ _) = some _; simp only [shown, f]; rfl
  · have one (w : Fin ρ.K → Bool) (a : bytes b.val = (handle b).bytes ++ flagBytes w) : w = want :=
      (unique φ ρ hρ κ []).2.2.2.2 (List.append_cancel_left (a.symm.trans hw))
    refine congrArg Prog.ret (Prod.ext ?_ ?_)
    · show Option.bind (s.held m (handle b)) _ = Option.map _ (Option.bind (s.held m (handle b)) _)
      cases s.held m (handle b) with
      | none => rfl
      | some z =>
        simp only [Option.bind_some]
        by_cases c : (Finset.univ.filter (want ·)).card ≤ 4
        · rw [decode_only (y := want) ⟨hw, c⟩ fun w a => one w a.1]; erw [if_pos c]; rfl
        · erw [if_neg c]; rw [decode, dif_neg fun ⟨w, a, a'⟩ => c (one w a ▸ a')]; rfl
    · exact update_pair s.held m (handle b) none
end Rime.Mldsa87.MaskedForm.Tie
