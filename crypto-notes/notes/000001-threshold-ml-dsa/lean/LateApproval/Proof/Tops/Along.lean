import LateApproval.Proof.Gate
import Common.MLDSA

/-! # Two programs with the same draws and calls, and related results -/
noncomputable section
namespace LateApproval
open Common Function Classical
variable {Q Q' α β γ δ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The programs draw and call alike, and their results on each path meet `T`. -/
inductive Along (T : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} (h : T a b) : Along T (.ret a) (.ret b)
  | draw {ι : Type} (l : PMF ι) {k k'} (h : ∀ x, Along T (k x) (k' x)) : Along T (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} (h : ∀ r, Along T (k r) (k' r)) : Along T (.ask x k) (.ask x k')

namespace Along
theorem bind {T : α → β → Prop} {S : γ → δ → Prop} {c : Prog Q R α} {c' : Prog Q R β} (h : Along T c c') {f : α → Prog Q R γ} {f' : β → Prog Q R δ}
    (hf : ∀ a b, T a b → Along S (f a) (f' b)) : Along S (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
/-- A program beside its image under a map. -/
theorem image {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (f : α → β) : Along (fun a b => P a ∧ b = f a) c (f <$> c) := by
  induction c with
  | ret a => exact .ret ⟨h, rfl⟩
  | draw l k ih => exact .draw l fun x => ih x (h x)
  | ask x k ih => exact .ask x fun r => ih r (h r)
theorem self {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) : Along (fun a b => P a ∧ b = a) c c := by
  simpa using image h id
theorem same {S : γ → δ → Prop} (c : Prog Q R α) {f : α → Prog Q R γ} {f' : α → Prog Q R δ} (hf : ∀ a, Along S (f a) (f' a)) :
    Along S (c >>= f) (c >>= f') :=
  (self (Ends.any (P := fun _ => True) c fun _ => trivial)).bind fun _ _ e => e.2 ▸ hf _
theorem serve {T : α → β → Prop} {c : Prog Q R α} {c' : Prog Q R β} (h : Along T c c') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Along (fun r r' => T r.1 r'.1 ∧ r'.2 = r.2) (c.serve g s) (c'.serve g s) := by
  induction h generalizing s with
  | ret h => exact .ret ⟨h, rfl⟩
  | draw l _ ih => exact .draw l fun x => ih x s
  | ask x _ ih => exact same (g x s) fun r => ih r.1 r.2
theorem aside {Z : Type} {V : Z → Type} {T : α → β → Prop} (ν : (z : Z) → PMF (V z)) {c : Prog (Q ⊕ Z) (Two R V) α} {c' : Prog (Q ⊕ Z) (Two R V) β}
    (h : Along T c c') : Along T (Common.aside ν c) (Common.aside ν c') := (h.serve _ _).bind fun _ _ e => .ret e.1
/-- A result that implies the other on each path has no larger chance. -/
theorem envPr (E : Env Q R) {c c' : Prog Q R Prop} (h : Along (· → ·) c c') : E.Pr c ≤ E.Pr c' := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [E.law_true, E.law_true]
  refine mean_mono _ fun s hs => ?_
  clear hs
  induction h generalizing s with
  | @ret a b h =>
    show mean (.pure _) _ ≤ mean (.pure _) _
    rw [mean_pure, mean_pure]
    by_cases e : a
    · rw [ind_pos e, ind_pos (h e)]
    · rw [ind_neg e]; exact zero_le
  | draw l _ ih => exact (mean_bind ..).trans_le ((mean_mono _ fun x _ => ih x s).trans_eq (mean_bind ..).symm)
  | ask x _ ih => exact (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans_eq (mean_bind ..).symm)
theorem pr {c c' : P Prop} (h : Along (· → ·) c c') : Pr c ≤ Pr c' := by
  rw [← World.rom_pr, ← World.rom_pr]; exact envPr _ h
/-- The last test of a game. -/
theorem last (c : Prog Q R Prop) {K E E' : Prop} (h : E' → E) :
    Along (· → ·) (c >>= fun b => pure (b ∧ K ∧ ¬ E)) (c >>= fun b => pure (b ∧ K ∧ ¬ E')) :=
  same c fun _ => .ret fun x => ⟨x.1, x.2.1, fun e => x.2.2 (h e)⟩
end Along

end LateApproval
