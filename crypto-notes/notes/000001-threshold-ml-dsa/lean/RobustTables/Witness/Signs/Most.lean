import RobustTables.Witness.Rows.SilentEnds
import RobustTables.Witness.Rows.CountsCost
import Common.Tools.Mean

/-! # The largest mean over all answers

The mean of a function of the result, where each call gets its worst answer. It bounds the mean under each host. -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Function Classical Silent Counts
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The mean of `f` over the draws of the program, under the worst answers. -/
def most : Prog Q R α → (α → ℝ≥0∞) → ℝ≥0∞
  | .ret a, f => f a
  | .draw l k, f => mean l fun b => most (k b) f
  | .ask _ k, f => ⨆ r, most (k r) f

/-- The bound of a sequence is the bound of the first part on the bounds of the rest. -/
theorem most_bind (c : Prog Q R α) (g : α → Prog Q R β) (f : β → ℝ≥0∞) : most (c >>= g) f = most c fun a => most (g a) f := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (mean l) (funext ih)
  | ask x k ih => exact congrArg iSup (funext ih)
/-- A map on the result moves into the function. -/
theorem most_map (c : Prog Q R α) (g : α → β) (f : β → ℝ≥0∞) : most (g <$> c) f = most c fun a => f (g a) := most_bind c _ f
/-- For one draw the bound is the mean. -/
theorem most_sample (l : PMF α) (f : α → ℝ≥0∞) : most (sample l : Prog Q R α) f = mean l f := rfl
/-- A bound at all ends carries over. -/
theorem most_mono {c : Prog Q R α} {f g : α → ℝ≥0∞} (h : Holds free (fun a => f a ≤ g a) c) : most c f ≤ most c g := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact mean_mono l fun b hb => ih b (h b hb)
  | ask x k ih => exact iSup_mono fun r => ih r (h r trivial)
/-- A number that bounds the function at all ends bounds the mean. -/
theorem most_le {c : Prog Q R α} {f : α → ℝ≥0∞} {v : ℝ≥0∞} (h : Holds free (fun a => f a ≤ v) c) : most c f ≤ v := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact mean_le l fun b hb => ih b (h b hb)
  | ask x k ih => exact iSup_le fun r => ih r (h r trivial)
/-- A step whose result does not matter. -/
theorem most_seq {c : Prog Q R α} {g : α → Prog Q R β} {f : β → ℝ≥0∞} {v : ℝ≥0∞} (h : ∀ a, most (g a) f ≤ v) : most (c >>= g) f ≤ v := by
  rw [most_bind]; exact most_le (Holds.any c h)
/-- A step with a bound on the mean of the rest. -/
theorem most_step {c : Prog Q R α} {g : α → Prog Q R β} {f : β → ℝ≥0∞} {u : α → ℝ≥0∞} {v : ℝ≥0∞} (hc : most c u ≤ v) (h : ∀ a, most (g a) f ≤ u a) :
    most (c >>= g) f ≤ v := by
  rw [most_bind]; exact (most_mono (Holds.any c h)).trans hc
/-- A host does not raise the bound on a function of the result. -/
theorem most_served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prog Q R α) (f : α → ℝ≥0∞) (s : σ) : most (c.serve h s) (fun r => f r.1) ≤ most c f := by
  induction c generalizing s with
  | ret a => exact le_rfl
  | draw l k ih => exact mean_mono l fun b _ => ih b s
  | ask x k ih => exact most_seq fun r => (ih r.1 r.2).trans (le_iSup (fun r => most (k r) f) r.1)
/-- Neither does a host with no state. -/
theorem most_via (h : (x : Q) → Prog Q' R' (R x)) (c : Prog Q R α) (f : α → ℝ≥0∞) : most (c.via h) f ≤ most c f := by
  induction c with
  | ret a => exact le_rfl
  | draw l k ih => exact mean_mono l fun b _ => ih b
  | ask x k ih => exact most_seq fun r => (ih r).trans (le_iSup (fun r => most (k r) f) r)
/-- Neither do private random oracles. -/
theorem most_aside {V : Q' → Type} (ν : (z : Q') → PMF (V z)) (c : Prog (Q ⊕ Q') (Two R V) α) (f : α → ℝ≥0∞) : most (aside ν c) f ≤ most c f := by
  rw [aside, most_map]; exact most_served _ c f _
/-- The mean under fixed functions lies under the bound. -/
theorem mean_fixed (g : (x : Q) → R x) (c : Prog Q R α) (f : α → ℝ≥0∞) : mean (fixed g c) f ≤ most c f := by
  induction c with
  | ret a => exact (mean_pure a f).le
  | draw l k ih => exact (mean_bind ..).trans_le (mean_mono l fun b _ => ih b)
  | ask x k ih => exact (ih _).trans (le_iSup (fun r => most (k r) f) _)
/-- A potential on the state of the host does not grow in the mean, if all calls of the program have the weight zero and such calls do not raise it. -/
theorem most_potential {w : Q → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {φ : σ → ℝ≥0∞} (hh : ∀ x s, w x = 0 → most (h x s) (fun r => φ r.2) ≤ φ s)
    {c : Prog Q R α} (hc : Takes w c 0) (s : σ) : most (c.serve h s) (fun r => φ r.2) ≤ φ s := by
  induction c generalizing s with
  | ret a => exact le_rfl
  | draw l k ih => exact mean_le l fun b hb => ih b (hc b hb) s
  | ask x k ih => exact most_step (hh x s (Nat.le_zero.1 hc.1)) fun r => ih r.1 (by simpa using hc.2 r.1) r.2
/-- With the weight zero on all calls, each program costs nothing. -/
theorem takes_zero (c : Prog Q R α) : Takes (fun _ => 0) c 0 := by
  induction c with
  | ret a => exact Cost.pure trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩

/-! ## More rules for all ends -/
variable {ok ok' : (x : Q) → R x → Prop} {P : α → Prop}
/-- Properties of all ends hold together. -/
theorem holds_all {ι : Type} {T : ι → α → Prop} {c : Prog Q R α} (h : ∀ i, Holds ok (T i) c) : Holds ok (fun a => ∀ i, T i a) c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b fun i => h i b hb
  | ask x k ih => exact fun r hr => ih r fun i => h i r hr
/-- Two properties of all ends hold together. -/
theorem holds_and {T : α → Prop} {c : Prog Q R α} (h : Holds ok P c) (h' : Holds ok T c) : Holds ok (fun a => P a ∧ T a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact fun r hr => ih r (h r hr) (h' r hr)
/-- A stronger rule on the answers keeps a property of all ends. -/
theorem holds_under {c : Prog Q R α} (h : Holds ok P c) (i : ∀ x r, ok' x r → ok x r) : Holds ok' P c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r hr => ih r (h r (i x r hr))
/-- A loop whose steps each have one value has one value. -/
theorem holds_each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (h : ∀ i, Holds ok (· = v i) (f i)) : Holds ok (· = v) (each n f) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    refine (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun u hu => Holds.pure ?_
    rw [ha, hu]; exact Fin.cons_self_tail v
/-- A property of the state of the host that each call keeps. -/
theorem holds_kept {I : σ → Prop} {ok' : (x : Q') → R' x → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → Holds ok' (fun r => I r.2) (h x s))
    (c : Prog Q R α) {s : σ} (i : I s) : Holds ok' (fun r => I r.2) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact (hh x s i).bind fun r hr => ih r.1 hr
/-- The calls of the second family are answered by `g`. -/
def By {V : Q' → Type} (g : (z : Q') → V z) : (x : Q ⊕ Q') → Two R V x → Prop | .inl _, _ => True | .inr z, v => v = g z
/-- Private random oracles act on each path as a function with values in the supports. -/
theorem holds_aside {V : Q' → Type} (ν : (z : Q') → PMF (V z)) {c : Prog (Q ⊕ Q') (Two R V) α}
    (h : ∀ g : (z : Q') → V z, (∀ z, g z ∈ (ν z).support) → Holds (By g) P c) : Holds free P (aside ν c) := by
  suffices s : ∀ T : (z : Q') → Option (V z), (∀ z v, T z = some v → v ∈ (ν z).support) →
      (∀ g : (z : Q') → V z, (∀ z, g z ∈ (ν z).support) → (∀ z v, T z = some v → g z = v) → Holds (By g) P c) →
      Holds free (fun r => P r.1) (c.serve (keeps ν) T) from Holds.map (s _ nofun fun g hg _ => h g hg)
  clear h
  induction c with
  | ret a =>
    intro T hT h
    refine h (fun z => (T z).getD (ν z).support_nonempty.some) (fun z => ?_) fun z v e => by rw [e]; rfl
    cases e : T z
    exacts [(ν z).support_nonempty.some_mem, hT z _ e]
  | draw l k ih => exact fun T hT h b hb => ih b T hT fun g a e => h g a e b hb
  | ask x k ih =>
    intro T hT h
    rcases x with x | z
    · exact fun r _ => ih r T hT fun g a e => h g a e r trivial
    · show Holds free _ (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)
      rw [keeps]
      cases e : T z with
      | some v => exact ih v T hT fun g a b => h g a b v (b z v e).symm
      | none =>
        refine fun (v : V z) hv => ih v (update T z (some v)) (fun y u hu => ?_) fun g a b => h g a (fun y u hu => b y u ?_) v (b z v (by simp)).symm
        · by_cases c : y = z
          · subst c; rw [update_self] at hu; exact Option.some.inj hu ▸ hv
          · rw [update_of_ne c] at hu; exact hT y u hu
        · rwa [update_of_ne (show y ≠ z by rintro rfl; rw [e] at hu; cases hu)]

end RobustTables.Witness.Signs
