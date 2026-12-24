import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
/-! Independent attempts until the first success: what the failed attempts show, and the part of
the successful one that is independent of its key, can be drawn apart from the key. -/
open ENNReal
namespace Sylvanite.Leak
open Privacy Sylvanite.Comp
variable {α β κ : Type}

/-- `firstL` on independent attempts with law `q`. -/
noncomputable def firstP (q : PMF (Words × Option α)) : ℕ → PMF (Shown × Option α)
  | 0 => PMF.pure ((0, []), none)
  | n + 1 => q.bind fun
    | (l, some a) => PMF.pure ((1, l), some a)
    | (l, none) => (firstP q n).map fun r => ((r.1.1 + 1, l ++ r.1.2), r.2)

theorem eval_firstL_iid {Q T : Type} {R : Q → Type} (H : ∀ q, R q) (p : PMF T)
    (c : T → Comp Q R (Words × Option α)) (n : ℕ) :
    ((piPMF fun _ : Fin n => p).bind fun ts => (firstL c (List.ofFn ts)).eval H) =
      firstP (p.bind fun t => (c t).eval H) n := by
  induction n with
  | zero => exact PMF.bind_const ..
  | succ n ih =>
    rw [piPMF_fin_succ, PMF.bind_bind, firstP, PMF.bind_bind]
    congr 1; funext t
    simp only [PMF.bind_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, firstL,
      eval_bind]
    rw [PMF.bind_comm]
    congr 1; funext ⟨l, o⟩
    cases o with
    | none => simp only [eval_map, ← ih, PMF.map_bind]
    | some a => exact PMF.bind_const ..

/-- A success shows `(F a).1` more and returns `(F a).2`. -/
def more {γ : Type} (app : γ → Words → γ) (F : α → Words × β) (r : γ × Option α) : γ × Option β :=
  r.2.elim (r.1, none) fun a => (app r.1 (F a).1, some (F a).2)

abbrev moreW (F : α → Words × β) := more (fun l w => l ++ w) F
abbrev moreS (F : α → Words × β) := more (fun (s : Shown) w => (s.1, s.2 ++ w)) F

theorem firstP_more (q : PMF (Words × Option α)) (F : α → Words × β) (n : ℕ) :
    firstP (q.map (moreW F)) n = (firstP q n).map (moreS F) := by
  induction n with
  | zero => exact (PMF.pure_map (moreS F) ((0, []), none)).symm
  | succ n ih =>
    rw [firstP, firstP, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨l, o⟩
    cases o with
    | some a => exact (PMF.pure_map (moreS F) ((1, l), some a)).symm
    | none =>
      show (firstP _ n).map _ = _
      rw [ih, PMF.map_comp, PMF.map_comp]
      congr 1; funext ⟨s, o⟩
      cases o <;> simp [more]

variable (q : PMF (Words × Option α))

/-- The mean of `h` over successes, with failures counted as 0. -/
noncomputable abbrev onOk {γ : Type} (p : PMF (γ × Option α)) (h : γ → α → ℝ≥0∞) : ℝ≥0∞ :=
  Ex p fun x => x.2.elim 0 (h x.1)

/-- The probability that one attempt fails. -/
noncomputable def failP : ℝ≥0∞ := Ex q fun x => x.2.elim 1 fun _ => 0

theorem onOk_succ (n) (G : Shown → α → ℝ≥0∞) : onOk (firstP q (n + 1)) G =
    Ex q fun x => x.2.elim (onOk (firstP q n) fun s => G (s.1 + 1, x.1 ++ s.2)) (G (1, x.1)) := by
  rw [onOk, firstP, ex_bind]
  congr 1; funext ⟨l, o⟩
  cases o with
  | some a => exact ex_pure ..
  | none => exact ex_map ..

theorem ex_split (f : Words → ℝ≥0∞) (h : Words → α → ℝ≥0∞) :
    (Ex q fun x => x.2.elim (f x.1) (h x.1)) = (Ex q fun x => x.2.elim (f x.1) fun _ => 0) + onOk q h := by
  rw [← ex_add]; congr 1; funext ⟨l, o⟩; cases o <;> simp

theorem ex_fail_const (c : ℝ≥0∞) : (Ex q fun x => x.2.elim c fun _ => 0) = failP q * c := by
  rw [failP, ← ex_mul_const]; congr 1; funext ⟨l, o⟩; cases o <;> simp

theorem onOk_firstP (h : α → ℝ≥0∞) (n) : onOk (firstP q n) (fun _ => h) =
    (∑ j ∈ Finset.range n, failP q ^ j) * onOk q fun _ => h := by
  induction n with
  | zero => simp [firstP, ex_pure]
  | succ n ih =>
    rw [onOk_succ, ih]
    refine (ex_split q (fun _ => _) fun _ => h).trans ?_
    rw [ex_fail_const, Finset.sum_range_succ', add_mul, pow_zero, one_mul, ← mul_assoc,
      Finset.mul_sum]
    simp only [pow_succ']

theorem failP_firstP (n) : (Ex (firstP q n) fun x => x.2.elim 1 fun _ => 0) = failP q ^ n := by
  induction n with
  | zero => simp [firstP, ex_pure]
  | succ n ih =>
    rw [pow_succ', ← ex_fail_const, firstP, ex_bind, ← ih]
    congr 1; funext ⟨l, o⟩
    cases o with
    | some a => exact ex_pure ..
    | none => exact ex_map ..

theorem ok_add_fail {γ} (p : PMF (γ × Option α)) :
    onOk p (fun _ _ => 1) + (Ex p fun x => x.2.elim 1 fun _ => 0) = 1 := by
  rw [← ex_add]
  exact (ex_congr p fun ⟨l, o⟩ _ => by cases o <;> simp).trans (ex_const p 1)

theorem onOk_comm {γ δ} (p : PMF (γ × Option α)) (p' : PMF (δ × Option β))
    (G : γ → α → δ → β → ℝ≥0∞) : onOk p (fun s a => onOk p' (G s a)) =
      onOk p' fun s' b => onOk p fun s a => G s a s' b := by
  have e : ∀ {γ δ α β : Type} (p : PMF (γ × Option α)) (p' : PMF (δ × Option β))
      (G : γ → α → δ → β → ℝ≥0∞), onOk p (fun s a => onOk p' (G s a)) =
      Ex p fun x => Ex p' fun y => x.2.elim 0 fun a => y.2.elim 0 (G x.1 a y.1) := by
    intro _ _ _ _ p p' G
    refine ex_congr _ fun ⟨l, o⟩ _ => ?_
    cases o
    · exact (ex_const ..).symm
    · rfl
  rw [e, e, ex_comm_kg]
  congr 1; funext ⟨_, o⟩; congr 1; funext ⟨_, o'⟩
  cases o <;> cases o' <;> rfl

variable (q : PMF (Words × Option (κ × Words)))

/-- A success shows nothing yet, and the two parts of its result are independent. -/
structure Apart : Prop where
  quiet : ∀ x ∈ q.support, x.2.isSome → x.1 = []
  indep : ∀ g : κ → Words → ℝ≥0∞, onOk q (fun _ a => onOk q fun _ b => g b.1 a.2) =
    onOk q (fun _ _ => 1) * onOk q fun _ b => g b.1 b.2

variable {q}

theorem Apart.swap (h : Apart q) (n) (G : Shown → κ → Words → ℝ≥0∞) :
    onOk (firstP q n) (fun s a => onOk q fun _ b => G s b.1 a.2) =
      onOk q (fun _ _ => 1) * onOk (firstP q n) fun s b => G s b.1 b.2 := by
  have quiet (F : Shown → κ × Words → ℝ≥0∞) :
      onOk q (fun l => F (1, l)) = onOk q fun _ => F (1, []) :=
    ex_congr _ fun ⟨l, o⟩ hx => by
      cases o
      · rfl
      · obtain rfl : l = [] := h.quiet _ hx rfl
        rfl
  induction n generalizing G with
  | zero => simp [firstP, ex_pure]
  | succ n ih =>
    rw [onOk_succ, onOk_succ]
    refine (ex_split q (fun l => onOk (firstP q n) fun s a => onOk q fun _ b =>
      G (s.1 + 1, l ++ s.2) b.1 a.2) fun l a => onOk q fun _ b => G (1, l) b.1 a.2).trans ?_
    refine Eq.trans ?_ (congrArg _ (ex_split q (fun l => onOk (firstP q n) fun s b =>
      G (s.1 + 1, l ++ s.2) b.1 b.2) fun l b => G (1, l) b.1 b.2).symm)
    rw [quiet fun s a => onOk q fun _ b => G s b.1 a.2, quiet fun s b => G s b.1 b.2, h.indep,
      mul_add]
    congr 1
    rw [mul_comm, ← ex_mul_const]
    refine ex_congr _ fun ⟨l, o⟩ _ => ?_
    cases o
    · exact (ih fun s => G (s.1 + 1, l ++ s.2)).trans (mul_comm ..)
    · simp

/-- **Own attempts.** A key from one series and the rest from another give the law of one series, times the
chance that the other succeeds. -/
theorem Apart.mix (h : Apart q) (n) (G : Shown → κ → Words → ℝ≥0∞) :
    onOk (firstP q n) (fun _ b => onOk (firstP q n) fun s a => G s b.1 a.2) =
      (1 - failP q ^ n) * onOk (firstP q n) fun s b => G s b.1 b.2 := by
  have e : 1 - failP q ^ n = onOk (firstP q n) fun _ _ => 1 := by
    have := ok_add_fail (firstP q n)
    rw [failP_firstP] at this
    exact (ENNReal.eq_sub_of_add_eq' one_ne_top this).symm
  rw [e, onOk_firstP, onOk_firstP q fun _ => 1, onOk_comm, h.swap, mul_assoc]

end Sylvanite.Leak
