import Graupel.Adaptive.Keygen.Proof.Plays.Engine
/-! # The split by the least uploader that never falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names honest lead)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first)
open scoped ENNReal
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

variable (loads c) in
/-- The chance that the forgery f wins on the last state a and the table t. -/
def verdict (f : Forgery types) (a : Real T N D F) (t : Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) ((host T N loads D F c).last f a : Code Prop) t) fun r => ind r.1
/-- With fewer than T fallen parties, the least party that has not fallen is an uploader. -/
theorem lead_mem (room : T ≤ N) (most : N ≤ 128) {C : Finset Party} (few : #C < T) : lead N C ∈ honest N C ∧ (lead N C).val < T :=
  Keygen.Whole.Mirror.lead_mem ⟨room, most, few⟩
theorem le_cells (room : T ≤ N) (most : N ≤ 128) {C : Finset Party} (few : #C < T) (x : ℝ≥0∞) :
    x ≤ ∑ h : Party with h.val < T, ind (#C < T ∧ lead N C = h) * x :=
  le_trans (by rw [ind_pos ⟨few, rfl⟩, one_mul]) (single_le_sum (f := fun h : Party => ind (#C < T ∧ lead N C = h) * x)
    (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ _, (lead_mem room most few).2⟩))
/-- In the cell of h, tied states give the same verdict on the forgery that the layer keeps. -/
theorem cell_le (fit : Fit T N h) {a : Real T N D F} {k b} (e : h ∈ fallen T N F a.2.2.1 ∨ Tied T N h D F a k b) (f t) :
    ind (#(fallen T N F a.2.2.1) < T ∧ lead N (fallen T N F a.2.2.1) = h) * verdict loads c f a t ≤
      mean (lawWith (ro dist) ((solo T N h F c).last (kept N h k.fallen f) b : Code Prop) t) fun r => ind r.1 := by
  by_cases m : #(fallen T N F a.2.2.1) < T ∧ lead N (fallen T N F a.2.2.1) = h
  swap
  · rw [ind_neg m, zero_mul]; exact zero_le
  have tied := e.resolve_left (mem_honest.1 (m.2 ▸ (lead_mem fit.1 fit.2.1 m.1).1)).2
  rw [ind_pos m, one_mul, verdict, tied_last tied, kept, tied.fallen, if_pos m.2]
variable (A : Adversary T N loads D F c)
theorem forge_eq : .ofReal (forge T N loads D F c A) = mean (Real.law T N D F) fun a =>
    mean (lawWith (under (ro dist) (ideally T N loads D F c)) (A ()) ((false, a), fun _ => none)) fun r =>
      verdict loads c r.1 r.2.1.2 r.2.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_host ..).trans (congrArg _ (funext fun a => ?_)))
  exact (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)
theorem chance_eq : .ofReal ((solo T N h F c).chance N (others N h) (guess T N h F loads D A)) =
    mean ((Desk.law h D).bind fun k => (Lone.law T N F).map (k, ·)) fun u =>
      mean (lawWith (under (ro dist) (both T N h loads D F c)) (A ()) (((false, u.1), false, u.2), fun _ => none)) fun r =>
        mean (lawWith (ro dist) ((solo T N h F c).last (kept N h r.2.1.1.2.fallen r.1) r.2.1.2.2 : Code Prop) r.2.2) fun r => ind r.1 := by
  rw [Keygen.Whole.Host.chance, Env.ofReal_pr, Env.law_true, mean_bind]
  simp only [mean_map]
  refine (mean_pure ..).trans ((mean_solo ..).trans (Eq.trans (congrArg _ (funext fun b => ?_)) (mean_comm ..)))
  refine (mean_lawWith_seq ..).trans ((mean_bind ..).trans (congrArg _ (funext fun k => ?_)))
  have e := serve_serve_pair (guessing T N h F loads D) ((solo T N h F c).ideal N (others N h)) (A ()) (false, k) (false, b)
  refine (congrArg (fun p => mean (lawWith (ro dist) p _) _) ((serve_map ..).trans (congrArg _ e))).trans ?_
  exact (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
omit A in
theorem fallen_start {a : Real T N D F} (ha : a ∈ (Real.law T N D F).support) : fallen T N F a.2.2.1 = ∅ := by
  obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  rw [(PMF.mem_support_pure_iff ..).1 ha]
  exact fallen_first
variable (h) in
/-- The chance of a win in the cell of h, from the first state a. -/
def cell (a : Real T N D F) : ℝ≥0∞ :=
  mean (lawWith (under (ro dist) (ideally T N loads D F c)) (A ()) ((false, a), fun _ => none)) fun r =>
    ind (#(fallen T N F r.2.1.2.2.2.1) < T ∧ lead N (fallen T N F r.2.1.2.2.2.1) = h) * verdict loads c r.1 r.2.1.2 r.2.2
theorem forge_le (room : T ≤ N) (most : N ≤ 128) (pos : 1 ≤ T) :
    .ofReal (forge T N loads D F c A) ≤ ∑ h : Party with h.val < T, mean (Real.law T N D F) (cell h A) := by
  rw [forge_eq, ← mean_sum]
  refine mean_mono _ fun a ha => le_trans (mean_mono _ fun r hr => le_cells room most ?_ _) (mean_sum ..).le
  refine lawWith_inv (Inv := fun u : (Bool × Real T N D F) × Answers => #(fallen T N F u.1.2.2.2.1) < T)
    (fun x u few r hr => (ideally_moves x u r hr).2 few) _ ?_ r hr
  exact (congrArg card (fallen_start ha)).trans_lt pos
omit A in
theorem part_le_one (x : Prop) (f) (a : Real T N D F) (t) : ind x * verdict loads c f a t ≤ 1 :=
  mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)
theorem cell_run (fit : Fit T N h) (keeps : ∀ x, Keeps T N h loads D F c x) {a k b} (tied : Tied T N h D F a k b)
    (waits : ∀ j, a.2.1.round j = 21) : cell h A a ≤
      mean (lawWith (under (ro dist) (both T N h loads D F c)) (A ()) (((false, k), false, b), fun _ => none)) fun r =>
        mean (lawWith (ro dist) ((solo T N h F c).last (kept N h r.2.1.1.2.fallen r.1) r.2.1.2.2 : Code Prop) r.2.2) fun r => ind r.1 := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : (Bool × Real T N D F) × Answers => h ∈ fallen T N F u.1.2.2.2.1)
    (Rel := Linked h) (fun x u lost r hr => (ideally_moves x u r hr).1 lost) (linked_step fit keeps) (A ())
    (s := ((false, a), fun _ => none)) (t := (((false, k), false, b), fun _ => none)) ⟨rfl, rfl, rfl, tied, fun _ => waits⟩
  refine (run _ _ (fun _ => part_le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨n, a⟩, t⟩ ⟨f', ⟨⟨n₁, k⟩, n₂, b⟩, t'⟩ (e | ⟨e, e', -, -, tied, -⟩)
  · exact (mul_eq_zero_of_left (ind_neg fun m => (mem_honest.1 (m.2 ▸ (lead_mem fit.1 fit.2.1 m.1).1)).2 e) _).le.trans zero_le
  · dsimp only at e e' tied ⊢
    subst e e'
    exact cell_le fit (.inr tied) f t
theorem cell_bound (fit : Fit T N h) (keeps : ∀ x, Keeps T N h loads D F c x) : mean (Real.law T N D F) (cell h A) ≤
    .ofReal ((solo T N h F c).chance N (others N h) (guess T N h F loads D A)) := by
  rw [chance_eq]
  exact (tied_start (h := h) _ _ (fun _ => mean_le_one _ fun _ => part_le_one ..) fun a u e =>
    cell_run A fit keeps e.1 e.2).trans_eq (by rw [one_mul, add_zero])
omit A in
theorem splits_of (others : Others) (own : Own) : Splits := fun T N loads D E F c A room most pos => by
  have nonneg (h : Party) : 0 ≤ (solo T N h F c).chance N (Keygen.others N h) (guess T N h F loads D A) := Env.pr_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => nonneg h), ENNReal.ofReal_sum_of_nonneg fun h _ => nonneg h]
  refine (forge_le A room most pos).trans (sum_le_sum fun h hh => ?_)
  have fit : Fit T N h := ⟨room, most, (mem_filter.1 hh).2⟩
  exact cell_bound A fit (keeps others own fit)
end Graupel.Adaptive.Keygen.Plays
