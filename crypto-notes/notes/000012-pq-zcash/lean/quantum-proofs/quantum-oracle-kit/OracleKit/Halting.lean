import OracleKit.Views
import OracleKit.Atomic
import OracleKit.Classical
/-! S2, the halting rule. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]


omit [Inhabited M] [Inhabited C] in
theorem Halts.le {bad : C → Prop} {P P' : Prog X Y M C n T} (h : Halts bad P P') (H H' : X → Y)
    (E : Cfg X Y M C n T → St Y M n T → Prop) (c : Cfg X Y M C n T) :
    P.sum (fun _ _ => 0) (fun c => wt (E c) (c.ψ H H')) c
      ≤ P'.sum (fun _ _ => 0) (fun c => wt (fun w => E c w ∨ bad c.lab) (c.ψ H H')) c ∧
    P'.sum (fun _ _ => 0) (fun c => wt (fun w => E c w ∧ ¬ bad c.lab) (c.ψ H H')) c
      ≤ P.sum (fun _ _ => 0) (fun c => wt (E c) (c.ψ H H')) c := by
  have m : ∀ {E E' : St Y M n T → Prop} (v), (∀ w, E w → E' w) → wt E v ≤ wt E' v := fun v k => by
    simp only [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_mono fun w _ => k w) 2
  induction h generalizing c with
  | stop => exact ⟨m _ fun _ => Or.inl, m _ fun _ => And.left⟩
  | halt P b =>
    refine ⟨(Prog.sum_mono (fun _ _ => le_rfl) (fun c => ?_) _ _).trans ((P.mass_from H H' c).trans_le ?_), ?_⟩
    · rw [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2
    · simp [Prog.sum, Cfg.next, wt, b, nm_sq, Op.kraus]
    · simpa [Prog.sum, Cfg.next, wt, b] using Prog.sum_nonneg (fun _ _ => le_rfl) (fun _ => wt_nonneg _ _) P c
  | step o _ ih => exact ⟨add_le_add le_rfl (sum_le_sum fun e _ => (ih e _).1), add_le_add le_rfl (sum_le_sum fun e _ => (ih e _).2)⟩

omit [Inhabited M] [Inhabited C] in
theorem Halts.nodes {bad : C → Prop} {P P' : Prog X Y M C n T} (h : Halts bad P P')
    {f : Cfg X Y M C n T → Op X Y M C n T → ℝ} (f0 : ∀ c o, 0 ≤ f c o) (z : ∀ c l, f c (.note l) = 0) (c : Cfg X Y M C n T) :
    P'.sum f (fun _ => 0) c ≤ P.sum f (fun _ => 0) c := by
  induction h generalizing c with
  | stop => exact le_rfl
  | halt P b => simpa [Prog.sum, z] using Prog.sum_nonneg f0 (fun _ => le_rfl) P c
  | step o _ ih => exact add_le_add le_rfl (sum_le_sum fun e _ => ih e _)
omit [Inhabited M] [Inhabited C] in
theorem Halts.all {bad : C → Prop} {P P' : Prog X Y M C n T} (h : Halts bad P P')
    {q : Cfg X Y M C n T → Op X Y M C n T → Prop} (R : Cfg X Y M C n T → Prop) (keep : ∀ c o e, q c o → R (c.next o e))
    (z : ∀ c l, R c → q c (.note l)) (c : Cfg X Y M C n T) : P.All q c → R c → P'.All q c := by
  induction h generalizing c with
  | stop => exact fun a _ => a
  | halt P b => exact fun _ r => ⟨z c _ r, fun _ => trivial⟩
  | step o _ ih => exact fun a _ => ⟨a.1, fun e => ih e _ (a.2 e) (keep c o e a.1)⟩

/-- Halting lowers α and β and keeps the conditions of K3. -/
theorem halts_lower {bad : C → Prop} {P₀ P' : Prog X Y M C n T} (h : Halts bad P₀ P') {D N : ℕ} {p : ℝ} (p0 : 0 ≤ p) :
    P'.alpha ≤ P₀.alpha ∧ (∀ r, P'.beta r ≤ P₀.beta r) ∧ (P₀.Legal → P'.Legal) ∧ (P₀.Depth D → P'.Depth D) ∧
    (P₀.Closes N → P'.Closes N) ∧ (P₀.Coined p → P'.Coined p) :=
  have t : ∀ {q : Cfg X Y M C n T → Op X Y M C n T → Prop}, (∀ c l, q c (.note l)) → P₀.All q .start → P'.All q .start :=
    fun z a => h.all (fun _ => True) (fun _ _ _ _ => trivial) (fun c l _ => z c l) _ a trivial
  ⟨expect_le_expect fun H _ => expect_le_expect fun H' _ => h.nodes (fun _ _ => wt_nonneg _ _) (fun _ _ => by simp [wt, Op.Hits]) _,
    fun r => expect_le_expect fun H' _ => h.nodes
      (fun c o => by split; split_ifs; exacts [compressed_nonneg _ _, le_rfl, le_rfl]) (fun _ _ => rfl) _,
    t fun _ _ => ⟨nofun, nofun⟩, t fun _ _ => False.elim, t fun _ _ => nofun,
    fun a => h.all (·.coined ≤ p) (fun _ _ e q => q e) (fun _ _ r _ => r) _ a p0⟩

theorem prR_not (P : Prog X Y M C n T) (E : C → St Y M n T → (X → Y) → Prop) :
    (P.prR fun l w H => ¬ E l w H) = 1 - P.prR E := by
  rw [eq_sub_iff_add_eq, ← Fintype.expect_const (ι := X → Y) (1 : ℝ)]
  simp only [Prog.prR, ← expect_add_distrib]
  refine expect_congr rfl fun H _ => (expect_congr rfl fun H' _ => ?_).trans (Fintype.expect_const _)
  rw [← P.pr_true H H']
  simp only [Prog.pr, Prog.leaves, ← Prog.sum_add, add_zero]
  congr 1; funext c
  simp only [wt, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases k : E c.lab w (merge c.cl H' H) <;> simp [k]
theorem Halts.prR {bad : C → Prop} {P₀ P' : Prog X Y M C n T} (h : Halts bad P₀ P') (E : C → St Y M n T → (X → Y) → Prop) :
    (P'.prR fun l w H => E l w H ∧ ¬ bad l) ≤ P₀.prR E :=
  expect_le_expect fun H _ => expect_le_expect fun H' _ => (h.le H H' (fun c w => E c.lab w (merge c.cl H' H)) _).2

/-- P is the run, which agrees with P' until it halts, and p₀ is the law of any ideal run that covers world R of P' outside bad. -/
theorem halting_ideal {bad : C → Prop} {P P' : Prog X Y M C n T} (h : Halts bad P P')
    (p₀ : (C → St Y M n T → (X → Y) → Prop) → ℝ) (cover : ∀ E, (P'.prR fun l w H => E l w H ∧ ¬ bad l) ≤ p₀ E)
    (compl : ∀ E, (p₀ fun l w H => ¬ E l w H) = 1 - p₀ E) {Δ : ℝ}
    (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) (E : C → St Y M n T → (X → Y) → Prop) :
    |P.prL E - p₀ E| ≤ Δ + P'.prR (fun l _ _ => bad l) ∧ √(P.prL E) ≤ Δ + √(p₀ E + P'.prR fun l _ _ => bad l) := by
  have up : ∀ E, P.prL E ≤ P'.prL fun l w H => E l w H ∨ bad l := fun E =>
    expect_le_expect fun H _ => (h.le H H (fun c w => E c.lab w H) _).1
  have dn : ∀ E, (P'.prR fun l w H => E l w H ∨ bad l) ≤ p₀ E + P'.prR fun l _ _ => bad l := fun E => by
    refine le_trans ?_ (add_le_add (cover E) le_rfl)
    simp only [Prog.prR, ← expect_add_distrib]
    refine expect_le_expect fun H _ => expect_le_expect fun H' _ => ?_
    rw [Prog.leaves, Prog.leaves, Prog.leaves, ← Prog.sum_add]
    refine Prog.sum_mono (fun _ _ => by simp) (fun c => ?_) _ _
    by_cases b : bad c.lab <;> simp [wt, b]
  have nL : (P.prL fun l w H => ¬ E l w H) = 1 - P.prL E := by
    simp only [Prog.prL, pr_not, expect_sub_distrib, Fintype.expect_const]
  have a := fun E : C → St Y M n T → (X → Y) → Prop => abs_le.1 (near fun l w H => E l w H ∨ bad l).1
  have u := up fun l w H => ¬ E l w H
  have d := dn fun l w H => ¬ E l w H
  rw [nL] at u; rw [compl] at d
  refine ⟨abs_le.2 ⟨by linarith [(a fun l w H => ¬ E l w H).2], by linarith [(a E).2, up E, dn E]⟩, ?_⟩
  linarith [Real.sqrt_le_sqrt (up E), Real.sqrt_le_sqrt (dn E), (abs_le.1 (near fun l w H => E l w H ∨ bad l).2).2]
/-- P is the run, P₀ the ideal run, and both agree with P' until it halts. -/
theorem halting {bad : C → Prop} {P P₀ P' : Prog X Y M C n T} (h : Halts bad P P') (h₀ : Halts bad P₀ P') {Δ : ℝ}
    (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) (E : C → St Y M n T → (X → Y) → Prop) :
    |P.prL E - P₀.prR E| ≤ Δ + P'.prR (fun l _ _ => bad l) ∧
    √(P.prL E) ≤ Δ + √(P₀.prR E + P'.prR fun l _ _ => bad l) :=
  halting_ideal h P₀.prR h₀.prR (prR_not P₀) near E

theorem halting_union {bad : C → Prop} {P P' : Prog X Y M C n T} (h : Halts bad P P') {Δ : ℝ}
    (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) (E : C → St Y M n T → (X → Y) → Prop) :
    √(P.prL E) ≤ Δ + √(P'.prR fun l w H => E l w H ∨ bad l) := by
  have up : P.prL E ≤ P'.prL fun l w H => E l w H ∨ bad l :=
    expect_le_expect fun H _ => (h.le H H (fun c w => E c.lab w H) _).1
  linarith [Real.sqrt_le_sqrt up, (abs_le.1 (near fun l w H => E l w H ∨ bad l).2).2]
theorem halts_alphaBy {bad : C → Prop} {P₀ P' : Prog X Y M C n T} (h : Halts bad P₀ P') {who : Cfg X Y M C n T → Prop}
    (miss : P'.Misses who) : P'.alpha ≤ P₀.alphaBy who :=
  (alpha_le_by P' miss).trans (expect_le_expect fun H _ => expect_le_expect fun H' _ => h.nodes
    (fun _ _ => by split_ifs; exacts [wt_nonneg _ _, le_rfl]) (fun _ _ => by simp [wt, Op.Hits]) _)

variable (P : Prog X Y M C n T) {who : Cfg X Y M C n T → Prop} {r : Cfg X Y M C n T → ℕ} {D N : ℕ} {p : ℝ}
theorem rises_party (num : P.Numbers who r D) (miss : P.Misses who) : P.Rises (fun c _ => r c) D :=
  Prog.All.mono (fun c o a => ⟨fun e _ _ _ => a.1.1 e, fun H H' w z k => by
    have rd : o.IsRound := by cases o <;> first | trivial | exact k.elim
    have := a.1.2 rd (by_contra fun n => a.2 n H H' w z k)
    exact ⟨this.1, fun e _ _ => this.2 e⟩⟩) (num.and miss)
/-- K3 and K3c when only one party's rounds can meet a closed point. -/
theorem k3_party (legal : P.Legal) (num : P.Numbers who r D) (miss : P.Misses who) (closes : P.Closes N) (paid : Paid P .start p)
    (p0 : 0 ≤ p) (E : C → St Y M n T → (X → Y) → Prop) :
    Near (P.prL E) (P.prR E) (2 * √(D * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)) :=
  near_of_small P (k3c_height P (rises_party P num miss) legal closes paid p0) E

end OracleKit
