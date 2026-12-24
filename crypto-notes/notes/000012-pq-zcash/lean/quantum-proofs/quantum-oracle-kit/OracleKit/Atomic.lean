import OracleKit.Layers
import OracleKit.Closed
/-! Lemma K3c. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- A sum of functions that each read at most k cells. -/
inductive Jun (k : ℕ) : ((X → Y) → ℂ) → Prop
  | base (A : Finset X) {f} : #A ≤ k → (∀ H G, (∀ x ∈ A, H x = G x) → f H = f G) → Jun k f
  | add {f g} : Jun k f → Jun k g → Jun k fun H => f H + g H

namespace Jun
variable {k k' : ℕ} {f g : (X → Y) → ℂ}
omit [Fintype X] [Fintype Y] [AddCommGroup Y]
theorem const (a : ℂ) : Jun k fun _ : X → Y => a := base ∅ (Nat.zero_le _) fun _ _ _ => rfl
theorem mul (h : Jun k f) (h' : Jun k' g) : Jun (k + k') fun H => f H * g H := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using add a b
  | base A h r =>
    induction h' with
    | add _ _ a b => simpa only [mul_add] using add a b
    | base A' h' r' =>
      refine base (A ∪ A') ((card_union_le _ _).trans (add_le_add h h')) fun H G m => ?_
      rw [r H G fun x a => m x (mem_union_left _ a), r' H G fun x a => m x (mem_union_right _ a)]
theorem smul (a : ℂ) (h : Jun k f) : Jun k fun H => a * f H := by simpa using (const (k := 0) a).mul h
theorem sub (h : Jun k f) (h' : Jun k g) : Jun k fun H => f H - g H := by
  simpa [sub_eq_add_neg] using add h (h'.smul (-1))
theorem sum {ι : Type} (s : Finset ι) {f : ι → (X → Y) → ℂ} (h : ∀ i, Jun k (f i)) : Jun k fun H => ∑ i ∈ s, f i H := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s m ih => simpa only [sum_insert m] using add (h a) ih
theorem prod {ι : Type} (s : Finset ι) {f : ι → (X → Y) → ℂ} {N : ι → ℕ} (h : ∀ i, Jun (N i) (f i)) :
    Jun (∑ i ∈ s, N i) fun H => ∏ i ∈ s, f i H := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s m ih => simpa only [sum_insert m, prod_insert m] using mul (h a) ih
theorem ite (p : Prop) {d : Decidable p} (h : Jun k f) : Jun k fun H => if p then f H else 0 := by
  split_ifs; exacts [h, const 0]
theorem fix (Z : Finset X) (G : X → Y) (h : Jun k f) : Jun k fun H => f (merge Z G H) := by
  induction h with
  | add _ _ a b => exact add a b
  | base A h r => exact base A h fun H H' m => r _ _ fun x a => by simp only [merge, m x a]
end Jun
theorem Jun.small {k : ℕ} {f : (X → Y) → ℂ} (h : Jun k f) {Γ : DB X Y}
    (z : ∑ H : X → Y, (∏ x, swap (Γ x) (some (H x))) * f H ≠ 0) : entries Γ ≤ k := by
  induction h with
  | add _ _ a b =>
    simp only [mul_add, sum_add_distrib] at z
    by_contra n
    exact z (by rw [not_not.1 fun y => n (a y), not_not.1 fun y => n (b y), add_zero])
  | @base A f h r =>
    have c : (Fintype.card (X → Y) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e : avg Aᶜ (fun H _ (_ : Unit) => f H) = fun H _ _ => f H := by
      funext H H' w
      simp only [avg, fun G => r (merge Aᶜ G H) H fun x m => if_neg (by simpa using m)]
      simp [c]
    have := avec_avg Aᶜ (fun H _ (_ : Unit) => f H) (0, (), Γ)
    rw [e] at this
    refine (card_le_card fun x m => by_contra fun n => z ?_).trans h
    rw [if_pos ⟨x, by simpa using n, (mem_filter.1 m).2⟩] at this
    have s : ((√(Fintype.card (X → Y)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)).ne'
    simpa only [avec, amp, div_eq_zero_iff, s, or_false] using this

/-- Each amplitude reads no more cells of H than the counter shows. -/
def Few (f : Fam X Y (St Y M n T)) : Prop := ∀ H' w, Jun w.1 fun H => f H H' w
theorem Few.small {f : Fam X Y (St Y M n T)} (h : Few f) (b) (z : avec f b ≠ 0) : entries b.2.2 ≤ T :=
  ((h b.1 b.2.1).small fun a => z (by simp only [avec, amp, a, zero_div])).trans (Nat.lt_succ_iff.1 b.2.1.1.2)
omit [Fintype X] in
theorem Few.kraus {f : Fam X Y (St Y M n T)} (h : Few f) (S : Finset X) {G : (X → Y) → (X → Y) → X → Y} (o : Op X Y M C n T)
    (call : ∀ a, o = .call a → ∀ H H', G H H' a = H' a) (e : o.Out) :
    Few fun H H' => o.kraus (merge S H' H) (G H H') e (f H H') := by
  intro H' w
  cases o with
  | act V _ => exact Jun.sum univ fun u => (h H' (w.1, u)).smul (V w.1 w.2 u)
  | round inp =>
    cases e
    · exact (h H' w).ite _
    simp only [Op.kraus, query]
    split_ifs with a
    swap; · exact Jun.const 0
    have := Jun.sum univ fun η : Fin n → Y => (Jun.prod univ (N := fun j => if inp w.2.1 j ≠ none then 1 else 0)
      (f := fun j H => if η j = w.2.2 j - (inp w.2.1 j).elim 0 (merge S H' H) then 1 else 0) fun j => by
        cases k : inp w.2.1 j with
        | none => simpa using Jun.const _
        | some x =>
          refine Jun.base {x} (by simp) fun H G m => ?_
          rw [show (some x).elim 0 (merge S H' H) = (some x).elim 0 (merge S H' G) by
              simp only [Option.elim, merge, m x (mem_singleton_self x)]]).mul
      (h H' (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η))
    rw [← card_filter] at this
    convert this using 2 with b
    · exact (Nat.add_sub_of_le a).symm
    simp [prod_boole, ← funext_iff]
  | read => exact (h H' w).ite _
  | coin E μ => exact (h H' w).smul _
  | call a => simp only [Op.kraus, call a rfl]; split_ifs; exacts [h H' w, Jun.const 0]
  | _ => exact h H' w
omit [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y] in
theorem Few.sw {f : Fam X Y (St Y M n T)} (h : Few f) {U Z : Finset X} (i : Ind U f) (d : Disjoint Z U) : Few (sw Z f) :=
  fun H' w => by
    have : ∀ H, OracleKit.sw Z f H H' = f (merge Z H' H) H' := fun H => i _ _ _ fun x m => if_neg (disjoint_right.1 d m)
    simpa only [this] using (h H' w).fix Z H'
theorem Few.carry {c : Cfg X Y M C n T} {f} (h : Few f) (i : Ind c.cl f) {o : Op X Y M C n T}
    (call : ∀ a, o = .call a → a ∈ c.cl) (e : o.Out) : Few (c.carry o e f) :=
  (h.sw i sdiff_disjoint).kraus _ o (fun a m _ _ => if_pos (c.cl_sub o e (call a m))) e

namespace Lay
variable {c : Cfg X Y M C n T}
theorem fin_eq : ∀ (t : Lay X Y) (c : Cfg X Y M C n T) π, (t.fin c π).cl = c.cl ∪ t.closed π ∧ (t.fin c π).rel = c.rel ∧
    (t.fin c π).rounds = c.rounds ∧ (t.fin c π).closes = c.closes ∧
    ∀ H H', (t.fin c π).ψ H H' = if t.Ans H' π then c.ψ H H' else 0
  | done, _, _ => ⟨(union_empty _).symm, rfl, rfl, rfl, fun _ _ => (if_pos trivial).symm⟩
  | shut Z k, c, π => by
    obtain ⟨a, b, d, e, f⟩ := k.fin_eq (c.next (.layer Z) ()) π
    exact ⟨a.trans (union_assoc ..), b, d, e, fun H H' => (f H H').trans (by simp [Ans, Cfg.next, Op.layer, Op.kraus]; congr)⟩
  | call x k, c, π => by
    obtain ⟨a, b, d, e, f⟩ := (k π.1).fin_eq (c.next (.call x) π.1) π.2
    refine ⟨a, b, d, e, fun H H' => (f H H').trans ?_⟩
    by_cases m : H' x = π.1 <;> simp [Ans, Cfg.next, Op.kraus, m]
theorem fin_small : ∀ (t : Lay X Y) {c : Cfg X Y M C n T}, c.Small → ∀ π, (t.fin c π).Small
  | done, _, h, _ => h
  | shut _ k, _, h, π => k.fin_small (h.next _ _) π
  | call _ k, _, h, π => (k π.1).fin_small (h.next _ _) π.2
theorem prog_sum {f : Cfg X Y M C n T → Op X Y M C n T → ℝ} (g) (f1 : ∀ c Z, f c (.layer Z) = 0) (f2 : ∀ c a, f c (.call a) = 0) :
    ∀ (t : Lay X Y) (rest) (c), (t.prog rest).sum f g c = ∑ π, (rest π).sum f g (t.fin c π)
  | done, rest, c => (Fintype.sum_unique (ι := Unit) fun π => (rest π).sum f g c).symm
  | shut Z k, rest, c => by
    rw [prog, Prog.sum, f1, zero_add]
    exact (Fintype.sum_unique (ι := Unit) _).trans (k.prog_sum g f1 f2 rest _)
  | call a k, rest, c => by
    rw [prog, Prog.sum, f2, zero_add, sum_call]
    exact sum_congr rfl fun y _ => (k y).prog_sum g f1 f2 _ _
theorem prog_all {q : Cfg X Y M C n T → Op X Y M C n T → Prop} :
    ∀ {t : Lay X Y} {rest c}, (t.prog rest).All q c → ∀ π, (rest π).All q (t.fin c π)
  | done, _, _, h, _ => h
  | shut _ _, _, _, h, π => prog_all (h.2 ()) π
  | call _ _, _, _, h, π => prog_all (h.2 π.1) π.2
theorem prog_rise {ht : Cfg X Y M C n T → ℕ → ℕ} :
    ∀ {t : Lay X Y} {rest c}, (t.prog rest).All (fun c o => ∀ e a, ht c a ≤ ht (c.next o e) a) c → ∀ π a, ht c a ≤ ht (t.fin c π) a
  | done, _, _, _, _, _ => le_rfl
  | shut _ _, _, _, h, π, a => (h.1 () a).trans (prog_rise (h.2 ()) π a)
  | call _ _, _, _, h, π, a => (h.1 π.1 a).trans (prog_rise (h.2 π.1) π.2 a)
end Lay

/-- The same node, with r as the sum of the bounds. -/
def Cfg.re (c : Cfg X Y M C n T) (r : ℝ) : Cfg X Y M C n T := { c with coined := r }
theorem Cfg.re_next (c : Cfg X Y M C n T) (r : ℝ) (o : Op X Y M C n T) (e) :
    (c.re r).next o e = (c.next o e).re (r + o.bound) := by
  cases o <;> simp [Cfg.re, Cfg.next, Op.bound]
theorem cost_re (ht γ) (c : Cfg X Y M C n T) (r : ℝ) (o) : cost ht γ (c.re r) o = cost ht γ c o := by
  rcases γ with k | k | k <;> cases o <;> rfl
theorem Op.bound_nonneg (o : Op X Y M C n T) : 0 ≤ o.bound := by cases o <;> first | exact le_rfl | assumption

section run
variable {E : Type} [Fintype E] (μ : Dist E) (t : E → Lay X Y)
/-- The run in world L, on families indexed as in world R. -/
def hop (i : Σ e, (t e).Path) : Fam X Y (St Y M n T) →+ Fam X Y (St Y M n T) := AddMonoidHom.mk' (fun f H H' =>
  if (t i.1).Ans H' i.2 then (√(μ.p i.1) : ℂ) • sw ((t i.1).closed i.2) f H H' else 0) fun f g => by
    funext H H'; simp only [Pi.add_apply, sw]; split_ifs <;> simp
/-- The run in world R. -/
def stay (i : Σ e, (t e).Path) (f : Fam X Y (St Y M n T)) : Fam X Y (St Y M n T) := fun H H' =>
  if (t i.1).Ans H' i.2 then (√(μ.p i.1) : ℂ) • f H H' else 0
theorem sum_ans (F : E → (X → Y) → (X → Y) → ℝ) (G : (X → Y) → (X → Y) → X → Y) :
    ∑ i : Σ e, (t e).Path, (𝔼 H, 𝔼 H', if (t i.1).Ans (G H H') i.2 then F i.1 H H' else 0) = ∑ e, 𝔼 H, 𝔼 H', F e H H' := by
  rw [Fintype.sum_sigma]
  simp only [← expect_sum_comm, Lay.ans_one]
theorem stay_iso (f : Fam X Y (St Y M n T)) : ∑ i, nn (stay μ t i f) = nn f := by
  have := sum_ans t (fun e H H' => nm (((√(μ.p e) : ℂ) • f) H H') ^ 2) fun _ H' => H'
  refine Eq.trans (sum_congr rfl fun i _ => expect_congr rfl fun H _ => expect_congr rfl fun H' _ => ?_) (this.trans ?_)
  · simp only [stay]; split_ifs <;> simp [nm_zero]
  · exact (sum_congr rfl fun e _ => nn_smul (μ.nonneg e) f).trans (by rw [← sum_mul, μ.total, one_mul])
variable {μ t} {l : ℕ} {U : Finset X} (ok : ∀ e, (t e).Ok l U ∅)
include ok
theorem sw_run (i : Σ e, (t e).Path) (u v : Fam X Y (St Y M n T)) : sw ((t i.1).closed i.2) (hop μ t i u - stay μ t i v)
    = (√(μ.p i.1) : ℂ) • (sel ((t i.1).Ans · i.2) u - sel ((t i.1).Ans · i.2) (sw ((t i.1).closed i.2) v)) := by
  funext H H'
  have a := (ok i.1).reads (G := merge ((t i.1).closed i.2) H H') (G' := H) i.2 fun x m => if_pos (by simpa using m)
  simp only [hop, stay, AddMonoidHom.mk'_apply, a, Pi.smul_apply, Pi.sub_apply, sel, sw, merge_merge, merge_same]
  split_ifs <;> simp [smul_sub]
theorem sel_iso (f : Fam X Y (St Y M n T)) : ∑ i : Σ e, (t e).Path, μ.p i.1 * nn (sel ((t i.1).Ans · i.2) f) = nn f := by
  have := sum_ans t (fun e H H' => μ.p e * nm (f H H') ^ 2) fun H _ => H
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (this.trans ?_)
  · simp only [nn, mul_expect]
    exact expect_congr rfl fun H _ => expect_congr rfl fun H' _ => by simp only [sel]; split_ifs <;> simp [nm_zero]
  · simp only [← mul_expect]; rw [← sum_mul, μ.total, one_mul, nn]
theorem hop_iso (f : Fam X Y (St Y M n T)) : ∑ i, nn (hop μ t i f) = nn f := by
  rw [← sel_iso (μ := μ) ok f]
  refine sum_congr rfl fun i _ => ?_
  have := sw_run (μ := μ) ok i f 0
  rw [show stay μ t i (0 : Fam X Y (St Y M n T)) = 0 by funext H H'; simp [stay], sub_zero] at this
  rw [← nn_sw, this, nn_smul (μ.nonneg _)]
  congr 2
  funext H H'; simp [sel, sw]
theorem run_cost {p : ℕ → ℝ} (mass : ∀ j x, (μ.mean fun e => 𝔼 G : X → Y, if x ∈ (t e).nth G j then 1 else 0) ≤ p j)
    {u ψ : Fam X Y (St Y M n T)} (iu : Ind U u) (iψ : Ind U ψ) (fu : Few u) (fψ : Few ψ) :
    ∑ i, nn (hop μ t i u + (hop μ t i ψ - stay μ t i ψ)) ≤ nn u + T * runMass l p * (nn u + 3 * nn ψ) := by
  have sub : ∀ a b : Fam X Y (St Y M n T), nn (a - b) = nn a + nn b - 2 * rip a b := fun a b => by
    simp only [nn_avec, rip_avec, avec_sub, nm_sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, rdot, Pi.sub_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have radd : ∀ a b v : Fam X Y (St Y M n T), rip (a + b) v = rip a v + rip b v := fun a b v => by
    simp [rip, rdot, add_mul, sum_add_distrib, expect_add_distrib]
  have e : ∀ i : Σ e, (t e).Path, nn (hop μ t i u + (hop μ t i ψ - stay μ t i ψ))
      = μ.p i.1 * nn (sel ((t i.1).Ans · i.2) (u + ψ)) + nn (stay μ t i ψ)
        - 2 * (μ.p i.1 * rip (sel ((t i.1).Ans · i.2) u) (avg ((t i.1).closed i.2) ψ))
        - 2 * (μ.p i.1 * rip (sel ((t i.1).Ans · i.2) ψ) (avg ((t i.1).closed i.2) ψ)) := fun i => by
    have s0 := sw_run (μ := μ) ok i 0 ψ
    rw [map_zero, show sel ((t i.1).Ans · i.2) (0 : Fam X Y (St Y M n T)) = 0 by funext H H'; simp [sel]] at s0
    have s1 := congrArg nn s0
    rw [nn_sw, nn_smul (μ.nonneg _), sub, sub, nn_zero] at s1
    have z : ∀ v : Fam X Y (St Y M n T), rip 0 v = 0 := fun v => by simp [rip, rdot]
    rw [z, z] at s1
    have is : ∀ v : Fam X Y (St Y M n T), Ind U v → Ind U (sel ((t i.1).Ans · i.2) v) := fun v h H H' G k => by
      simp only [sel, h H H' G k]
    rw [← add_sub_assoc, ← map_add, ← nn_sw, sw_run ok, nn_smul (μ.nonneg _), sub, ← rip_sel, sel_add, radd,
      rip_sw ((ok _).disjoint _) (is _ iu) iψ, rip_sw ((ok _).disjoint _) (is _ iψ) iψ]
    linarith
  have a := run_le μ ok mass fu.small fψ.small
  have b := run_le μ ok mass fψ.small fψ.small
  have m : ∑ j ∈ range l, ∑ i ∈ range (j + 1), √(p i) * √(p j) ≤ runMass l p :=
    sum_le_sum fun j _ => sum_le_sum fun i _ => by
      rcases le_total 0 (p i) with k | k
      · rw [Real.sqrt_mul k]
      · simp [Real.sqrt_eq_zero'.2 k]
  have m0 : 0 ≤ ∑ j ∈ range l, ∑ i ∈ range (j + 1), √(p i) * √(p j) := by positivity
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sel_iso ok, stay_iso]
  simp only [Fintype.sum_sigma, ← mul_sum]
  have rr : rip ψ ψ = nn ψ := by have := sub ψ ψ; rw [sub_self, nn_zero] at this; linarith
  rw [nn_add]
  rw [Real.mul_self_sqrt (nn_nonneg _)] at b
  have τ := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) T)
  have τ0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) m0
  have am : 2 * (√(nn u) * √(nn ψ)) ≤ nn u + nn ψ := by
    nlinarith [sq_nonneg (√(nn u) - √(nn ψ)), Real.sq_sqrt (nn_nonneg u), Real.sq_sqrt (nn_nonneg ψ)]
  nlinarith [mul_le_mul_of_nonneg_left am τ0, mul_le_mul_of_nonneg_right τ (nn_nonneg u),
    mul_le_mul_of_nonneg_right τ (nn_nonneg ψ)]
end run

theorem combine {ι E : Type} [Fintype E] (I : Finset ι) {s : E → ℝ} {b' S : E → ι → ℝ} {b κ : ι → ℝ}
    (x0 : ∀ γ ∈ I, ∀ e, 0 ≤ b' e γ + S e γ) (h : ∀ e, √(s e) ≤ ∑ γ ∈ I, √(b' e γ + S e γ))
    (le : ∀ γ ∈ I, ∑ e, b' e γ ≤ b γ + κ γ) : √(∑ e, s e) ≤ ∑ γ ∈ I, √(b γ + (κ γ + ∑ e, S e γ)) :=
  (mink I x0 h).trans (sum_le_sum fun γ m => Real.sqrt_le_sqrt (by rw [sum_add_distrib]; linarith [le γ m]))

/-- The budgets of the groups. -/
def budgetsOf (p : ℝ) (c : Cfg X Y M C n T) (y₁ y₂ : ℕ → Fam X Y (St Y M n T)) (y₃ : Fam X Y (St Y M n T)) : ℕ ⊕ ℕ ⊕ Unit → ℝ :=
  Sum.elim (fun k => nn (y₁ k)) (Sum.elim (fun r => nn (y₂ r)) fun _ => pot p c y₃)

theorem paid_le {ht : Cfg X Y M C n T → ℕ → ℕ} {N₁ N : ℕ} {p : ℝ} (small : 4 * T * p ≤ 1)
    {P : Prog X Y M C n T} {c b} (paid : Paid P c b) :
    P.All (fun c o => (((∀ a, o = .call a → a ∈ c.cl) ∧ ∀ Z, o = .release Z → Z ⊆ c.cl) ∧
      Rise (ht c) N₁ c o fun e => ht (c.next o e)) ∧
      ∀ Z, o = .close Z → c.closes < N) c → ∀ y₁ y₂ y₃, Inv p (c.re (p - b)) → Split (ht c) N₁ N (c.re (p - b)) y₁ y₂ y₃ →
    Few c.ψ → Few y₃ → √(P.sum (fun _ _ => 0) (fun c => nn (c.left - c.ψ)) c)
      ≤ ∑ γ ∈ (range N₁).disjSum ((range N).disjSum univ),
        √(budgetsOf p (c.re (p - b)) y₁ y₂ y₃ γ + P.sum (fun c => cost (ht c) γ c) (fun _ => 0) c) := by
  have x0 : ∀ {c : Cfg X Y M C n T} (c' : Cfg X Y M C n T) (P : Prog X Y M C n T) y₁ y₂ y₃ γ, Inv p c →
      0 ≤ budgetsOf p c y₁ y₂ y₃ γ + P.sum (fun c => cost (ht c) γ c) (fun _ => 0) c' := fun c' P y₁ y₂ y₃ γ i => by
    refine add_nonneg ?_ (P.sum_nonneg (fun c => cost_nonneg γ c) (fun _ => le_rfl) _)
    rcases γ with k | r | _
    exacts [nn_nonneg _, nn_nonneg _, (nn_nonneg _).trans (i.le_pot small _)]
  induction paid with
  | @stop c b =>
    intro _ y₁ y₂ y₃ i s _ _
    have := nn_sum ((range N₁).disjSum ((range N).disjSum (univ : Finset Unit))) (Sum.elim y₁ (Sum.elim y₂ fun _ => y₃))
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, budgetsOf, Prog.sum, add_zero] at this ⊢
    rw [show c.left - c.ψ = _ from s.sum, add_assoc]
    exact this.trans (add_le_add le_rfl (add_le_add le_rfl (Real.sqrt_le_sqrt (i.le_pot small _))))
  | @step o k c b le _ ih =>
    rintro ⟨⟨⟨l, d⟩, cl⟩, a⟩ y₁ y₂ y₃ i s fψ fy
    have e : ∀ e, (c.re (p - b)).next o e = (c.next o e).re (p - (b - o.bound)) := fun e => by
      rw [Cfg.re_next]; congr 1; ring
    have i' : ∀ e, Inv p ((c.re (p - b)).next o e) := fun e' => ⟨Cfg.next_rel e' i.rel l.2, Cfg.next_ind e' i.rel i.ind l.1,
      i.small.next o e', by rw [e]; have := i.lo; have := o.bound_nonneg; simp only [Cfg.re] at *; linarith,
      by rw [e]; simp only [Cfg.re]; linarith⟩
    obtain ⟨z₁, z₂, z₃, s', a₁, a₂, a₃, f⟩ := node_step (c := c.re (p - b)) ⟨d.mono, d.hit⟩ small i s l.1 cl i'
    have fψ' : ∀ e, Few (c.next o e).ψ := fun e => fψ.kraus _ o (fun _ _ _ _ => rfl) e
    have fc := fun e => fy.carry (c := c.re (p - b)) s.ind l.1 e
    have fc' := fun e => fψ.carry (c := c.re (p - b)) i.ind l.1 e
    simp only [Prog.sum, zero_add]
    refine combine _ (b' := fun e => budgetsOf p ((c.next o e).re (p - (b - o.bound))) (z₁ e) (z₂ e) (z₃ e))
      (fun γ _ e' => x0 _ _ _ _ _ γ (e e' ▸ i' e')) (fun e' => ih e' (a e') _ _ _ (e e' ▸ i' e') (e e' ▸ s' e') (fψ' e') ?_) ?_
    · rcases f e' with f | f <;> rw [f]
      · simpa only [add_zero] using fc e'
      · exact fun H' w => (fc e' H' w).add ((fc' e' H' w).sub (fψ' e' H' w))
    · simp only [← e, ← cost_re (ht c) _ c (p - b)]
      rintro (k | r | _) -
      exacts [a₁ k, a₂ r, a₃.trans (le_add_of_nonneg_right (cost_nonneg ..))]
  | @run E _ μ t rest l q c b ok mass le _ ih =>
    intro a y₁ y₂ y₃ i s fψ fy
    let c' : (Σ e, (t e).Path) → Cfg X Y M C n T := fun j => (t j.1).fin (c.next (.draw μ) j.1) j.2
    have f := fun j : Σ e, (t e).Path => (t j.1).fin_eq (c.next (.draw μ) j.1) j.2
    have cl : ∀ j, (c' j).cl = c.cl ∪ (t j.1).closed j.2 := fun j => (f j).1.trans (by simp [Cfg.next, Op.draw])
    have ψ : ∀ j, (c' j).ψ = stay μ t j c.ψ := fun j => funext₂ (f j).2.2.2.2
    have dj := fun j : Σ e, (t e).Path => (ok j.1).disjoint j.2
    have q0 : 0 ≤ runMass l q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have rd : ∀ (j : Σ e, (t e).Path) G G', (∀ x ∈ (c' j).cl, G x = G' x) → ((t j.1).Ans G j.2 ↔ (t j.1).Ans G' j.2) :=
      fun j G G' m => (ok j.1).reads j.2 fun x a => m x (cl j ▸ mem_union_right _ (by simpa using a))
    have istay : ∀ j, Ind (c' j).cl (stay μ t j c.ψ) := fun j H H' G m => by
      simp only [stay, rd j H' G m, show c.ψ H H' = c.ψ H G from i.ind H H' G fun x a => m x (cl j ▸ mem_union_left _ a)]
    have ihop : ∀ j (u : Fam X Y (St Y M n T)), Ind c.cl u → Ind (c' j).cl (hop μ t j u) := fun j u iu H H' G m => by
      have : merge ((t j.1).closed j.2) H' H = merge ((t j.1).closed j.2) G H := funext fun x => by
        unfold merge; split_ifs with k; exacts [m x (cl j ▸ mem_union_right _ k), rfl]
      simp only [hop, AddMonoidHom.mk'_apply, rd j H' G m, sw, this]
      rw [iu _ _ (merge ((t j.1).closed j.2) H G) fun x a => by simp [merge, m x (cl j ▸ mem_union_left _ a)]]
    have fstay : ∀ j, Few (stay μ t j c.ψ) := fun j H' w => by
      simp only [stay]; split_ifs; exacts [(fψ H' w).smul _, Jun.const 0]
    have fhop : ∀ j (u : Fam X Y (St Y M n T)), Ind c.cl u → Few u → Few (hop μ t j u) := fun j u iu fu H' w => by
      simp only [hop, AddMonoidHom.mk'_apply]; split_ifs; exacts [(fu.sw iu (dj j) H' w).smul _, Jun.const 0]
    have left : ∀ j, (c' j).left = hop μ t j c.left := fun j => by
      funext H H'
      have : merge c.cl (merge ((t j.1).closed j.2) H H') (merge ((t j.1).closed j.2) H' H) = merge (c' j).cl H' H :=
        funext fun x => by
          by_cases a : x ∈ c.cl
          · simp [merge, a, cl, disjoint_right.1 (dj j) a]
          · simp [merge, a, cl]
      simp only [Cfg.left, ψ, stay, hop, AddMonoidHom.mk'_apply, sw, this,
        rd j (merge (c' j).cl H' H) H' fun x m => if_pos m]
    have i' : ∀ j, Inv p ((c' j).re (p - (b - runMass l q))) := fun j =>
      ⟨(f j).2.1.trans_subset (i.rel.trans (cl j ▸ subset_union_left)), ψ j ▸ istay j,
        (t j.1).fin_small (Cfg.Small.next (c := c) i.small _ _) j.2,
        by have := i.lo; simp only [Cfg.re] at *; linarith, by simp only [Cfg.re]; linarith⟩
    have s' : ∀ j, Split (ht (c' j)) N₁ N ((c' j).re (p - (b - runMass l q))) (fun k => hop μ t j (y₁ k)) (fun r => hop μ t j (y₂ r))
        (hop μ t j y₃ + (hop μ t j c.ψ - stay μ t j c.ψ)) := fun j => ⟨by
          have := congrArg (hop μ t j) s.sum
          rw [map_sub, map_add, map_add, map_sum, map_sum] at this
          show (c' j).left - (c' j).ψ = _
          rw [left, ψ, ← add_assoc, ← this]
          exact (sub_add_sub_cancel _ _ _).symm,
        fun k H H' w z => by
          simp only [hop, AddMonoidHom.mk'_apply] at z
          split_ifs at z
          exacts [(s.high k _ _ w (right_ne_zero_of_mul z)).trans_le ((a.1.1.2.mono j.1 _ _ le_rfl).trans
            (Lay.prog_rise (Prog.All.mono (fun _ _ k e _ => k.1.2.mono e _ _ le_rfl) (a.2 j.1)) j.2 _)), absurd rfl z],
        fun r m => by rw [s.late r ((f j).2.2.2.1.ge.trans m)]; exact map_zero _,
        fun H H' G m => by simp only [Pi.add_apply, Pi.sub_apply, ihop j _ s.ind H H' G m, ihop j c.ψ i.ind H H' G m,
          istay j H H' G m]⟩
    have sm : ∀ f g, (∀ c Z, f c (.layer Z) = 0) → (∀ c a, f c (.call a) = 0) → f c (.draw μ) = 0 →
        (Prog.step (.draw μ) fun e => (t e).prog (rest e)).sum f g c
          = 0 + ∑ j : Σ e, (t e).Path, (rest j.1 j.2).sum f g (c' j) := fun f g f1 f2 f3 => by
      rw [Prog.sum, f3, Fintype.sum_sigma]
      exact congrArg _ (sum_congr rfl fun e _ => Lay.prog_sum g f1 f2 _ _ _)
    rw [sm _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl, zero_add]
    simp only [fun γ => sm (fun c => cost (ht c) γ c) (fun _ => 0) (fun _ _ => by rcases γ with k | k | k <;> rfl)
      (fun _ _ => by rcases γ with k | k | k <;> rfl) (by rcases γ with k | k | k <;> rfl)]
    refine combine _ (b' := fun j => budgetsOf p ((c' j).re (p - (b - runMass l q))) (fun k => hop μ t j (y₁ k))
      (fun r => hop μ t j (y₂ r)) (hop μ t j y₃ + (hop μ t j c.ψ - stay μ t j c.ψ))) (fun γ _ j => x0 _ _ _ _ _ γ (i' j)) (fun j => ih j.1 j.2 (Lay.prog_all (a.2 j.1) j.2) _ _ _ (i' j) (s' j)
      (ψ j ▸ fstay j) fun H' w => (fhop j _ s.ind fy H' w).add ((fhop j _ i.ind fψ H' w).sub (fstay j H' w))) ?_
    rintro (k | r | _) -
    · exact (hop_iso ok _).le.trans (add_zero _).ge
    · exact (hop_iso ok _).le.trans (add_zero _).ge
    have a := run_cost ok mass s.ind i.ind fy fψ
    simp only [budgetsOf, Sum.elim_inr, pot, Cfg.re, ψ, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, stay_iso, add_zero]
    refine sub_le_sub_right ?_ _
    have d1 := (i.den small).1
    have τ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) q0
    have σ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sub_nonneg.2 i.hi)
    have u := add_nonneg (nn_nonneg y₃) (mul_nonneg zero_le_three (nn_nonneg c.ψ))
    simp only [Cfg.re] at d1 σ a
    rw [div_le_div_iff₀ (by linarith) d1]
    refine (mul_le_mul_of_nonneg_right (add_le_add a le_rfl) d1.le).trans ?_
    nlinarith [mul_nonneg (mul_nonneg τ σ) u]

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) {D N : ℕ} {p : ℝ}
theorem k3c_height {ht : Cfg X Y M C n T → ℕ → ℕ} {N₁ : ℕ} (depth : P.Rises ht N₁) (legal : P.Legal) (closes : P.Closes N)
    (paid : Paid P .start p) (p0 : 0 ≤ p) (small : 4 * T * p ≤ 1) :
    P.dist ≤ 2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
    have g := paid_le small paid ((legal.and depth).and closes) (fun _ => 0) (fun _ => 0) 0
    rw [sub_self] at g
    rw [Prog.dist]
    simp only [leaves_expect]
    exact (g ⟨subset_rfl, fun _ _ _ _ => rfl, small_start, le_rfl, p0⟩
      ⟨by simp only [sum_const_zero, add_zero]; exact sub_self _, fun _ _ _ _ z => absurd rfl z, fun _ _ => rfl,
        fun _ _ _ _ => rfl⟩ (fun _ _ => Jun.const _) fun _ _ => Jun.const _).trans (costs_le P ht N₁ p0 small)
theorem k3c_dist (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (paid : Paid P .start p) (p0 : 0 ≤ p)
    (small : 4 * T * p ≤ 1) :
    P.dist ≤ 2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
  obtain ⟨ht, h⟩ := rises_min P depth
  exact k3c_height P h legal closes paid p0 small
theorem k3c (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (paid : Paid P .start p) (p0 : 0 ≤ p)
    (small : 4 * T * p ≤ 1) (E : C → St Y M n T → (X → Y) → Prop) : Near (P.prL E) (P.prR E)
      (2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)) :=
  have d := k3c_dist P legal depth closes paid p0 small
  ⟨(k3_events P E).1.trans d, (k3_events P E).2.trans d⟩
omit [Inhabited M] [Inhabited C] in
theorem paid_from : ∀ (P : Prog X Y M C n T) (c : Cfg X Y M C n T), c.coined ≤ p →
    P.All (fun c o => ∀ e, (c.next o e).coined ≤ p) c → Paid P c (p - c.coined)
  | .stop, _, _, _ => .stop
  | .step o k, c, h, a => by
    have e : ∀ e, (c.next o e).coined = c.coined + o.bound := fun e => by cases o <;> simp [Cfg.next, Op.bound]
    refine .step ?_ fun e' => by simpa only [e, sub_sub] using paid_from (k e') _ (a.1 e') (a.2 e')
    cases o with
    | coin E μ =>
      obtain ⟨e', -⟩ := nonempty_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
      linarith [a.1 e', e e']
    | _ => exact sub_nonneg.2 h
/-- Without runs, the hypothesis is that of K3. -/
theorem paid_of_coined (p0 : 0 ≤ p) (h : P.Coined p) : Paid P .start p := by
  simpa [Cfg.start] using paid_from P .start p0 h
/-- The larger value of P. -/
theorem runMass_le (l : ℕ) {p : ℕ → ℝ} (p0 : ∀ j, 0 ≤ p j) : runMass l p ≤ (∑ j ∈ range l, √(p j)) ^ 2 := by
  rw [sq, sum_mul_sum, sum_comm]
  refine sum_le_sum fun j m => ?_
  simp only [Real.sqrt_mul (p0 _)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 m)) fun _ _ _ => by positivity

end OracleKit
