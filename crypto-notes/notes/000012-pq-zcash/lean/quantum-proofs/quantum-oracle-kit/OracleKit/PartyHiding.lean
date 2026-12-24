import OracleKit.PartyDefs
import OracleKit.Lazy
/-! S4 for K1 and K2. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]

omit [Inhabited M] [Inhabited C] [Fintype X] in
theorem kraus_miss {O O' G : X → Y} {S : Finset X} (ag : ∀ x ∉ S, O x = O' x) (o : Op X Y M C n T) (e : o.Out)
    (v : St Y M n T → ℂ) : o.kraus O G e (cut (¬ o.Hits S ·) v) = o.kraus O' G e (cut (¬ o.Hits S ·) v) :=
  kraus_same (fun w x z b => ag x fun m => cut_on (¬ o.Hits S ·) v w z (by
    cases o <;> first | exact b.elim | skip
    obtain ⟨f, j, x', u, k⟩ := b
    exact ⟨f, j, x, m, mem_singleton.1 u ▸ k⟩)) (fun _ _ => rfl) e

theorem drift_by (P : Prog X Y M C n T) {HL HR : X → Y} (H' : X → Y) {S : Finset X} (agree : ∀ x ∉ S, HL x = HR x)
    (mine : Cfg X Y M C n T → Prop) {rA rC : Cfg X Y M C n T → ℕ} {DA DC : ℕ}
    (numA : P.Numbers mine rA DA) (numC : P.Numbers (¬ mine ·) rC DC) :
    √(P.gap HL HR H') ≤ √(4 * (DA * P.hitsBy mine HR H' S)) + √(4 * (DC * P.hitsBy (¬ mine ·) HR H' S)) := by
  let g : Cfg X Y M C n T → ℕ ⊕ ℕ := fun c => if mine c then .inl (rA c) else .inr (rC c)
  let cost : ℕ ⊕ ℕ → Cfg X Y M C n T → Op X Y M C n T → ℝ := fun γ c o => if g c = γ then 4 * wt (o.Hits S) (c.ψ HR H') else 0
  have c0 : ∀ γ c o, 0 ≤ cost γ c o := fun _ _ _ => ite_nonneg (mul_nonneg (by norm_num) (wt_nonneg _ _)) le_rfl
  have k := Prog.groups (g := fun c => nm (c.ψ HL H' - c.ψ HR H') ^ 2) ((range DA).disjSum (range DC))
    (fun c b => ∃ y : ℕ ⊕ ℕ → St Y M n T → ℂ, c.ψ HL H' - c.ψ HR H' = ∑ γ ∈ (range DA).disjSum (range DC), y γ ∧
      ∀ γ, (γ.elim (rA c ≤ ·) (rC c ≤ ·) → y γ = 0) ∧ nm (y γ) ^ 2 ≤ b γ) cost c0 (fun _ => sq_nonneg _)
    (fun c b ⟨y, _, h⟩ γ _ => (sq_nonneg _).trans (h γ).2)
    (fun c b ⟨y, e, h⟩ => by
      rw [Real.sqrt_sq (nm_nonneg _), e]
      exact (nm_sum _ _).trans (sum_le_sum fun γ _ => Real.le_sqrt_of_sq_le (h γ).2))
    (fun c o b q ⟨y, hy, h⟩ => ?_) P .start (fun _ => 0) (Prog.All.and numA numC)
    ⟨fun _ => 0, by simp [Cfg.start], fun _ => ⟨fun _ => rfl, by simp [nm_zero]⟩⟩
  · simp only [zero_add, sum_disjSum] at k
    have s0 : ∀ γ, 0 ≤ P.sum (cost γ) (fun _ => 0) .start := fun γ => Prog.sum_nonneg (c0 γ) (fun _ => le_rfl) _ _
    refine k.trans (add_le_add ((sum_sqrt_cs _ fun i => s0 _).trans ?_) ((sum_sqrt_cs _ fun i => s0 _).trans ?_))
    all_goals
      refine Real.sqrt_le_sqrt ?_
      rw [mul_left_comm, ← Prog.sum_sum, Prog.hitsBy, Prog.nodes, ← Prog.sum_mul 4]
      refine mul_le_mul_of_nonneg_left (Prog.sum_mono (fun c o => ?_) (fun _ => by simp) _ _) (Nat.cast_nonneg _)
      have := wt_nonneg (o.Hits S) (c.ψ HR H')
      by_cases m : mine c <;> simp [cost, g, m]
      split_ifs <;> simp [this]
  set OL := merge c.rel H' HL
  set OR := merge c.rel H' HR
  have ag : ∀ x ∉ S, OL x = OR x := fun x m => by simp only [OL, OR, merge, agree x m]
  let z := cut (o.Hits S) (c.ψ HR H')
  let ε : o.Out → St Y M n T → ℂ := fun e => o.kraus OL H' e z - o.kraus OR H' e z
  have ε2 : ∑ e, nm (ε e) ^ 2 ≤ 4 * wt (o.Hits S) (c.ψ HR H') := by
    have : ∀ e, nm (ε e) ^ 2 ≤ 2 * nm (o.kraus OL H' e z) ^ 2 + 2 * nm (o.kraus OR H' e z) ^ 2 := fun e =>
      (pow_le_pow_left₀ (nm_nonneg _) (nm_sub _ _) 2).trans (by
        nlinarith [sq_nonneg (nm (o.kraus OL H' e z) - nm (o.kraus OR H' e z))])
    refine (sum_le_sum fun e _ => this e).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, kraus_iso, kraus_iso, wt_eq]; ring
  have dec : ∀ e, (c.next o e).ψ HL H' - (c.next o e).ψ HR H'
      = ∑ γ ∈ (range DA).disjSum (range DC), o.kraus OL H' e (y γ) + ε e := fun e => by
    have := congrArg (o.lin OL H' e) hy
    rw [map_sub, map_sum] at this
    have s : ∀ O, o.kraus O H' e (c.ψ HR H') = o.kraus O H' e z + o.kraus O H' e (cut (¬ o.Hits S ·) (c.ψ HR H')) := fun O => by
      rw [← kraus_add, cut_split]
    refine Eq.trans ?_ (congrArg (· + ε e) this)
    show o.kraus OL H' e _ - o.kraus OR H' e _ = o.kraus OL H' e _ - o.kraus OL H' e _ + (_ - _)
    rw [s OL, s OR, kraus_miss ag]; abel
  have old : ∀ e γ, γ.elim (rA (c.next o e) ≤ ·) (rC (c.next o e) ≤ ·) → o.kraus OL H' e (y γ) = 0 := fun e γ a => by
    rw [(h γ).1 (by cases γ; exacts [(q.1.1 e).trans a, (q.2.1 e).trans a])]; exact map_zero (o.lin OL H' e)
  have tot : ∀ γ, ∑ e, nm (o.kraus OL H' e (y γ)) ^ 2 ≤ b γ := fun γ => (kraus_iso _ _ _ _).trans_le (h γ).2
  by_cases r : o.IsRound
  swap
  · have : ∀ e, ε e = 0 := fun e => sub_eq_zero.2 (by cases o <;> first | rfl | exact (r trivial).elim)
    exact ⟨fun e γ => nm (o.kraus OL H' e (y γ)) ^ 2, fun e => ⟨_, by rw [dec, this, add_zero], fun γ => ⟨old e γ, le_rfl⟩⟩,
      fun γ _ => (tot γ).trans (le_add_of_nonneg_right (c0 γ c o))⟩
  have G : g c ∈ (range DA).disjSum (range DC) ∧ (g c).elim (rA c ≤ ·) (rC c ≤ ·) ∧
      ∀ e, ¬ (g c).elim (rA (c.next o e) ≤ ·) (rC (c.next o e) ≤ ·) := by
    by_cases m : mine c
    · simpa [g, m] using q.1.2 r m
    · simpa [g, m] using q.2.2 r m
  refine ⟨fun e γ => nm (o.kraus OL H' e (y γ) + if g c = γ then ε e else 0) ^ 2, fun e => ⟨_, ?_, fun γ => ⟨fun a => ?_, le_rfl⟩⟩,
    fun γ _ => ?_⟩
  · rw [dec, sum_add_distrib, sum_ite_eq, if_pos G.1]
  · rw [old e γ a, if_neg fun k : g c = γ => G.2.2 e (k ▸ a), add_zero]
  · by_cases k : g c = γ
    · subst k
      have z0 : ∀ e, o.kraus OL H' e (y (g c)) = 0 := fun e => by rw [(h _).1 G.2.1]; exact map_zero (o.lin OL H' e)
      simp only [cost, if_true, z0, zero_add]
      linarith [(sq_nonneg _).trans (h (g c)).2]
    · simpa [k, cost] using tot γ

section
variable {Ω Z : Type} [Fintype Ω] [Fintype Z] (μ : Dist Ω)
theorem k1_parties (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (mine : Ω → Cfg X Y M C n T → Prop) {rA rC : Ω → Cfg X Y M C n T → ℕ} {DA DC : ℕ}
    (numA : ∀ ω, (P ω).Numbers (mine ω) (rA ω) DA) (numC : ∀ ω, (P ω).Numbers (¬ mine ω ·) (rC ω) DC) :
    √(μ.mean fun ω => (P ω).gap (HL ω) (HR ω) (H' ω))
      ≤ 2 * √(DA * μ.mean fun ω => (P ω).hitsBy (mine ω) (HR ω) (H' ω) (S ω))
        + 2 * √(DC * μ.mean fun ω => (P ω).hitsBy (¬ mine ω ·) (HR ω) (H' ω) (S ω)) := by
  have h0 : ∀ ω who, 0 ≤ (P ω).hitsBy who (HR ω) (H' ω) (S ω) := fun ω who =>
    Prog.sum_nonneg (fun _ _ => ite_nonneg (wt_nonneg _ _) le_rfl) (fun _ => le_rfl) _ _
  have m0 : ∀ who : Ω → Cfg X Y M C n T → Prop, 0 ≤ μ.mean fun ω => (P ω).hitsBy (who ω) (HR ω) (H' ω) (S ω) := fun who =>
    sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h0 ω _)
  have two : ∀ x : ℝ, 2 * √x = √(4 * x) := fun x => by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [two, two]
  refine sqrt_le_add (by have := m0 mine; positivity) (by have := m0 fun ω c => ¬ mine ω c; positivity) fun t t0 => ?_
  simp only [Dist.mean, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have d := (Real.sqrt_le_left (by positivity)).1 (drift_by (P ω) (H' ω) (agree ω) (mine ω) (numA ω) (numC ω))
  have a := Real.sq_sqrt (show 0 ≤ 4 * (DA * (P ω).hitsBy (mine ω) (HR ω) (H' ω) (S ω)) by have := h0 ω (mine ω); positivity)
  have b := Real.sq_sqrt (show 0 ≤ 4 * (DC * (P ω).hitsBy (¬ mine ω ·) (HR ω) (H' ω) (S ω)) by
    have := h0 ω (¬ mine ω ·); positivity)
  generalize √(4 * (DA * (P ω).hitsBy (mine ω) (HR ω) (H' ω) (S ω))) = x at *
  generalize √(4 * (DC * (P ω).hitsBy (¬ mine ω ·) (HR ω) (H' ω) (S ω))) = y at *
  have e : (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 - (x + y) ^ 2 = (t * x - y) ^ 2 / t := by field_simp; ring
  have := mul_le_mul_of_nonneg_left (d.trans (show (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 by
    linarith [div_nonneg (sq_nonneg (t * x - y)) t0.le])) (μ.nonneg ω)
  rw [a, b] at this
  exact this.trans_eq (by ring)
theorem k1_alpha_by (z : Ω → Z) (P : Z → Prog X Y M C n T) (HR H' : Z → X → Y) (S : Ω → Finset X) (e : Z → ℝ)
    (e0 : ∀ a, 0 ≤ e a) (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e a * μ.pr (z · = a))
    (who : Z → Cfg X Y M C n T → Prop) {t : ℝ} (le : ∀ a, (P a).asked (who a) (HR a) (H' a) ≤ t) :
    (μ.mean fun ω => (P (z ω)).hitsBy (who (z ω)) (HR (z ω)) (H' (z ω)) (S ω)) ≤ t * μ.mean fun ω => e (z ω) := by
  rw [mean_fib μ z, mean_fib μ z fun ω => e (z ω), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have b := mul_le_mul_of_nonneg_left (le a) (mul_nonneg (e0 a) (pr_nonneg μ (z · = a)))
  have e1 : ∑ ω with z ω = a, μ.p ω * e (z ω) = e a * μ.pr (z · = a) := by
    rw [Dist.pr, ← sum_filter, mul_sum]
    exact sum_congr (by congr) fun ω m => by rw [(mem_filter.1 m).2, mul_comm]
  rw [e1, mul_comm t, sum_congr rfl fun ω m => by rw [(mem_filter.1 m).2]]
  refine le_trans ?_ b
  simp only [Prog.hitsBy, Prog.asked, Prog.nodes, ← Prog.sum_mul, ← Prog.sum_sum]
  refine Prog.sum_mono (fun c o => ?_) (fun _ => by simp) _ _
  by_cases m : who a c
  swap; · cases o <;> simp [m]
  cases o with
  | round inp =>
    simp only [wt, mul_sum, m, if_true]
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    by_cases f : Fits inp w
    swap; · simp [Op.Hits, f]
    have := hit_le μ (fun ω => z ω = a) S (inp w.2.1) (hid a)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right this (sq_nonneg ‖c.ψ (HR a) (H' a) w‖)).trans_eq ?_)
    · rw [Dist.pr, sum_mul, sum_filter]
      exact sum_congr rfl fun ω _ => by by_cases k : z ω = a <;> simp [Op.Hits, f, k]
    · rw [if_pos f]; ring
  | _ => simp [wt, Op.Hits]
end

theorem k2_parties {Z : Type} [Fintype Z] (μ : Dist Z) (P : Z → Prog X Y M C n T) (H' : Z → X → Y) {g : ℕ}
    (Tg : Z → X → Y → Prop) (e : Z → ℝ) (e0 : ∀ a, 0 ≤ e a) (thin : ∀ a x, Thin (Tg a x) (e a))
    (out : Z → C → St Y M n T → Fin g → X) (mine : Z → Cfg X Y M C n T → Prop) {rA rC : Z → Cfg X Y M C n T → ℕ}
    {DA DC TA l : ℕ} (numA : ∀ a, (P a).Numbers (mine a) (rA a) DA) (numC : ∀ a, (P a).Numbers (¬ mine a ·) (rC a) DC)
    (inA : ∀ a H, (P a).asked (mine a) H (H' a) ≤ TA) (inC : ∀ a H, (P a).asked (¬ mine a ·) H (H' a) ≤ l) :
    (μ.mean fun a => 𝔼 H, (P a).pr H (H' a) fun l w => ∃ i, Tg a (out a l w i) (H (out a l w i)))
      ≤ (2 * √(DA * TA) + 2 * √(DC * l) + √g) ^ 2 * μ.mean e := by
  obtain ⟨ν, marg, hid⟩ := search_coupling μ Tg e e0 thin
  let S : Z × (X → Y) × (X → Y) → Finset X := fun ω => {x | Tg ω.1 x (ω.2.1 x) ∨ ω.2.1 x ≠ ω.2.2 x}
  let z : Z × (X → Y) × (X → Y) → Z × (X → Y) := fun ω => (ω.1, ω.2.2)
  have me : (ν.mean fun ω => e ω.1) = μ.mean e := by simpa using marg fun a _ => e a
  have m0 : 0 ≤ μ.mean e := sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (e0 a)
  have d := k1_parties ν (fun ω => P ω.1) (·.2.1) (·.2.2) (fun ω => H' ω.1) S (fun ω x k => by
    by_contra ne; exact k (by simp [S, ne])) (fun ω => mine ω.1) (fun ω => numA ω.1) fun ω => numC ω.1
  have aA := k1_alpha_by ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) (fun b => e0 b.1) hid
    (fun b => mine b.1) fun b => inA b.1 b.2
  have aC := k1_alpha_by ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) (fun b => e0 b.1) hid
    (fun b c => ¬ mine b.1 c) fun b => inC b.1 b.2
  have ou := k1_out ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) hid fun b => out b.1
  have ev := (abs_le.1 (k1_events ν (fun ω => P ω.1) (·.2.1) (·.2.2) (fun ω => H' ω.1)
    fun ω l w => ∃ i, out ω.1 l w i ∈ S ω).2).2
  simp only [z, me] at aA aC ou
  rw [← marg]
  have mono : (ν.mean fun ω => (P ω.1).pr ω.2.1 (H' ω.1) fun l w => ∃ i, Tg ω.1 (out ω.1 l w i) (ω.2.1 (out ω.1 l w i)))
      ≤ ν.mean fun ω => (P ω.1).pr ω.2.1 (H' ω.1) fun l w => ∃ i, out ω.1 l w i ∈ S ω :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (pr_mono _ _ _ fun l w ⟨i, k⟩ => ⟨i, by simp [S, k]⟩) (ν.nonneg ω)
  refine mono.trans ((Real.sqrt_le_sqrt_iff (by positivity)).1 ?_)
  have dA := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left aA (Nat.cast_nonneg DA))
  have dC := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left aC (Nat.cast_nonneg DC))
  have o2 := Real.sqrt_le_sqrt ou
  rw [← mul_assoc, Real.sqrt_mul (show (0 : ℝ) ≤ DA * TA by positivity)] at dA
  rw [← mul_assoc, Real.sqrt_mul (show (0 : ℝ) ≤ DC * l by positivity)] at dC
  rw [Real.sqrt_mul (Nat.cast_nonneg g)] at o2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  linarith

end OracleKit
