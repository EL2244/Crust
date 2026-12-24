import OracleKit.Tree
import Mathlib.GroupTheory.Perm.ViaEmbedding
/-! K1, K2 and K3a. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]

omit [Inhabited M] [Inhabited C] [Fintype X] in
theorem query_on {O : X → Y} {inp : M → Fin n → Option X} {v : St Y M n T → ℂ} {p : ℕ → M → Prop}
    (h : On (fun w => p w.1 w.2.1) v) :
    On (fun w => wid (inp w.2.1) ≤ w.1 ∧ p (w.1 - wid (inp w.2.1)) w.2.1) (query O inp v) := fun w z => by
  unfold query at z
  split_ifs at z with a
  exacts [⟨a, h _ z⟩, absurd rfl z]
omit [Inhabited M] [Inhabited C] in
theorem kraus_con (O H' : X → Y) (o : Op X Y M C n T) (e : o.Out) (v : St Y M n T → ℂ) : nm (o.kraus O H' e v) ≤ nm v := by
  rw [← pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero, ← kraus_iso O H' o v]
  exact single_le_sum (f := fun e => nm (o.kraus O H' e v) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e)
theorem nm_sub {B : Type} [Fintype B] (u v : B → ℂ) : nm (u - v) ≤ nm u + nm v := by
  unfold nm; rw [WithLp.toLp_sub]; exact norm_sub_le _ _
theorem sum_sqrt_cs (N : ℕ) {a : ℕ → ℝ} (a0 : ∀ i, 0 ≤ a i) : ∑ i ∈ range N, √(a i) ≤ √(N * ∑ i ∈ range N, a i) := by
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
  simp [Real.sq_sqrt (a0 _)]

/-- K1 for fixed oracles. The errors are grouped by a height ht of the number of rounds and the counter. -/
theorem drift (P : Prog X Y M C n T) {HL HR : X → Y} (H' : X → Y) {S : Finset X} (agree : ∀ x ∉ S, HL x = HR x) {D : ℕ}
    (depth : P.Depth D) (ht : ℕ → ℕ → ℕ) (N : ℕ) (mono : ∀ r c r' c', r ≤ r' → c ≤ c' → ht r c ≤ ht r' c')
    (up : ∀ r c c', c < c' → ht r c < ht (r + 1) c') (top : ∀ r c, r < D → c < T → ht r c < N) :
    P.gap HL HR H' ≤ 4 * (N * P.hits HR H' S) := by
  let cost : ℕ → Cfg X Y M C n T → Op X Y M C n T → ℝ := fun γ c o =>
    4 * wt (fun w => o.Hits S w ∧ ht c.rounds w.1 = γ) (c.ψ HR H')
  have c0 : ∀ γ c o, 0 ≤ cost γ c o := fun _ _ _ => mul_nonneg (by norm_num) (wt_nonneg _ _)
  have g := Prog.groups (g := fun c => nm (c.ψ HL H' - c.ψ HR H') ^ 2) (range N)
    (fun c b => ∃ y : ℕ → St Y M n T → ℂ, c.ψ HL H' - c.ψ HR H' = ∑ γ ∈ range N, y γ ∧
      ∀ γ, On (fun w => γ < ht c.rounds w.1) (y γ) ∧ nm (y γ) ^ 2 ≤ b γ) cost c0 (fun _ => sq_nonneg _)
    (fun c b ⟨y, _, h⟩ γ _ => (sq_nonneg _).trans (h γ).2)
    (fun c b ⟨y, e, h⟩ => by
      rw [Real.sqrt_sq (nm_nonneg _), e]
      exact (nm_sum _ _).trans (sum_le_sum fun γ _ => Real.le_sqrt_of_sq_le (h γ).2))
    (fun c o b dp ⟨y, hy, h⟩ => ?_) P .start (fun _ => 0) depth
    ⟨fun _ => 0, by simp [Cfg.start], fun _ => ⟨fun _ z => absurd rfl z, by simp [nm_zero]⟩⟩
  · simp only [zero_add] at g
    have s0 : ∀ γ, 0 ≤ P.sum (cost γ) (fun _ => 0) .start := fun γ => Prog.sum_nonneg (c0 γ) (fun _ => le_rfl) _ _
    refine (Real.sqrt_le_sqrt_iff (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun γ _ => s0 γ))).1
      (g.trans (sum_sqrt_cs N s0)) |>.trans ?_
    rw [mul_left_comm, ← Prog.sum_sum, Prog.hits, Prog.nodes, ← Prog.sum_mul 4]
    refine mul_le_mul_of_nonneg_left (Prog.sum_mono (fun c o => ?_) (fun _ => by simp) _ _) (Nat.cast_nonneg _)
    simp only [cost, ← mul_sum, wt]
    rw [sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (by norm_num)
    by_cases a : o.Hits S w <;> simp [a]
    split_ifs <;> simp
  set OL := merge c.rel H' HL
  set OR := merge c.rel H' HR
  let z : ℕ → St Y M n T → ℂ := fun γ => cut (fun w => o.Hits S w ∧ ht c.rounds w.1 = γ) (c.ψ HR H')
  let y' : o.Out → ℕ → St Y M n T → ℂ := fun e γ =>
    o.kraus OL H' e (y γ) + (o.kraus OL H' e (z γ) - o.kraus OR H' e (z γ))
  have carry : ∀ e γ, On (fun w => γ < ht (c.next o e).rounds w.1) (o.kraus OL H' e (y γ)) := fun e γ w ne => by
    have r : c.rounds ≤ (c.next o e).rounds := by cases o <;> simp [Cfg.next]
    by_contra n
    have : On (fun u => (w.1 : ℕ) + 1 ≤ u.1) (y γ) := fun u a => by
      by_contra k
      exact n (((h γ).1 u a).trans_le (mono _ _ _ _ r (by omega)))
    have := kraus_cnt OL H' o e this w ne
    omega
  have dec : ∀ e, o.kraus OL H' e (c.ψ HR H') - o.kraus OR H' e (c.ψ HR H')
      = ∑ γ ∈ range N, (o.kraus OL H' e (z γ) - o.kraus OR H' e (z γ)) →
      (c.next o e).ψ HL H' - (c.next o e).ψ HR H' = ∑ γ ∈ range N, y' e γ := fun e k => by
    have := congrArg (o.lin OL H' e) hy
    rw [map_sub, map_sum] at this
    rw [sum_add_distrib, ← k]
    exact (by simp [Op.lin, Cfg.next, OL, OR] : _ = _ + _).trans (congrArg (· + _) this)
  have tot : ∀ γ, ∑ e, nm (o.kraus OL H' e (y γ)) ^ 2 ≤ b γ := fun γ => (kraus_iso _ _ _ _).trans_le (h γ).2
  by_cases r : o.IsRound
  swap
  · have same : ∀ e v, o.kraus OL H' e v = o.kraus OR H' e v := fun e v => by
      cases o <;> first | rfl | exact (r trivial).elim
    refine ⟨fun e γ => nm (y' e γ) ^ 2, fun e => ⟨y' e, dec e (by simp [same]), fun γ => ⟨?_, le_rfl⟩⟩, fun γ _ => ?_⟩
    · simpa [y', same] using carry e γ
    · simpa [y', same] using (tot γ).trans (le_add_of_nonneg_right (c0 γ c o))
  obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by cases o <;> first | exact ⟨_, rfl⟩ | exact r.elim
  have pos : ∀ w : St Y M n T, (Op.round inp : Op X Y M C n T).Hits S w → 0 < wid (inp w.2.1) := fun w ⟨_, j, x, _, a⟩ =>
    card_pos.2 ⟨j, by simp [a]⟩
  have zon : ∀ γ, On (fun w => ht c.rounds w.1 = γ ∧ 0 < wid (inp w.2.1)) (z γ) := fun γ w a =>
    ⟨(cut_on _ _ w a).2, pos w (cut_on _ _ w a).1⟩
  have new : ∀ γ, On (fun w => wid (inp w.2.1) ≤ w.1 ∧ ht c.rounds (w.1 - wid (inp w.2.1)) = γ ∧ 0 < wid (inp w.2.1))
      (query OL inp (z γ) - query OR inp (z γ)) := fun γ w a => by
    by_cases k : query OL inp (z γ) w = 0
    · exact query_on (p := fun k m => ht c.rounds k = γ ∧ 0 < wid (inp m)) (O := OR) (zon γ) w fun k' => a (by simp [k, k'])
    · exact query_on (p := fun k m => ht c.rounds k = γ ∧ 0 < wid (inp m)) (zon γ) w k
  refine ⟨fun e γ => nm (y' e γ) ^ 2, fun e => ⟨y' e, dec e ?_, fun γ => ⟨fun w a => ?_, le_rfl⟩⟩, fun γ _ => ?_⟩
  · cases e
    · simp [Op.kraus]
    funext w
    simp only [Op.kraus, query, Finset.sum_apply, Pi.sub_apply, z, cut]
    split_ifs with a
    swap; · simp
    by_cases k : ∃ j, ∃ x ∈ S, inp w.2.1 j = some x
    · have f : (w.1 : ℕ) - wid (inp w.2.1) + wid (inp w.2.1) ≤ T := by omega
      have p := pos (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2) ⟨f, k⟩
      rw [sum_eq_single_of_mem (ht c.rounds (w.1 - wid (inp w.2.1))) (mem_range.2 (top _ _ (dp trivial) (by
        dsimp only at p; omega))) fun γ _ ne => by simp [ne.symm]]
      simp [Op.Hits, Fits, f, k]
    · have : ∀ j, (inp w.2.1 j).elim 0 OL = (inp w.2.1 j).elim 0 OR := fun j => by
        cases a : inp w.2.1 j with
        | none => rfl
        | some x => simp only [Option.elim, OL, OR, merge, agree x fun m => k ⟨j, x, m, a⟩]
      simp [Op.Hits, k, this]
  · cases e
    · exact carry _ γ w (by simpa [y', Op.kraus] using a)
    · by_cases k : query OL inp (y γ) w = 0
      · obtain ⟨a1, a2, a3⟩ := new γ w fun k' => a (by simp only [y', Op.kraus, Pi.add_apply, k, k', add_zero])
        exact a2 ▸ up _ _ _ (by omega)
      · exact carry true γ w k
  · have t := tot γ
    rw [Fintype.sum_bool] at t ⊢
    simp only [y', Op.kraus, sub_self, add_zero] at t ⊢
    rw [nm_disj (Q := fun w => ht c.rounds (w.1 - wid (inp w.2.1)) = γ)
      (fun w a => (query_on (p := fun k _ => γ < ht c.rounds k) (h γ).1 w a).2.ne') fun w a => (new γ w a).2.1]
    have := pow_le_pow_left₀ (nm_nonneg _) ((nm_sub _ _).trans (add_le_add
      (kraus_con OL H' (.round inp : Op X Y M C n T) true (z γ)) (kraus_con OR H' (.round inp : Op X Y M C n T) true (z γ)))) 2
    simp only [Op.kraus] at this
    simp only [cost, wt_eq]
    linarith

section k1
variable {Ω Z : Type} [Fintype Ω] [Fintype Z] (μ : Dist Ω) {D : ℕ}
theorem pr_nonneg (A : Ω → Prop) : 0 ≤ μ.pr A := sum_nonneg fun ω _ => by split_ifs; exacts [μ.nonneg ω, le_rfl]
theorem mean_fib (z : Ω → Z) (f : Ω → ℝ) : μ.mean f = ∑ a, ∑ ω with z ω = a, μ.p ω * f ω := (sum_fiberwise _ _ _).symm
/-- The union bound over a list of inputs. -/
theorem hit_le (A : Ω → Prop) (S : Ω → Finset X) (i : Fin n → Option X) {b : ℝ} (h : ∀ x, μ.pr (fun ω => A ω ∧ x ∈ S ω) ≤ b) :
    μ.pr (fun ω => A ω ∧ ∃ j, ∃ x ∈ S ω, i j = some x) ≤ b * wid i := by
  have : μ.pr (fun ω => A ω ∧ ∃ j, ∃ x ∈ S ω, i j = some x)
      ≤ ∑ j with i j ≠ none, μ.pr fun ω => A ω ∧ ∃ x ∈ S ω, i j = some x := by
    simp only [Dist.pr]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have n := μ.nonneg ω
    split_ifs with k
    · obtain ⟨a, j, x, m, k⟩ := k
      refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> simp [n]) (mem_filter.2 ⟨mem_univ j, by simp [k]⟩))
      exact (if_pos ⟨a, x, m, k⟩).ge
    · exact sum_nonneg fun _ _ => by split_ifs <;> simp [n]
  refine this.trans ((sum_le_card_nsmul _ _ b fun j m => ?_).trans_eq (by simp [wid, mul_comm]))
  obtain ⟨x, k⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 m).2
  simpa [k] using h x
theorem k1_dist (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (depth : ∀ ω, (P ω).Depth D) :
    √(μ.mean fun ω => (P ω).gap (HL ω) (HR ω) (H' ω))
      ≤ 2 * √(min D T * μ.mean fun ω => (P ω).hits (HR ω) (H' ω) (S ω)) := by
  have : ∀ ω, (P ω).gap (HL ω) (HR ω) (H' ω) ≤ 4 * (min D T * (P ω).hits (HR ω) (H' ω) (S ω)) := fun ω => by
    rcases le_total D T with a | a
    · rw [min_eq_left a]
      exact drift _ _ (agree ω) (depth ω) (fun r _ => r) D (fun _ _ _ _ a _ => a) (fun _ _ _ _ => Nat.lt_succ_self _)
        fun _ _ a _ => a
    · rw [min_eq_right a]
      exact drift _ _ (agree ω) (depth ω) (fun _ c => c) T (fun _ _ _ _ _ a => a) (fun _ _ _ a => a) fun _ _ _ a => a
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Dist.mean, mul_sum]
  exact sum_le_sum fun ω _ => (mul_le_mul_of_nonneg_left (this ω) (μ.nonneg ω)).trans_eq (by ring)
theorem k1_events (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (E : Ω → C → St Y M n T → Prop) :
    Near (μ.mean fun ω => (P ω).pr (HL ω) (H' ω) (E ω)) (μ.mean fun ω => (P ω).pr (HR ω) (H' ω) (E ω))
      √(μ.mean fun ω => (P ω).gap (HL ω) (HR ω) (H' ω)) := by
  have m : ∀ H : Ω → X → Y, μ.mean (fun ω => (P ω).sum (fun _ _ => 0) (fun c => nm (c.ψ (H ω) (H' ω)) ^ 2) .start) = 1 := fun H => by
    have : ∀ ω, (P ω).sum (fun _ _ => 0) (fun c => nm (c.ψ (H ω) (H' ω)) ^ 2) .start = 1 := fun ω => by
      simpa [Prog.pr, Prog.leaves, wt, nm_sq] using (P ω).pr_true (H ω) (H' ω)
    simp [Dist.mean, this, μ.total]
  exact near_of_dist μ P (fun _ => .start) (fun ω c => c.ψ (HL ω) (H' ω)) (fun ω c => c.ψ (HR ω) (H' ω))
    (fun ω c => E ω c.lab) (m HL) (m HR)
theorem k1_alpha (z : Ω → Z) (P : Z → Prog X Y M C n T) (HR H' : Z → X → Y) (S : Ω → Finset X) (e : Z → ℝ)
    (e0 : ∀ a, 0 ≤ e a) (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e a * μ.pr (z · = a)) :
    (μ.mean fun ω => (P (z ω)).hits (HR (z ω)) (H' (z ω)) (S ω)) ≤ T * μ.mean fun ω => e (z ω) := by
  rw [mean_fib μ z, mean_fib μ z fun ω => e (z ω), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have b := mul_le_mul_of_nonneg_left ((P a).budget (HR a) (H' a)) (mul_nonneg (e0 a) (pr_nonneg μ (z · = a)))
  have e1 : ∑ ω with z ω = a, μ.p ω * e (z ω) = e a * μ.pr (z · = a) := by
    rw [Dist.pr, ← sum_filter, mul_sum]
    exact sum_congr (by congr) fun ω m => by rw [(mem_filter.1 m).2, mul_comm]
  rw [e1, mul_comm (T : ℝ), sum_congr rfl fun ω m => by rw [(mem_filter.1 m).2]]
  refine le_trans ?_ b
  simp only [Prog.hits, Prog.nodes, ← Prog.sum_mul, ← Prog.sum_sum]
  refine Prog.sum_mono (fun c o => ?_) (fun _ => by simp) _ _
  cases o with
  | round inp =>
    simp only [wt, mul_sum]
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
/-- In world R, g outputs meet S with probability at most ge. -/
theorem k1_out (z : Ω → Z) (P : Z → Prog X Y M C n T) (HR H' : Z → X → Y) (S : Ω → Finset X) (e : Z → ℝ)
    (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e a * μ.pr (z · = a)) {g : ℕ}
    (out : Z → C → St Y M n T → Fin g → X) :
    (μ.mean fun ω => (P (z ω)).pr (HR (z ω)) (H' (z ω)) fun l w => ∃ i, out (z ω) l w i ∈ S ω)
      ≤ g * μ.mean fun ω => e (z ω) := by
  rw [mean_fib μ z, mean_fib μ z fun ω => e (z ω), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have e1 : ∑ ω with z ω = a, μ.p ω * e (z ω) = e a * μ.pr (z · = a) := by
    rw [Dist.pr, ← sum_filter, mul_sum]
    exact sum_congr (by congr) fun ω m => by rw [(mem_filter.1 m).2, mul_comm]
  rw [e1, ← mul_one (g * _ : ℝ), ← (P a).pr_true (HR a) (H' a), sum_congr rfl fun ω m => by rw [(mem_filter.1 m).2]]
  simp only [Prog.pr, Prog.leaves, ← Prog.sum_mul, ← Prog.sum_sum]
  refine Prog.sum_mono (fun _ _ => by simp) (fun c => ?_) _ _
  simp only [wt, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  have := hit_le μ (fun ω => z ω = a) S (fun i => some (out a c.lab w i)) (hid a)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right this (sq_nonneg ‖c.ψ (HR a) (H' a) w‖)).trans_eq ?_)
  · rw [Dist.pr, sum_mul, sum_filter]
    exact sum_congr rfl fun ω _ => by by_cases k : z ω = a <;> simp [k]
  · simp [wid]; exact Or.inl (mul_comm _ _)
end k1

section cell
variable (J : Y → Prop)
/-- The density of J. -/
def dens : ℝ := #{y | J y} / Fintype.card Y
/-- The uniform distribution outside J, or on all values if there are none. -/
def outside (r : Y) : ℝ := if ∀ y, J y then 1 / Fintype.card Y else if J r then 0 else 1 / #{y | ¬ J y}
/-- The joint law of H_L(x) and H_R(x). -/
def joint (l r : Y) : ℝ := (if J l then outside J r else if l = r then 1 else 0) / Fintype.card Y
theorem outside_nonneg (r : Y) : 0 ≤ outside J r := by unfold outside; split_ifs <;> positivity
theorem joint_nonneg (l r : Y) : 0 ≤ joint J l r := by
  have := outside_nonneg J r
  unfold joint; split_ifs <;> positivity
theorem outside_sum : ∑ r, outside J r = 1 := by
  unfold outside
  split_ifs with k
  · simp
  · obtain ⟨y, k⟩ := not_forall.1 k
    have : (#{y | ¬ J y} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨y, by simpa using k⟩).ne'
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one_div, div_self this]
theorem joint_fst (l : Y) : ∑ r, joint J l r = 1 / Fintype.card Y := by
  simp only [joint, ← sum_div]
  split_ifs <;> simp [outside_sum]
theorem joint_in (r : Y) : ∑ l, (if J l then joint J l r else 0) = dens J * outside J r := by
  rw [← sum_filter, sum_congr rfl fun l m => by rw [joint, if_pos (mem_filter.1 m).2]]
  simp [dens]; ring
theorem joint_snd (r : Y) : ∑ l, joint J l r = outside J r := by
  have c : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have s : (#{y | J y} : ℝ) + #{y | ¬ J y} = Fintype.card Y := by exact_mod_cast card_filter_add_card_filter_not J
  have : ∀ l, joint J l r = (if J l then joint J l r else 0) + if l = r then (if J r then 0 else 1 / Fintype.card Y : ℝ) else 0 :=
    fun l => by by_cases a : J l <;> by_cases b : l = r <;> simp_all [joint]
  rw [sum_congr rfl fun l _ => this l, sum_add_distrib, joint_in, sum_ite_eq', if_pos (mem_univ _), dens, outside]
  split_ifs with a b b
  · simp [a, c]
  · exact absurd (a r) b
  · simp
  · have : (#{y | ¬ J y} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨r, by simpa using b⟩).ne'
    field_simp; linarith
end cell

theorem pr_mono (P : Prog X Y M C n T) (H H' : X → Y) {E E' : C → St Y M n T → Prop} (h : ∀ l w, E l w → E' l w) :
    P.pr H H' E ≤ P.pr H H' E' := Prog.sum_mono (fun _ _ => le_rfl) (fun c => by
  simp only [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_mono fun w _ => h _ w) 2) _ _
omit [Inhabited M] [Inhabited C] in
/-- The joint law of (z, H_L, H_R) in the proof of K2. -/
theorem search_coupling {Z : Type} [Fintype Z] (μ : Dist Z) (Tg : Z → X → Y → Prop) (e : Z → ℝ) (e0 : ∀ a, 0 ≤ e a)
    (thin : ∀ a x, Thin (Tg a x) (e a)) : ∃ ν : Dist (Z × (X → Y) × (X → Y)),
    (∀ f : Z → (X → Y) → ℝ, (ν.mean fun ω => f ω.1 ω.2.1) = μ.mean fun a => 𝔼 H, f a H) ∧
    ∀ (b : Z × (X → Y)) x, ν.pr (fun ω => (ω.1, ω.2.2) = b ∧ x ∈ ({x | Tg ω.1 x (ω.2.1 x) ∨ ω.2.1 x ≠ ω.2.2 x} : Finset X))
      ≤ e b.1 * ν.pr fun ω => (ω.1, ω.2.2) = b := by
  have c : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have ps : ∀ f : X → Y → ℝ, ∑ G : X → Y, ∏ x, f x (G x) = ∏ x, ∑ y, f x y := fun f => by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have fst : ∀ a (H : X → Y), ∑ G : X → Y, ∏ x, joint (Tg a x) (H x) (G x) = 1 / Fintype.card (X → Y) := fun a H => by
    rw [ps fun x => joint (Tg a x) (H x)]; simp [joint_fst]
  let ν : Dist (Z × (X → Y) × (X → Y)) := ⟨fun ω => μ.p ω.1 * ∏ x, joint (Tg ω.1 x) (ω.2.1 x) (ω.2.2 x),
    fun ω => mul_nonneg (μ.nonneg _) (prod_nonneg fun _ _ => joint_nonneg _ _ _), by
      simp only [Fintype.sum_prod_type, ← mul_sum, fst]
      simp [μ.total]⟩
  have marg : ∀ f : Z → (X → Y) → ℝ, (ν.mean fun ω => f ω.1 ω.2.1) = μ.mean fun a => 𝔼 H, f a H := fun f => by
    simp only [Dist.mean, ν, Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul, fst, expect_eq_sum_div_card, card_univ]
    exact sum_congr rfl fun a _ => by rw [one_div_mul_eq_div]
  let S : Z × (X → Y) × (X → Y) → Finset X := fun ω => {x | Tg ω.1 x (ω.2.1 x) ∨ ω.2.1 x ≠ ω.2.2 x}
  let z : Z × (X → Y) × (X → Y) → Z × (X → Y) := fun ω => (ω.1, ω.2.2)
  have hid : ∀ b x, ν.pr (fun ω => z ω = b ∧ x ∈ S ω) ≤ e b.1 * ν.pr (z · = b) := fun ⟨a, G⟩ x => by
    have fib : ∀ q : Z × (X → Y) × (X → Y) → Prop, ν.pr (fun ω => z ω = (a, G) ∧ q ω)
        = μ.p a * ∑ H, if q (a, H, G) then ∏ x, joint (Tg a x) (H x) (G x) else 0 := fun q => by
      simp only [Dist.pr, Fintype.sum_prod_type, z, Prod.mk.injEq, and_assoc, ite_and, ν]
      rw [Fintype.sum_eq_single a fun _ ne => by simp [ne], mul_sum]
      exact sum_congr rfl fun H _ => by simp
    have f2 := fib fun _ => True
    simp only [and_true, if_true] at f2
    rw [fib, f2, mul_left_comm, ps fun x l => joint (Tg a x) l (G x)]
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg a)
    have : ∀ H : X → Y, (if x ∈ S (a, H, G) then ∏ x, joint (Tg a x) (H x) (G x) else 0)
        = ∏ x', if x' = x then (if Tg a x' (H x') then joint (Tg a x') (H x') (G x') else 0)
          else joint (Tg a x') (H x') (G x') := fun H => by
      by_cases t : Tg a x (H x)
      · rw [if_pos (by simp [S, t])]
        exact prod_congr rfl fun x' _ => by
          by_cases k : x' = x
          · subst k; simp [t]
          · simp [k]
      · refine Eq.trans ?_ (prod_eq_zero (mem_univ x) (by simp [t])).symm
        split_ifs with k
        exacts [prod_eq_zero (mem_univ x) (by simp [joint, t, show H x ≠ G x by simpa [S, t] using k]), rfl]
    refine le_trans (le_of_eq (sum_congr rfl fun H _ => by convert this H)) ?_
    rw [ps fun x' l => if x' = x then (if Tg a x' l then joint (Tg a x') l (G x') else 0) else joint (Tg a x') l (G x'),
      ← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_univ x), ← mul_assoc]
    simp only [if_true, joint_in, joint_snd]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_iff₀ c).2 (thin a x)) (outside_nonneg _ _))
      (le_of_eq (prod_congr rfl fun x' m => by simp [(mem_erase.1 m).1, joint_snd])) (prod_nonneg fun x' _ =>
        sum_nonneg fun _ _ => by split_ifs <;> simp [joint_nonneg]) (mul_nonneg (e0 a) (outside_nonneg _ _))
  exact ⟨ν, marg, hid⟩
theorem k2 {Z : Type} [Fintype Z] (μ : Dist Z) (P : Z → Prog X Y M C n T) (H' : Z → X → Y) {D g : ℕ}
    (depth : ∀ a, (P a).Depth D) (Tg : Z → X → Y → Prop) (e : Z → ℝ) (e0 : ∀ a, 0 ≤ e a) (thin : ∀ a x, Thin (Tg a x) (e a))
    (out : Z → C → St Y M n T → Fin g → X) :
    (μ.mean fun a => 𝔼 H, (P a).pr H (H' a) fun l w => ∃ i, Tg a (out a l w i) (H (out a l w i)))
      ≤ (2 * √(min D T * T) + √g) ^ 2 * μ.mean e := by
  obtain ⟨ν, marg, hid⟩ := search_coupling μ Tg e e0 thin
  let S : Z × (X → Y) × (X → Y) → Finset X := fun ω => {x | Tg ω.1 x (ω.2.1 x) ∨ ω.2.1 x ≠ ω.2.2 x}
  let z : Z × (X → Y) × (X → Y) → Z × (X → Y) := fun ω => (ω.1, ω.2.2)
  have me : (ν.mean fun ω => e ω.1) = μ.mean e := by simpa using marg fun a _ => e a
  have m0 : 0 ≤ μ.mean e := sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (e0 a)
  have d := k1_dist ν (fun ω => P ω.1) (·.2.1) (·.2.2) (fun ω => H' ω.1) S (fun ω x k => by
    by_contra ne; exact k (by simp [S, ne])) fun ω => depth ω.1
  have al := k1_alpha ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) (fun b => e0 b.1) hid
  have ou := k1_out ν z (fun b => P b.1) (·.2) (fun b => H' b.1) S (fun b => e b.1) hid fun b => out b.1
  have ev := (abs_le.1 (k1_events ν (fun ω => P ω.1) (·.2.1) (·.2.2) (fun ω => H' ω.1)
    fun ω l w => ∃ i, out ω.1 l w i ∈ S ω).2).2
  simp only [z, me] at al ou
  rw [← marg]
  have mono : (ν.mean fun ω => (P ω.1).pr ω.2.1 (H' ω.1) fun l w => ∃ i, Tg ω.1 (out ω.1 l w i) (ω.2.1 (out ω.1 l w i)))
      ≤ ν.mean fun ω => (P ω.1).pr ω.2.1 (H' ω.1) fun l w => ∃ i, out ω.1 l w i ∈ S ω :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (pr_mono _ _ _ fun l w ⟨i, k⟩ => ⟨i, by simp [S, k]⟩) (ν.nonneg ω)
  refine mono.trans ((Real.sqrt_le_sqrt_iff (by positivity)).1 ?_)
  have d2 := d.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left al (Nat.cast_nonneg _))) zero_le_two)
  have o2 := Real.sqrt_le_sqrt ou
  rw [← mul_assoc, Real.sqrt_mul (by positivity)] at d2
  rw [Real.sqrt_mul (by positivity)] at o2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  linarith

section keyed
variable {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] {U D : ℕ} (row : K × Ms ↪ X)
  (P : (Fin U → Ms → Y) → Prog X Y M C n T) (G : (Fin U → Ms → Y) → X → Y)
omit [AddCommGroup Y] in
/-- The merged function of two uniform functions is uniform. -/
theorem merge_mean [Nonempty Y] (Z : Finset X) (f : (X → Y) → ℝ) : 𝔼 H, 𝔼 H', f (merge Z H' H) = 𝔼 H, f H := by
  let e : (X → Y) × (X → Y) ≃ (X → Y) × (X → Y) := Function.Involutive.toPerm (fun q => (merge Z q.2 q.1, merge Z q.1 q.2))
    fun q => by ext x <;> simp only [merge] <;> split_ifs <;> rfl
  rw [← expect_product', univ_product_univ, Fintype.expect_equiv e (fun q => f (merge Z q.2 q.1)) (fun q => f q.1) fun _ => rfl,
    ← univ_product_univ, expect_product]
  simp
omit [AddCommGroup Y] in
/-- A uniform function, read at distinct points, is uniform. -/
theorem restrict_mean [Nonempty Y] [DecidableEq X] {I : Type} [Fintype I] [DecidableEq I] (j : I → X) (ji : Function.Injective j) (f : (I → Y) → ℝ) :
    𝔼 H : X → Y, f (H ∘ j) = 𝔼 g, f g := by
  let e : (X → Y) × (I → Y) ≃ (X → Y) × (I → Y) := Function.Involutive.toPerm
    (fun q => (Function.extend j q.2 q.1, q.1 ∘ j)) fun q => by
      ext x
      · by_cases k : ∃ i, j i = x
        · obtain ⟨i, rfl⟩ := k; simp [ji.extend_apply]
        · simp [Function.extend_apply' _ _ _ k]
      · simp [ji.extend_apply]
  have := Fintype.expect_equiv e (fun q => f (q.1 ∘ j)) (fun q => f q.2) fun _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at this
  simpa using this
theorem keys_collide (K : Type) [Fintype K] [Nonempty K] (U : ℕ) :
    𝔼 k : Fin U → K, (if Function.Injective k then 0 else 1 : ℝ) ≤ U ^ 2 / (2 * Fintype.card K) := by
  have c : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have pair : ∀ u u' : Fin U, u < u' → 𝔼 k : Fin U → K, (if k u = k u' then 1 else 0 : ℝ) = 1 / Fintype.card K := fun u u' lt => by
    have := restrict_mean (X := Fin U) (Y := K) ![u, u'] (by
      intro a b; fin_cases a <;> fin_cases b <;> simp [lt.ne, lt.ne']) fun g => if g 0 = g 1 then 1 else 0
    have two : 𝔼 g : Fin 2 → K, (if g 0 = g 1 then 1 else 0 : ℝ) = 1 / Fintype.card K := by
      rw [Fintype.expect_equiv (finTwoArrowEquiv K) (fun g => if g 0 = g 1 then (1 : ℝ) else 0) (fun q => if q.1 = q.2 then (1 : ℝ) else 0) fun _ => rfl,
        ← univ_product_univ, expect_product]
      simp [expect_eq_sum_div_card]
    exact this.trans two
  have : ∀ k : Fin U → K, (if Function.Injective k then 0 else 1 : ℝ)
      ≤ ∑ u' : Fin U, ∑ u ∈ Iio u', if k u = k u' then 1 else 0 := fun k => by
    have n : ∀ u', (0 : ℝ) ≤ ∑ u ∈ Iio u', if k u = k u' then 1 else 0 := fun _ => sum_nonneg fun _ _ => by positivity
    split_ifs with i
    · exact sum_nonneg fun _ _ => n _
    obtain ⟨u, u', lt, e⟩ : ∃ u u', u < u' ∧ k u = k u' := by
      obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 i
      exact (lt_or_gt_of_ne ne).elim (⟨a, b, ·, e⟩) (⟨b, a, ·, e.symm⟩)
    exact le_trans (le_trans (if_pos e).ge (single_le_sum (f := fun u => if k u = k u' then (1 : ℝ) else 0)
      (fun _ _ => by positivity) (mem_Iio.2 lt))) (single_le_sum (fun i _ => n i) (mem_univ u'))
  refine (expect_le_expect fun k _ => this k).trans ?_
  simp only [expect_sum_comm]
  rw [sum_congr rfl fun u' _ => sum_congr rfl fun u m => pair u u' (mem_Iio.1 m)]
  simp only [sum_const, Fin.card_Iio, nsmul_eq_mul, ← sum_mul]
  have : ∑ i : Fin U, ((i : ℕ) : ℝ) ≤ U ^ 2 / 2 := by
    rw [Fin.sum_univ_eq_sum_range fun i => (i : ℝ)]
    clear this pair
    induction U with
    | zero => simp
    | succ U ih => rw [sum_range_succ]; push_cast; nlinarith [ih]
  rw [mul_one_div, ← div_div]
  exact div_le_div_of_nonneg_right this c.le
omit [Inhabited M] [Inhabited C] in
theorem rows_hidden (b : (Fin U → Ms → Y) × (X → Y)) (x : X) :
    (unif ((Fin U → K) × (X → Y) × (X → Y))).pr (fun ω => (rows row ω.1 ω.2.2, ω.2.1) = b ∧ x ∈ rowSet row ω.1)
      ≤ U / Fintype.card K * (unif ((Fin U → K) × (X → Y) × (X → Y))).pr fun ω => (rows row ω.1 ω.2.2, ω.2.1) = b := by
  let Ω := (Fin U → K) × (X → Y) × (X → Y)
  let z : Ω → (Fin U → Ms → Y) × (X → Y) := fun ω => (rows row ω.1 ω.2.2, ω.2.1)
  have hid : ∀ b x, (unif Ω).pr (fun ω => z ω = b ∧ x ∈ rowSet row ω.1) ≤ U / Fintype.card K * (unif Ω).pr (z · = b) :=
    fun b x => by
    by_cases k : ∃ q, row q = x
    swap
    · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => if_neg fun a => k ?_)) (mul_nonneg (by positivity) (pr_nonneg _ _))
      obtain ⟨u, m, e⟩ := (mem_filter.1 a.2).2
      exact ⟨_, e⟩
    obtain ⟨⟨k0, m0⟩, rfl⟩ := k
    have sym : ∀ u k1, (unif Ω).pr (fun ω => z ω = b ∧ ω.1 u = k0) = (unif Ω).pr fun ω => z ω = b ∧ ω.1 u = k1 := fun u k1 => by
      let σ : Equiv.Perm X := Equiv.Perm.viaEmbedding ((Equiv.swap k0 k1).prodCongr (Equiv.refl Ms)) row
      refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (Equiv.swap k0 k1)).prodCongr
        ((Equiv.refl _).prodCongr (σ.arrowCongr (Equiv.refl Y)))) _ _ fun ω => ?_
      have : rows row (fun u => Equiv.swap k0 k1 (ω.1 u)) (fun x => ω.2.2 (σ.symm x)) = rows row ω.1 ω.2.2 := by
        funext u m
        simp only [rows]
        exact congrArg ω.2.2 (σ.symm_apply_eq.2
          (Equiv.Perm.viaEmbedding_apply ((Equiv.swap k0 k1).prodCongr (Equiv.refl Ms)) row (ω.1 u, m)).symm)
      have e : z (fun u => Equiv.swap k0 k1 (ω.1 u), ω.2.1, fun x => ω.2.2 (σ.symm x)) = z ω := Prod.ext this rfl
      congr 1
      exact propext (and_congr (by rw [← e]; rfl) (by simp [Equiv.swap_apply_eq_iff]))
    have one : ∀ u, (unif Ω).pr (fun ω => z ω = b ∧ ω.1 u = k0) = 1 / Fintype.card K * (unif Ω).pr (z · = b) := fun u => by
      have : ∑ k1, (unif Ω).pr (fun ω => z ω = b ∧ ω.1 u = k1) = (unif Ω).pr (z · = b) :=
        sum_comm.trans (sum_congr rfl fun ω _ => by by_cases a : z ω = b <;> simp [a])
      rw [← this, ← sum_congr rfl fun k1 _ => sym u k1]
      simp
    refine le_trans ?_ ((sum_congr rfl fun u (_ : u ∈ univ) => one u).trans (by simp; ring)).le
    simp only [Dist.pr]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have n := (unif Ω).nonneg ω
    split_ifs with k
    · obtain ⟨u, m, e⟩ := (mem_filter.1 k.2).2
      refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> simp [n]) (mem_univ u))
      exact (if_pos ⟨k.1, (Prod.ext_iff.1 (row.injective e)).1⟩).ge
    · exact sum_nonneg fun _ _ => by split_ifs <;> simp [n]
  exact hid b x
omit [Inhabited M] [Inhabited C] in
theorem unif_three (f : (Fin U → K) → (X → Y) → (X → Y) → ℝ) :
    ((unif ((Fin U → K) × (X → Y) × (X → Y))).mean fun ω => f ω.1 ω.2.1 ω.2.2) = 𝔼 k, 𝔼 H, 𝔼 H', f k H H' := by
  rw [unif_mean, ← univ_product_univ, expect_product]
  exact expect_congr rfl fun k _ => by rw [← univ_product_univ, expect_product]
omit [Inhabited M] [Inhabited C] in
theorem rows_real (f : (Fin U → K) → (Fin U → Ms → Y) → (X → Y) → ℝ) :
    ((unif ((Fin U → K) × (X → Y) × (X → Y))).mean fun ω => f ω.1 (rows row ω.1 ω.2.2) (merge (rowSet row ω.1) ω.2.2 ω.2.1))
      = 𝔼 k, 𝔼 H, f k (rows row k H) H := by
  refine (unif_three fun k H H' => f k (rows row k H') (merge (rowSet row k) H' H)).trans (expect_congr rfl fun k _ => ?_)
  refine Eq.trans ?_ (merge_mean (rowSet row k) _)
  refine expect_congr rfl fun H _ => expect_congr rfl fun H' _ => ?_
  rw [show rows row k (merge (rowSet row k) H' H) = rows row k H' from
    funext₂ fun u m => if_pos (mem_filter.2 ⟨mem_univ _, u, m, rfl⟩)]
theorem k3a (depth : ∀ f, (P f).Depth D) (E : (Fin U → K) → (X → Y) → C → St Y M n T → Prop) :
    Near (𝔼 k, 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E k H))
      (𝔼 k, 𝔼 H, 𝔼 H', (P (rows row k H')).pr H (G (rows row k H')) (E k (merge (rowSet row k) H' H)))
      (2 * √(min D T * T * U / Fintype.card K)) := by
  let Ω := (Fin U → K) × (X → Y) × (X → Y)
  let z : Ω → (Fin U → Ms → Y) × (X → Y) := fun ω => (rows row ω.1 ω.2.2, ω.2.1)
  let m : Ω → X → Y := fun ω => merge (rowSet row ω.1) ω.2.2 ω.2.1
  have hid := rows_hidden (U := U) (Y := Y) row
  have d := k1_dist (unif Ω) (fun ω => P (z ω).1) m (·.2.1) (fun ω => G (z ω).1) (fun ω => rowSet row ω.1)
    (fun ω x k => if_neg k) fun ω => depth _
  have al := k1_alpha (unif Ω) z (fun b => P b.1) (·.2) (fun b => G b.1) (fun ω => rowSet row ω.1)
    (fun _ => U / Fintype.card K) (fun _ => by positivity) hid
  have ev := k1_events (unif Ω) (fun ω => P (z ω).1) m (·.2.1) (fun ω => G (z ω).1) fun ω => E ω.1 (m ω)
  rw [unif_mean fun _ => (U : ℝ) / Fintype.card K, Fintype.expect_const] at al
  have d2 := d.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left al (Nat.cast_nonneg _))) zero_le_two)
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc] at d2
  rw [rows_real row fun k f H => (P f).pr H (G f) (E k H), unif_three fun k H H' => (P (rows row k H')).pr H (G (rows row k H')) (E k (merge (rowSet row k) H' H))] at ev
  exact ⟨ev.1.trans d2, ev.2.trans d2⟩
theorem k3a_ideal (F : (Fin U → Ms → Y) → ℝ) (F0 : ∀ f, 0 ≤ F f) (F1 : ∀ f, F f ≤ 1) :
    |(𝔼 k : Fin U → K, 𝔼 H', F (rows row k H')) - 𝔼 f, F f| ≤ U ^ 2 / (2 * Fintype.card K) := by
  have inj : ∀ k : Fin U → K, Function.Injective k → 𝔼 H', F (rows row k H') = 𝔼 f, F f := fun k i => by
    let j : Fin U × Ms → X := fun q => row (k q.1, q.2)
    have ji : Function.Injective j := fun q q' e => by
      have := Prod.ext_iff.1 (row.injective e); exact Prod.ext (i this.1) this.2
    have := restrict_mean j ji fun g : Fin U × Ms → Y => F (Function.curry g)
    exact this.trans (Fintype.expect_equiv (Equiv.curry _ _ _) _ _ fun _ => rfl)
  have b : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → Fin U → Ms → Y), 0 ≤ 𝔼 i, F (g i) ∧ 𝔼 i, F (g i) ≤ 1 := fun g =>
    ⟨expect_nonneg fun _ _ => F0 _, expect_le univ_nonempty fun _ _ => F1 _⟩
  rw [← Fintype.expect_const (ι := Fin U → K) (𝔼 f, F f), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans (expect_le_expect fun k _ => ?_) (keys_collide K U))
  split_ifs with i
  · simp [inj k i]
  · have := b (rows row k); have := b id
    exact abs_le.2 ⟨by simp only [id] at *; linarith, by simp only [id] at *; linarith⟩
end keyed

end OracleKit
