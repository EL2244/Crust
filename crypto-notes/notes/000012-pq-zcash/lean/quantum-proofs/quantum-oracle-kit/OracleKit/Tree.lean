import OracleKit.Derived
/-! Sums over the tree of histories, the steps as isometries, and (E) and (G) for a tree. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

theorem wt_eq {W : Type} [Fintype W] (E : W → Prop) (v : W → ℂ) : wt E v = nm (cut E v) ^ 2 := (cut_sq E v).symm
theorem wt_nonneg {W : Type} [Fintype W] (E : W → Prop) (v : W → ℂ) : 0 ≤ wt E v := wt_eq E v ▸ sq_nonneg _

section kraus
variable (O H' : X → Y) (o : Op X Y M C n T)
theorem kraus_add (e : o.Out) (u v : St Y M n T → ℂ) : o.kraus O H' e (u + v) = o.kraus O H' e u + o.kraus O H' e v := by
  cases o with
  | act V h => funext w; exact congrFun (mulVec_add (V w.1) (fun x => u (w.1, x)) fun x => v (w.1, x)) w.2
  | round inp =>
    cases e
    · exact cut_add _ _ _
    · funext w; simp only [Op.kraus, query, Pi.add_apply]; split_ifs <;> simp
  | read E f => exact cut_add _ _ _
  | coin => exact smul_add _ _ _
  | call a => simp only [Op.kraus]; split_ifs <;> simp
  | _ => rfl
theorem kraus_smul (e : o.Out) (a : ℂ) (v : St Y M n T → ℂ) : o.kraus O H' e (a • v) = a • o.kraus O H' e v := by
  have c : ∀ P : St Y M n T → Prop, cut P (a • v) = a • cut P v := fun P => by
    funext w; simp only [cut, Pi.smul_apply]; split_ifs <;> simp
  cases o with
  | act V h => funext w; exact congrFun (mulVec_smul (V w.1) a fun x => v (w.1, x)) w.2
  | round inp =>
    cases e
    · exact c _
    · funext w; simp only [Op.kraus, query, Pi.smul_apply]; split_ifs <;> simp
  | read E f => exact c _
  | coin => exact smul_comm _ _ _
  | call a => simp only [Op.kraus]; split_ifs <;> simp
  | _ => rfl
/-- A step as a linear map. -/
def Op.lin (e : o.Out) : (St Y M n T → ℂ) →ₗ[ℂ] (St Y M n T → ℂ) :=
  ⟨⟨o.kraus O H' e, kraus_add O H' o e⟩, kraus_smul O H' o e⟩
theorem query_sq (inp : M → Fin n → Option X) (g : St Y M n T → ℝ) (hg : ∀ c m η η', g (c, m, η) = g (c, m, η'))
    (v : St Y M n T → ℂ) : ∑ w, g w * ‖query O inp v w‖ ^ 2
      = ∑ w, if h : Fits inp w then g (⟨w.1 + wid (inp w.2.1), Nat.lt_succ_of_le h⟩, w.2) * ‖v w‖ ^ 2 else 0 := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm, sum_comm (f := fun c m => ∑ η, dite (Fits inp (c, m, η)) _ _)]
  refine sum_congr rfl fun m _ => ?_
  set k := wid (inp m) with hk
  have l : ∀ c : Fin (T + 1), ∑ η, g (c, m, η) * ‖query O inp v (c, m, η)‖ ^ 2
      = if k ≤ c then ∑ η, g (c, m, η) * ‖v (⟨c - k, by omega⟩, m, η)‖ ^ 2 else 0 := fun c => by
    simp only [query, ← hk]
    split_ifs
    · rw [← Equiv.sum_comp (Equiv.addRight fun j => (inp m j).elim 0 O)]
      refine sum_congr rfl fun η _ => ?_
      rw [hg c m _ η]; simp
    · simp
  have r : ∀ c : Fin (T + 1), (∑ η, if h : Fits inp (c, m, η) then
      g (⟨c + wid (inp m), Nat.lt_succ_of_le h⟩, m, η) * ‖v (c, m, η)‖ ^ 2 else 0)
      = if h : c + k ≤ T then ∑ η, g (⟨c + k, Nat.lt_succ_of_le h⟩, m, η) * ‖v (c, m, η)‖ ^ 2 else 0 := fun c => by
    simp only [Fits, ← hk]; split_ifs <;> simp
  simp only [l, r]
  rw [← sum_filter, ← sum_subset (subset_univ (univ.filter fun c : Fin (T + 1) => c + k ≤ T))
    fun c _ n => dif_neg (by simpa using n)]
  refine sum_bij' (fun c _ => ⟨c - k, by omega⟩) (fun c h => ⟨c + k, Nat.lt_succ_of_le (mem_filter.1 h).2⟩)
    (fun c h => ?_) (fun c h => by simp) (fun c h => ?_) (fun c h => by simp) fun c h => ?_
  all_goals have := (mem_filter.1 h).2
  · simp; omega
  · ext; simp; omega
  · rw [dif_pos (by simp; omega)]
    simp only [Nat.sub_add_cancel this]
/-- The branches of a step form an isometry. -/
theorem kraus_iso (v : St Y M n T → ℂ) : ∑ e, nm (o.kraus O H' e v) ^ 2 = nm v ^ 2 := by
  cases o with
  | act V h =>
    simp only [Op.kraus, univ_unique, sum_singleton]
    rw [nm_fst, nm_fst v]
    refine sum_congr rfl fun c _ => ?_
    have e : star (V c *ᵥ fun u => v (c, u)) ⬝ᵥ (V c *ᵥ fun u => v (c, u)) = star (fun u => v (c, u)) ⬝ᵥ fun u => v (c, u) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
    rwa [dot_self, dot_self, Complex.ofReal_inj] at e
  | round inp =>
    have := query_sq O inp (fun _ => 1) (fun _ _ _ _ => rfl) v
    simp only [one_mul, dite_eq_ite, ← nm_sq, ← cut_sq] at this
    exact (Fintype.sum_bool _).trans (by simp only [Op.kraus]; rw [this, cut_pyth])
  | read E f =>
    simp only [Op.kraus, cut_sq, nm_sq v]
    exact sum_comm.trans (sum_congr rfl fun w _ => by simp)
  | coin E μ =>
    have : ∀ e, nm ((√(μ.p e) : ℂ) • v) ^ 2 = μ.p e * nm v ^ 2 := fun e => by
      simp [nm_sq, mul_pow, Real.sq_sqrt (μ.nonneg e), mul_sum]
    simp only [Op.kraus, this]
    exact (sum_mul _ _ _).symm.trans (by rw [show ∑ e, μ.p e = 1 from μ.total, one_mul])
  | call a =>
    simp only [Op.kraus]
    exact (Fintype.sum_eq_single (H' a) fun y n => by simp [Ne.symm n, nm_zero]).trans (by simp)
  | _ => exact Fintype.sum_unique _
/-- The counter never falls. -/
theorem kraus_cnt (e : o.Out) {v : St Y M n T → ℂ} {k : ℕ} (h : On (fun w => k ≤ w.1) v) :
    On (fun w => k ≤ w.1) (o.kraus O H' e v) := by
  intro w z
  cases o with
  | act V _ => obtain ⟨u, -, a⟩ := exists_ne_zero_of_sum_ne_zero z; exact h (w.1, u) (right_ne_zero_of_mul a)
  | round inp =>
    cases e
    · simp only [Op.kraus] at z; exact (h.cut w z).1
    · simp only [Op.kraus, query] at z
      split_ifs at z
      exacts [(h _ z).trans (Nat.sub_le _ _), absurd rfl z]
  | read E f => simp only [Op.kraus] at z; exact (h.cut w z).1
  | coin => exact h w (right_ne_zero_of_mul z)
  | call a =>
    simp only [Op.kraus] at z
    split_ifs at z
    exacts [h w z, absurd rfl z]
  | _ => exact h w z
/-- How a step moves a weight g on the counter. -/
theorem kraus_weight (g : ℕ → ℝ) (v : St Y M n T → ℂ) (a : ℝ)
    (h : ∀ inp, o = .round inp → a ≤ ∑ w, if Fits inp w then (g w.1 - g (w.1 + wid (inp w.2.1))) * ‖v w‖ ^ 2 else 0)
    (h' : ¬ o.IsRound → a ≤ 0) : a + ∑ e, ∑ w, g w.1 * ‖o.kraus O H' e v w‖ ^ 2 ≤ ∑ w, g w.1 * ‖v w‖ ^ 2 := by
  by_cases r : o.IsRound
  · cases o with
    | round inp =>
      refine (add_le_add (h inp rfl) (Fintype.sum_bool _).le).trans (le_of_eq ?_)
      simp only [Op.kraus]
      rw [query_sq O inp (fun w => g w.1) fun _ _ _ _ => rfl, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      by_cases f : Fits inp w <;> simp [f, cut]; ring
    | _ => exact r.elim
  refine (add_le_add (h' r) le_rfl).trans (le_of_eq ?_)
  have loc : ∀ e k w, o.kraus O H' e (cut (fun w => w.1 = k) v) w = cut (fun w => w.1 = k) (o.kraus O H' e v) w := by
    intro e k w
    cases o with
    | act V _ => by_cases a : w.1 = k <;> simp [Op.kraus, cut, a, mulVec, dotProduct]
    | round => exact (r trivial).elim
    | read => simp only [Op.kraus, cut]; split_ifs <;> rfl
    | coin => simp only [Op.kraus, cut, Pi.smul_apply]; split_ifs <;> simp
    | call => simp only [Op.kraus, cut]; split_ifs <;> simp [cut, *]
    | _ => rfl
  have fib : ∀ u : St Y M n T → ℂ, ∑ w, g w.1 * ‖u w‖ ^ 2 = ∑ k : Fin (T + 1), g k * nm (cut (fun w => w.1 = k) u) ^ 2 := fun u => by
    simp only [cut_sq, mul_sum, mul_ite, mul_zero]
    exact (sum_comm.trans (sum_congr rfl fun w _ => by simp)).symm
  simp only [fib, zero_add]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, ← kraus_iso O H' o]
  simp only [funext (loc _ k)]
end kraus

namespace Prog
variable {f f' : Cfg X Y M C n T → Op X Y M C n T → ℝ} {g g' : Cfg X Y M C n T → ℝ}
  {q q' : Cfg X Y M C n T → Op X Y M C n T → Prop}
theorem All.and : ∀ {P : Prog X Y M C n T} {c}, P.All q c → P.All q' c → P.All (fun c o => q c o ∧ q' c o) c := fun {P} => by
  induction P with
  | stop => exact fun _ _ => trivial
  | step o k ih => exact fun a b => ⟨⟨a.1, b.1⟩, fun e => ih e (a.2 e) (b.2 e)⟩
theorem All.mono (h : ∀ c o, q c o → q' c o) : ∀ {P : Prog X Y M C n T} {c}, P.All q c → P.All q' c := fun {P} => by
  induction P with
  | stop => exact id
  | step o k ih => exact fun a => ⟨h _ _ a.1, fun e => ih e (a.2 e)⟩
theorem all_true : ∀ (P : Prog X Y M C n T) (c), P.All (fun _ _ => True) c := fun P => by
  induction P with
  | stop => exact fun _ => trivial
  | step o k ih => exact fun _ => ⟨trivial, fun e => ih e _⟩
theorem sum_add : ∀ (P : Prog X Y M C n T) (c),
    P.sum (fun c o => f c o + f' c o) (fun c => g c + g' c) c = P.sum f g c + P.sum f' g' c := fun P => by
  induction P with
  | stop => exact fun _ => rfl
  | step o k ih => intro c; simp only [Prog.sum, ih, sum_add_distrib]; ring
theorem sum_mul (a : ℝ) : ∀ (P : Prog X Y M C n T) (c),
    P.sum (fun c o => a * f c o) (fun c => a * g c) c = a * P.sum f g c := fun P => by
  induction P with
  | stop => exact fun _ => rfl
  | step o k ih => intro c; simp only [Prog.sum, ih, mul_add, mul_sum]
theorem sum_sum {ι : Type} (I : Finset ι) (f : ι → Cfg X Y M C n T → Op X Y M C n T → ℝ) (g : ι → Cfg X Y M C n T → ℝ) :
    ∀ (P : Prog X Y M C n T) (c), P.sum (fun c o => ∑ i ∈ I, f i c o) (fun c => ∑ i ∈ I, g i c) c
      = ∑ i ∈ I, P.sum (f i) (g i) c := fun P => by
  induction P with
  | stop => exact fun _ => rfl
  | step o k ih => intro c; simp only [Prog.sum, ih, sum_add_distrib]; rw [sum_comm]
theorem sum_expect {ι : Type} [Fintype ι] (f : ι → Cfg X Y M C n T → Op X Y M C n T → ℝ) (g : ι → Cfg X Y M C n T → ℝ)
    (P : Prog X Y M C n T) (c) : P.sum (fun c o => 𝔼 i, f i c o) (fun c => 𝔼 i, g i c) c = 𝔼 i, P.sum (f i) (g i) c := by
  simp only [expect, NNRat.smul_def, smul_eq_mul, Rat.smul_def]
  rw [sum_mul, sum_sum]
/-- Induction with a potential Φ under an invariant R. -/
theorem sum_le (R : Cfg X Y M C n T → Prop) (Φ : Cfg X Y M C n T → ℝ)
    (keep : ∀ c o e, q c o → R c → R (c.next o e)) (leaf : ∀ c, R c → g c ≤ g' c + Φ c)
    (node : ∀ c o, q c o → R c → f c o + ∑ e, Φ (c.next o e) ≤ f' c o + Φ c) :
    ∀ (P : Prog X Y M C n T) (c), P.All q c → R c → P.sum f g c ≤ P.sum f' g' c + Φ c := fun P => by
  induction P with
  | stop => exact fun c _ r => leaf c r
  | step o k ih =>
    intro c a r
    have := sum_le_sum fun e (_ : e ∈ univ) => ih e _ (a.2 e) (keep c o e a.1 r)
    rw [sum_add_distrib] at this
    simp only [Prog.sum]; linarith [node c o a.1 r]
theorem sum_mono (hf : ∀ c o, f c o ≤ f' c o) (hg : ∀ c, g c ≤ g' c) (P : Prog X Y M C n T) (c) :
    P.sum f g c ≤ P.sum f' g' c := by
  simpa using sum_le (fun _ => True) (fun _ => 0) (fun _ _ _ _ _ => trivial) (fun c _ => by simpa using hg c)
    (fun c o _ _ => by simpa using hf c o) P c (all_true P c) trivial
theorem sum_nonneg (hf : ∀ c o, 0 ≤ f c o) (hg : ∀ c, 0 ≤ g c) (P : Prog X Y M C n T) (c) : 0 ≤ P.sum f g c := by
  induction P generalizing c with
  | stop => exact hg c
  | step o k ih => exact add_nonneg (hf c o) (Finset.sum_nonneg fun e _ => ih e _)
/-- (G). R c b says that the error at c splits into parts, of which part γ has potential at most b γ. -/
theorem groups {ι : Type} (I : Finset ι) (R : Cfg X Y M C n T → (ι → ℝ) → Prop)
    (cost : ι → Cfg X Y M C n T → Op X Y M C n T → ℝ) (c0 : ∀ γ c o, 0 ≤ cost γ c o) (g0 : ∀ c, 0 ≤ g c)
    (b0 : ∀ c b, R c b → ∀ γ ∈ I, 0 ≤ b γ) (leaf : ∀ c b, R c b → √(g c) ≤ ∑ γ ∈ I, √(b γ))
    (node : ∀ c o b, q c o → R c b → ∃ b' : o.Out → ι → ℝ, (∀ e, R (c.next o e) (b' e)) ∧
      ∀ γ ∈ I, ∑ e, b' e γ ≤ b γ + cost γ c o) :
    ∀ (P : Prog X Y M C n T) (c b), P.All q c → R c b →
      √(P.sum (fun _ _ => 0) g c) ≤ ∑ γ ∈ I, √(b γ + P.sum (cost γ) (fun _ => 0) c) := fun P => by
  induction P with
  | stop => intro c b _ r; simpa [Prog.sum] using leaf c b r
  | step o k ih =>
    intro c b a r
    obtain ⟨b', r', le⟩ := node c o b a.1 r
    set x : ι → o.Out → ℝ := fun γ e => b' e γ + (k e).sum (cost γ) (fun _ => 0) (c.next o e)
    have x0 : ∀ γ ∈ I, ∀ e, 0 ≤ x γ e := fun γ m e =>
      add_nonneg (b0 _ _ (r' e) γ m) (sum_nonneg (c0 γ) (fun _ => le_rfl) _ _)
    have nv : ∀ y : o.Out → ℝ, nm (fun e => ((y e : ℝ) : ℂ)) = √(∑ e, y e ^ 2) := fun y => by
      rw [← Real.sqrt_sq (nm_nonneg _), nm_sq]; simp
    have s := nm_sum I fun γ e => ((√(x γ e) : ℝ) : ℂ)
    have e1 : (∑ γ ∈ I, fun e => ((√(x γ e) : ℝ) : ℂ)) = fun e => ((∑ γ ∈ I, √(x γ e) : ℝ) : ℂ) := by
      funext e; simp [Finset.sum_apply]
    simp only [e1, nv] at s
    refine le_trans (Real.sqrt_le_sqrt ?_) (s.trans (sum_le_sum fun γ m => Real.sqrt_le_sqrt ?_))
    · rw [Prog.sum, zero_add]
      exact sum_le_sum fun e _ => (Real.sqrt_le_iff.1 (ih e _ _ (a.2 e) (r' e))).2
    · simp only [Real.sq_sqrt (x0 γ m _), x, sum_add_distrib, Prog.sum]
      linarith [le γ m]
theorem mass_from (H H' : X → Y) (P : Prog X Y M C n T) (c) :
    P.sum (fun _ _ => 0) (fun c => nm (c.ψ H H') ^ 2) c = nm (c.ψ H H') ^ 2 := by
  induction P generalizing c with
  | stop => rfl
  | step o k ih => simp only [Prog.sum, ih, zero_add]; exact kraus_iso _ _ _ _

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T)
theorem pr_true (H H' : X → Y) : P.pr H H' (fun _ _ => True) = 1 := by
  have := P.mass_from H H' .start
  simp only [nm_sq] at this
  simp only [pr, leaves, wt, if_true, this]
  simp [Cfg.start, apply_ite]
/-- The rounds ask at most T inputs on average. -/
theorem budget (H H' : X → Y) : P.nodes (fun c o => match o with
    | .round inp => ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0
    | _ => 0) ≤ T := by
  have := sum_le (f := fun (c : Cfg X Y M C n T) (o : Op X Y M C n T) => match o with
    | .round inp => ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0
    | _ => 0) (f' := fun _ _ => 0) (g := fun _ => 0) (g' := fun _ => 0) (fun _ => True)
    (fun c => ∑ w : St Y M n T, ((T : ℝ) - w.1) * ‖c.ψ H H' w‖ ^ 2) (fun _ _ _ _ _ => trivial)
    (fun c _ => by
      rw [zero_add]; exact Finset.sum_nonneg fun w _ => mul_nonneg (sub_nonneg.2 (by exact_mod_cast w.1.is_le)) (sq_nonneg _))
    (fun c o _ _ => (kraus_weight _ _ o (fun k => (T : ℝ) - k) _ _ (fun inp e => by
      subst e
      exact sum_le_sum fun w _ => by split_ifs <;> simp) (fun r => by cases o <;> simp_all [Op.IsRound])).trans
        (zero_add _).ge) P .start (all_true _ _) trivial
  refine this.trans (le_of_eq ?_)
  rw [show P.sum (fun _ _ => 0) (fun _ => 0) .start = 0 by simpa using P.sum_mul (f := fun _ _ => 0) (g := fun _ => 0) 0 .start]
  simp [Cfg.start, apply_ite]
end Prog

/-- The step behind Minkowski's inequality for a monotone linear functional: √a ≤ √b + √c for b, c ≥ 0 when a ≤ (1 + t) b + (1 + 1/t) c for every t > 0. -/
theorem sqrt_le_add {a b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h : ∀ t > 0, a ≤ (1 + t) * b + (1 + 1 / t) * c) : √a ≤ √b + √c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_forall_pos_le_add fun ε e0 => ?_⟩
  have sb := Real.sq_sqrt b0; have sc := Real.sq_sqrt c0
  have hb := Real.sqrt_nonneg b; have hc := Real.sqrt_nonneg c
  generalize √b = x at *; generalize √c = y at *
  subst sb sc
  rcases hb.eq_or_lt with rfl | hb
  · have := h ((y ^ 2 + 1) / ε) (by positivity)
    have k : 1 / ((y ^ 2 + 1) / ε) * y ^ 2 ≤ ε := by
      rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  rcases hc.eq_or_lt with rfl | hc
  · have := h (ε / x ^ 2) (by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  · have := h (y / x) (by positivity)
    have e : (1 + y / x) * x ^ 2 + (1 + 1 / (y / x)) * y ^ 2 = (x + y) ^ 2 := by field_simp; ring
    linarith
/-- (E), from the bounds for an event and for its complement. -/
theorem close_of_parts {p q a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : |√p - √q| ≤ √a) (hb : |√(1 - p) - √(1 - q)| ≤ √b) : |p - q| ≤ √(a + b) ∧ |√p - √q| ≤ √(a + b) := by
  refine ⟨Real.abs_le_sqrt ?_, ha.trans (Real.sqrt_le_sqrt (by linarith))⟩
  have ha := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have hb := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  rw [Real.sq_sqrt a0] at ha; rw [Real.sq_sqrt b0] at hb
  have h1 := Real.sq_sqrt p0; have h2 := Real.sq_sqrt q0
  have h3 := Real.sq_sqrt (sub_nonneg.2 p1); have h4 := Real.sq_sqrt (sub_nonneg.2 q1)
  generalize √p = x at *; generalize √q = y at *; generalize √(1 - p) = x' at *; generalize √(1 - q) = y' at *
  have e : p - q = (x * y' - y * x') * (x * y' + y * x') := by
    have : (x * y' - y * x') * (x * y' + y * x') = x ^ 2 * y' ^ 2 - y ^ 2 * x' ^ 2 := by ring
    rw [this, h1, h2, h3, h4]; ring
  have i1 : (x * y' - y * x') ^ 2 + (x * y + x' * y') ^ 2 = 1 := by
    have : (x * y' - y * x') ^ 2 + (x * y + x' * y') ^ 2 = (x ^ 2 + x' ^ 2) * (y ^ 2 + y' ^ 2) := by ring
    rw [this, h1, h2, h3, h4]; ring
  have i2 : (x * y' + y * x') ^ 2 + (x * y - x' * y') ^ 2 = 1 := by
    have : (x * y' + y * x') ^ 2 + (x * y - x' * y') ^ 2 = (x ^ 2 + x' ^ 2) * (y ^ 2 + y' ^ 2) := by ring
    rw [this, h1, h2, h3, h4]; ring
  have : (p - q) ^ 2 ≤ (x * y' - y * x') ^ 2 := by
    rw [e, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (x * y - x' * y')])
  nlinarith [sq_nonneg (1 - (x * y + x' * y'))]
/-- (E) for a family of runs: Λ sums over leaves and averages, and a and b are the two states at a leaf. -/
theorem near_of_dist {Ω W : Type} [Fintype Ω] [Fintype W] (μ : Dist Ω) (P : Ω → Prog X Y M C n T) (c : Ω → Cfg X Y M C n T)
    (a b : Ω → Cfg X Y M C n T → W → ℂ) (E : Ω → Cfg X Y M C n T → W → Prop)
    (ha : μ.mean (fun ω => (P ω).sum (fun _ _ => 0) (fun c => nm (a ω c) ^ 2) (c ω)) = 1)
    (hb : μ.mean (fun ω => (P ω).sum (fun _ _ => 0) (fun c => nm (b ω c) ^ 2) (c ω)) = 1) :
    Near (μ.mean fun ω => (P ω).sum (fun _ _ => 0) (fun c => wt (E ω c) (a ω c)) (c ω))
      (μ.mean fun ω => (P ω).sum (fun _ _ => 0) (fun c => wt (E ω c) (b ω c)) (c ω))
      √(μ.mean fun ω => (P ω).sum (fun _ _ => 0) (fun c => nm (a ω c - b ω c) ^ 2) (c ω)) := by
  set Λ : (Ω → Cfg X Y M C n T → ℝ) → ℝ := fun g => μ.mean fun ω => (P ω).sum (fun _ _ => 0) (g ω) (c ω) with hΛ
  have mono : ∀ g g' : Ω → Cfg X Y M C n T → ℝ, (∀ ω c, g ω c ≤ g' ω c) → Λ g ≤ Λ g' := fun g g' h =>
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (Prog.sum_mono (fun _ _ => le_rfl) (h ω) _ _) (μ.nonneg ω)
  have lin : ∀ (s t : ℝ) (g g' : Ω → Cfg X Y M C n T → ℝ), Λ (fun ω c => s * g ω c + t * g' ω c) = s * Λ g + t * Λ g' := fun s t g g' => by
    simp only [hΛ, Dist.mean, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    have := (P ω).sum_add (f := fun _ _ => s * 0) (f' := fun _ _ => t * 0) (g := fun c => s * g ω c) (g' := fun c => t * g' ω c) (c ω)
    rw [Prog.sum_mul, Prog.sum_mul] at this
    simp only [mul_zero, add_zero] at this
    rw [this]; ring
  have pos : ∀ g : Ω → Cfg X Y M C n T → ℝ, (∀ ω c, 0 ≤ g ω c) → 0 ≤ Λ g := fun g h =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (Prog.sum_nonneg (fun _ _ => le_rfl) (h ω) _ _)
  have tri : ∀ u v d : Ω → Cfg X Y M C n T → ℝ, (∀ ω c, 0 ≤ u ω c ∧ u ω c ≤ v ω c + d ω c) →
      √(Λ fun ω c => u ω c ^ 2) ≤ √(Λ fun ω c => v ω c ^ 2) + √(Λ fun ω c => d ω c ^ 2) := fun u v d h =>
    sqrt_le_add (pos _ fun _ _ => sq_nonneg _) (pos _ fun _ _ => sq_nonneg _) fun t t0 => by
      rw [← lin]
      refine mono _ _ fun ω c => (pow_le_pow_left₀ (h ω c).1 (h ω c).2 2).trans ?_
      have : (1 + t) * v ω c ^ 2 + (1 + 1 / t) * d ω c ^ 2 - (v ω c + d ω c) ^ 2 = (t * v ω c - d ω c) ^ 2 / t := by
        field_simp; ring
      linarith [div_nonneg (sq_nonneg (t * v ω c - d ω c)) t0.le]
  have part : ∀ E : Ω → Cfg X Y M C n T → W → Prop,
      |√(Λ fun ω c => nm (cut (E ω c) (a ω c)) ^ 2) - √(Λ fun ω c => nm (cut (E ω c) (b ω c)) ^ 2)|
        ≤ √(Λ fun ω c => nm (cut (E ω c) (a ω c - b ω c)) ^ 2) := fun E => by
    have h1 := tri (fun ω c => nm (cut (E ω c) (a ω c))) (fun ω c => nm (cut (E ω c) (b ω c)))
      (fun ω c => nm (cut (E ω c) (a ω c - b ω c))) fun ω c => ⟨nm_nonneg _, by
        refine le_trans (le_of_eq ?_) (nm_add _ _); rw [← cut_add, add_sub_cancel]⟩
    have h2 := tri (fun ω c => nm (cut (E ω c) (b ω c))) (fun ω c => nm (cut (E ω c) (a ω c)))
      (fun ω c => nm (cut (E ω c) (a ω c - b ω c))) fun ω c => ⟨nm_nonneg _, by
        have : nm (cut (E ω c) (a ω c - b ω c)) = nm (cut (E ω c) (b ω c - a ω c)) := by
          rw [← Real.sqrt_sq (nm_nonneg _), cut_sq, ← Real.sqrt_sq (nm_nonneg (cut _ (b ω c - a ω c))), cut_sq]
          simp only [Pi.sub_apply, norm_sub_rev]
        rw [this]
        refine le_trans (le_of_eq ?_) (nm_add _ _); rw [← cut_add, add_sub_cancel]⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have py : ∀ v : Ω → Cfg X Y M C n T → W → ℂ, (Λ fun ω c => nm (cut (E ω c) (v ω c)) ^ 2)
      + (Λ fun ω c => nm (cut (fun w => ¬ E ω c w) (v ω c)) ^ 2) = Λ fun ω c => nm (v ω c) ^ 2 := fun v => by
    have := (lin 1 1 (fun ω c => nm (cut (E ω c) (v ω c)) ^ 2)
      fun ω c => nm (cut (fun w => ¬ E ω c w) (v ω c)) ^ 2).symm
    simp only [one_mul] at this
    exact this.trans (congrArg Λ (funext₂ fun ω c => cut_pyth _ _))
  have sq : ∀ g : Ω → Cfg X Y M C n T → ℝ, 0 ≤ Λ fun ω c => g ω c ^ 2 := fun g => pos _ fun _ _ => sq_nonneg _
  have pa := (py a).trans ha
  have pb := (py b).trans hb
  have n := part fun ω c w => ¬ E ω c w
  rw [eq_sub_of_add_eq' pa, eq_sub_of_add_eq' pb] at n
  have := close_of_parts (sq _) (by linarith [sq fun ω c => nm (cut (fun w => ¬ E ω c w) (a ω c))]) (sq _)
    (by linarith [sq fun ω c => nm (cut (fun w => ¬ E ω c w) (b ω c))]) (sq _) (sq _) (part E) n
  rw [py] at this
  simp only [wt_eq]
  exact this
theorem unif_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) : (unif Ω).mean f = 𝔼 ω, f ω := by
  simp [unif, Dist.mean, expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

end OracleKit
