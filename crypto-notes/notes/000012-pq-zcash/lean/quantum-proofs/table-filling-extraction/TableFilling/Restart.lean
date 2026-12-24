import TableFilling.Numbers
import TableFilling.Passes
/-! The fixed form: the reduction samples the setup value itself and starts afresh until the prover is accepted. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A K : Type} [Fintype A] [Fintype K] {G α : Type}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- At most n tries: p is a try that succeeds and what follows it, q a try that fails. -/
def retry (p : Prog ℂ G α) (q : Prog ℂ ℂ Unit) : ℕ → Prog ℂ G α
  | 0 => Prog.stop
  | n + 1 => p.add (q.bind fun _ => retry p q n)
theorem ex_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (p : Prog E G α) {f : α → G → ℝ}
    (hf : ∀ a (c : ℂ) x, f a (c • x) = ‖c‖ ^ 2 * f a x) (c : ℂ) (x : E) : p.ex f (c • x) = ‖c‖ ^ 2 * p.ex f x := by
  simp only [Prog.ex, map_smul, hf, mul_sum]
theorem ex_retry (p : Prog ℂ G α) (q : Prog ℂ ℂ Unit) {f : α → G → ℝ} (hf : ∀ a (c : ℂ) x, f a (c • x) = ‖c‖ ^ 2 * f a x) (n : ℕ) :
    (retry p q n).ex f 1 = (∑ i ∈ range n, q.wt 1 ^ i) * p.ex f 1 := by
  induction n with
  | zero => simp [retry]
  | succ n ih =>
    have : ∀ x : ℂ, (retry p q n).ex f x = (retry p q n).ex f 1 * ‖x‖ ^ 2 := fun x => by
      rw [mul_comm, ← ex_scale _ hf, smul_eq_mul, mul_one]
    rw [retry, Prog.ex_add, Prog.ex_bind, funext₂ fun (_ : Unit) x => this x, Prog.ex_cmul, ih, ← Prog.wt, sum_range_succ']
    simp only [pow_succ, ← sum_mul]; ring
theorem ev_scale (X : G →ₗ[ℂ] G) (c : ℂ) (x : G) : ev X (c • x) = ‖c‖ ^ 2 * ev X x := by
  rw [ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, ev]

namespace Exp
variable {e : Fin F.r → ℝ} (X : Exp F A K e) (P : Par)
/-- Sample the setup value and prepare the registers and the cells. -/
def fresh : Prog ℂ (Sp F A) K :=
  Prog.meas (fun κ => κ) fun κ => ((√(X.w κ) : ℝ) : ℂ) • toSpanSingleton ℂ _ (start F X.ψ)
/-- A try that is rejected, after which everything is measured and thrown away. -/
def fail : Prog ℂ ℂ Unit := X.fresh.bind fun κ => Prog.meas (fun _ => ()) fun b =>
  cmp b ∘ₗ on X.out (¬ (X.u κ).acc (X.V κ) ·) ∘ₗ (X.u κ).upto P.T0
/-- The program p after at most n tries. -/
def again (n : ℕ) (p : K → Prog (Sp F A) G α) : Prog ℂ G (K × α) :=
  retry (X.fresh.bind fun κ => (p κ).bind fun a => Prog.one (κ, a) 1) (X.fail P) n
def againG {Str Dg : Type} (n : ℕ) (g : K → Game (Sp F A) G Str Dg) : Game ℂ G Str Dg := retry (X.fresh.bind g) (X.fail P) n
/-- The probability that one of n tries is accepted. -/
def started (n : ℕ) : ℝ := (X.again P n fun κ => Prog.one () ((X.u κ).begin X.out P (X.V κ))).wt 1
def witnessF (n : ℕ) : ℝ :=
  (X.again P n fun κ => (X.u κ).extractor X.out P (X.hV κ)).pr (fun o => (X.u o.1).witness (X.V o.1) o.2) 1
def collisionF (n : ℕ) : ℝ :=
  (X.again P n fun κ => (X.u κ).extractor X.out P (X.hV κ)).pr (fun o => (X.u o.1).coll (X.V o.1) o.2) 1
def treeF (n j i l : ℕ) := X.againG P n fun κ => (X.u κ).treeGame X.out P (X.hV κ) j i l
def digestF (n : ℕ) (j : Fin F.r) := X.againG P n fun κ => (X.u κ).digestGame X.out P (X.V κ) j

theorem start_norm : ‖start F X.ψ‖ ^ 2 = 1 := by
  have c : (0 : ℝ) < Fintype.card (F.Y → F.Ans) := by exact_mod_cast Fintype.card_pos
  have := reg_norm X.ψ
  rw [X.unit, one_pow] at this
  rw [reg_norm, Fintype.sum_prod_type, this]
  refine sum_congr rfl fun a _ => ?_
  simp only [start, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt c.le, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
theorem ex_fresh {f : K → Sp F A → ℝ} (hf : ∀ a (c : ℂ) x, f a (c • x) = ‖c‖ ^ 2 * f a x) :
    X.fresh.ex f 1 = ∑ κ, X.w κ * f κ (start F X.ψ) := by
  simp only [fresh, Prog.ex_meas, LinearMap.smul_apply, toSpanSingleton_apply, one_smul, hf, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (X.w0 _)]
theorem fail_one (κ : K) (x : Sp F A) : ∑ b, ‖(cmp b ∘ₗ on X.out (¬ (X.u κ).acc (X.V κ) ·) ∘ₗ (X.u κ).upto P.T0) x‖ ^ 2
    = ‖x‖ ^ 2 - ‖(X.u κ).begin X.out P (X.V κ) x‖ ^ 2 := by
  rw [← ((X.u κ).upto_uni P.T0).norm x, Run.begin, comp_apply, on, on, reg_norm, pj_norm, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [comp_apply, comp_apply, cmp_apply, pj_ap]; split_ifs <;> simp
theorem fail_wt : (X.fail P).wt 1 = 1 - X.accept P := by
  simp only [fail, Prog.wt, Prog.ex_bind, Prog.ex_meas, fail_one]
  rw [X.ex_fresh fun a c x => by rw [map_smul, norm_smul, norm_smul]; ring]
  simp only [start_norm, mul_sub, sum_sub_distrib, mul_one, X.w1, accept]
theorem pr_again (n : ℕ) (p : K → Prog (Sp F A) G α) (Q : K → α → Prop) : (X.again P n p).pr (fun o => Q o.1 o.2) 1
    = (∑ i ∈ range n, (1 - X.accept P) ^ i) * ∑ κ, X.w κ * (p κ).pr (Q κ) (start F X.ψ) := by
  have h : ∀ (c : Prop) [Decidable c] (z : ℂ) (x : G), (if c then ‖z • x‖ ^ 2 else 0) = ‖z‖ ^ 2 * if c then ‖x‖ ^ 2 else 0 :=
    fun c _ z x => by split_ifs <;> simp [norm_smul, mul_pow]
  rw [Prog.pr, again, ex_retry _ _ fun a c x => h _ c x, fail_wt, Prog.ex_bind]
  simp only [Prog.ex_bind, Prog.ex_one]
  rw [X.ex_fresh fun a => ex_scale _ fun a c x => by rw [map_smul, h]]; rfl
theorem diff_again {Str Dg : Type} [Fintype Str] (n : ℕ) (g : K → Game (Sp F A) G Str Dg) : (X.againG P n g).diff 1
    = (∑ i ∈ range n, (1 - X.accept P) ^ i) * ∑ κ, X.w κ * (g κ).diff (start F X.ψ) := by
  have h : ∀ (o : Turn G Str Dg) (c : ℂ) x, ev o.T (c • x) - ∑ m, ev o.T (o.B m (c • x))
      = ‖c‖ ^ 2 * (ev o.T x - ∑ m, ev o.T (o.B m x)) := fun o c x => by
    simp only [map_smul, ev_scale, mul_sub, mul_sum]
  rw [Game.diff, againG, ex_retry _ _ h, fail_wt, Prog.ex_bind, X.ex_fresh fun a => ex_scale _ h]; rfl
theorem started_eq (n : ℕ) : X.started P n = (∑ i ∈ range n, (1 - X.accept P) ^ i) * X.accept P := by
  have := X.pr_again P n (fun κ => Prog.one () ((X.u κ).begin X.out P (X.V κ))) fun _ _ => True
  simpa [Prog.pr, started, accept, Prog.wt] using this
theorem accept_le : X.accept P ≤ 1 := (sum_le_sum fun κ _ => mul_le_of_le_one_right (X.w0 κ)
  (((X.u κ).begin_le X.out _).trans_eq X.start_norm)).trans_eq X.w1
theorem started_ge {b : ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) : 1 - 1 / 2 ^ 50 ≤ X.started P ⌈35 / b⌉₊ := by
  have g := geom_sum_mul (1 - X.accept P) ⌈35 / b⌉₊
  have a := pow_le_pow_left₀ (sub_nonneg.2 (X.accept_le P)) (show 1 - X.accept P ≤ Real.exp (-b) by
    linarith [Real.add_one_le_exp (-b)]) ⌈35 / b⌉₊
  have c : Real.exp (-b) ^ ⌈35 / b⌉₊ ≤ Real.exp (-35) := by
    rw [← Real.exp_nat_mul]
    have := (div_le_iff₀ b0).1 (Nat.le_ceil (35 / b))
    exact Real.exp_le_exp.2 (by linarith)
  have d : Real.exp (-35) ≤ 1 / 2 ^ 50 := by
    rw [Real.exp_neg, ← one_div, show (35 : ℝ) = (35 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 35))
  rw [started_eq]; linarith
theorem valid_again {Str Dg : Type} [Fintype Str] {h : Str → Dg} (n : ℕ) {g : K → Game (Sp F A) G Str Dg}
    (v : ∀ κ, (g κ).Valid h) (w : ∀ κ x, (g κ).wt x ≤ ‖(X.u κ).begin X.out P (X.V κ) x‖ ^ 2) : (X.againG P n g).Valid h := by
  have h2 : ∀ (a : Turn G Str Dg) (c : ℂ) (x : G), ‖c • x‖ ^ 2 = ‖c‖ ^ 2 * ‖x‖ ^ 2 := fun _ c x => by rw [norm_smul, mul_pow]
  refine ⟨fun x => ?_, ?_⟩
  · rw [Prog.wt, show x = x • (1 : ℂ) by simp, ex_scale _ h2, againG, ex_retry _ _ h2, fail_wt, Prog.ex_bind,
      X.ex_fresh fun a => ex_scale _ h2, smul_eq_mul, mul_one]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    have a1 := sub_nonneg.2 (X.accept_le P)
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (w κ (start F X.ψ)) (X.w0 κ))
      (show 0 ≤ ∑ i ∈ range n, (1 - X.accept P) ^ i by positivity)
    have g := geom_sum_mul (1 - X.accept P) n
    refine this.trans ?_
    change _ * X.accept P ≤ 1
    linarith [pow_nonneg a1 n]
  · rw [againG]
    induction n with
    | zero => exact fun k => k.elim
    | succ n ih =>
      rintro (⟨κ, k⟩ | ⟨a, k⟩) x
      exacts [(v κ).ok k _, ih k _]
variable {P}
theorem fixed (hF : F.Hyp) (hP : P.Ok F) (hq : X.queries P ≤ P.q) {b s Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} {n : ℕ} (b0 : 0 < b)
    (hb : b ≤ X.accept P) (s0 : 0 < s) (hs : s ≤ X.started P n) (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i)
    (hd : ∀ j, (X.digestF P n j).diff 1 ≤ Cd) (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, (X.treeF P n j i l).diff 1 ≤ Cl j i)
    (hc : X.collisionF P n ≤ Cr) :
    1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / s) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / s * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / s ≤ X.witnessF P n / X.started P n := by
  simp only [digestF, treeF, diff_again] at hd hl
  rw [collisionF, X.pr_again P n _ fun κ => (X.u κ).coll (X.V κ)] at hc
  rw [witnessF, X.pr_again P n _ fun κ => (X.u κ).witness (X.V κ)]
  rw [started_eq] at hs ⊢
  exact X.scaled hF hP hq b0 hb s0 hs d0 l0 hd hl hc
end Exp

end TableFilling
