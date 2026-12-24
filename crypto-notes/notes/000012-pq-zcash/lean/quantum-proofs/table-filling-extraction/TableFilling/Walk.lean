import TableFilling.Energy
/-! The test is a weighted average of walks of L rotations. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical

open Polynomial

/-- z^n T_n(γ(z + 1/z)/2) as a polynomial in z², for s = γ(1 + X)/2. -/
def cheb (γ : ℝ) (s : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => s
  | n + 2 => C γ * (X + 1) * cheb γ s (n + 1) - X * cheb γ s n
/-- The weights t_n / cosh A. -/
def weight (L : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  (cheb (Real.cosh (A / L)) (C (Real.cosh (A / L) / 2) * (X + 1)) L).coeff n / Real.cosh A
def NN (p : ℝ[X]) : Prop := ∀ n, 0 ≤ p.coeff n
theorem NN.add {p q : ℝ[X]} (a : NN p) (b : NN q) : NN (p + q) := fun n => by rw [coeff_add]; exact add_nonneg (a n) (b n)
theorem NN.mul {p q : ℝ[X]} (a : NN p) (b : NN q) : NN (p * q) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (a _) (b _)
theorem NN.c {c : ℝ} (h : 0 ≤ c) : NN (C c) := fun n => by rw [coeff_C]; split_ifs; exacts [h, le_rfl]
theorem NN.one : NN 1 := NN.c zero_le_one
theorem NN.x : NN X := fun n => by rw [coeff_X]; split_ifs <;> norm_num
theorem cheb_nn {δ : ℝ} (h : 0 ≤ δ) {a b : ℝ[X]} (ha : NN a) (hb : NN b) (s : a + b = X + 1) (m : a * b = X) (n : ℕ) :
    NN (cheb (1 + δ) (a + C (δ / 2) * (X + 1)) n) := by
  have x1 := NN.x.add NN.one
  have : ∀ n, NN (cheb (1 + δ) (a + C (δ / 2) * (X + 1)) n) ∧
      NN (cheb (1 + δ) (a + C (δ / 2) * (X + 1)) (n + 1) - a * cheb (1 + δ) (a + C (δ / 2) * (X + 1)) n) := fun n => by
    induction n with
    | zero => exact ⟨NN.one, by simpa [cheb] using (NN.c (show 0 ≤ δ / 2 by positivity)).mul x1⟩
    | succ n ih =>
      have k := ih.2.add (ha.mul ih.1)
      rw [sub_add_cancel] at k
      refine ⟨k, ?_⟩
      have := (hb.mul ih.2).add (((NN.c h).mul x1).mul k)
      convert this using 1
      rw [cheb, C_add, C_1]
      linear_combination (-cheb (1 + δ) (a + C (δ / 2) * (X + 1)) (n + 1)) * s
        + cheb (1 + δ) (a + C (δ / 2) * (X + 1)) n * m
  exact (this n).1
theorem cheb_avg (γ : ℝ) (s s' t : ℝ[X]) (h : s + s' = 2 * t) (n : ℕ) : cheb γ s n + cheb γ s' n = 2 * cheb γ t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb, one_add_one_eq_two]
  | one => exact h
  | more n a b => simp only [cheb]; linear_combination C γ * (X + 1) * b - X * a
theorem cheb_deg (γ c : ℝ) (n : ℕ) : (cheb γ (C c * (X + 1)) n).natDegree ≤ n := by
  have d : ∀ c : ℝ, (C c * (X + 1)).natDegree ≤ 1 := fun c => by compute_degree
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => exact d c
  | more n a b =>
    rw [cheb]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
    · have := d γ; omega
    · have := natDegree_X_le (R := ℝ); omega
theorem cheb_one (a : ℝ) (n : ℕ) : (cheb (Real.cosh a) (C (Real.cosh a / 2) * (X + 1)) n).eval 1 = Real.cosh (n * a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]; ring
  | more n x y =>
    simp only [cheb, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_one, x, y]
    push_cast
    rw [show (n + 2 : ℝ) * a = (n + 1) * a + a by ring, show (n : ℝ) * a = (n + 1) * a - a by ring, Real.cosh_add,
      Real.cosh_sub]
    ring
theorem weight_spec {L : ℕ} (hL : 0 < L) (A : ℝ) : (∀ n, 0 ≤ weight L A n) ∧ ∑ n ∈ range (L + 1), weight L A n = 1 := by
  refine ⟨fun n => div_nonneg ?_ (Real.cosh_pos A).le, ?_⟩
  · obtain ⟨δ, h, e⟩ : ∃ δ, 0 ≤ δ ∧ Real.cosh (A / L) = 1 + δ := ⟨_, sub_nonneg.2 (Real.one_le_cosh _), by ring⟩
    have := (cheb_nn h NN.x NN.one rfl (mul_one _) L).add (cheb_nn h NN.one NN.x (add_comm _ _) (one_mul _) L) n
    have c2 : (C (1 / 2 : ℝ)) * 2 = 1 := by rw [← map_ofNat C, ← C_mul]; norm_num
    rw [cheb_avg _ _ _ (C ((1 + δ) / 2) * (X + 1)) (by
      rw [add_div, C_add]; linear_combination (-(X + 1)) * c2), ← map_ofNat C, coeff_C_mul] at this
    rw [e]; linarith
  · have := cheb_one (A / L) L
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (cheb_deg _ _ L)), mul_div_cancel₀ _ (by positivity)] at this
    simp only [one_pow, mul_one] at this
    simp only [weight, ← sum_div, this, div_self (Real.cosh_pos A).ne']

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
theorem cheb_eval {W W' : G →ₗ[ℂ] G} (a : W' * W = 1) (b : W * W' = 1) (γ : ℝ) (n : ℕ) :
    W' ^ n * aeval (W * W) ((cheb γ (C (γ / 2) * (X + 1)) n).map Complex.ofRealHom)
      = aeval (((γ / 2 : ℝ) : ℂ) • (W + W')) (Chebyshev.T ℂ n) := by
  have c : Commute W' W := a.trans b.symm
  have k : ∀ n, W' ^ (n + 1) * (W * W + 1) = (W + W') * W' ^ n := fun n => by
    rw [mul_add, mul_one, pow_succ, mul_assoc, ← mul_assoc W', a, one_mul, (c.pow_left n).eq, add_mul, ← pow_succ', pow_succ]
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one =>
    have := k 0
    simp only [zero_add, pow_one, pow_zero, mul_one] at this
    simp [cheb, Algebra.algebraMap_eq_smul_one]
    rw [← smul_add, mul_smul_comm, this, smul_add]
  | more n x y =>
    have z : W' ^ (n + 2) * (W * W) = W' ^ n := by
      rw [pow_succ, pow_succ, mul_assoc, mul_assoc, ← mul_assoc W' W, a, one_mul, a, mul_one]
    rw [show ((n + 2 : ℕ) : ℤ) = n + 2 by push_cast; rfl, Chebyshev.T_add_two, map_sub, map_mul, map_mul, ← x,
      show ((n : ℤ) + 1) = (n + 1 : ℕ) by push_cast; rfl, ← y, cheb]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_C, map_X, Polynomial.map_one, map_sub,
      map_mul, map_add, aeval_X, aeval_C, map_one, Algebra.algebraMap_eq_smul_one, mul_sub, ← mul_assoc, z, map_ofNat]
    congr 2
    rw [mul_smul_comm, mul_one, smul_mul_assoc, k, two_mul, ← add_smul, smul_mul_assoc]
    congr 1; simp
theorem aeval_pull {α : E →ₗ[ℂ] G} {M : G →ₗ[ℂ] G} {N : E →ₗ[ℂ] E} (h : M ∘ₗ α = α ∘ₗ N) (p : ℂ[X]) :
    aeval M p ∘ₗ α = α ∘ₗ aeval N p := by
  have : ∀ n, (M ^ n) ∘ₗ α = α ∘ₗ (N ^ n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  ext1 x
  simp only [aeval_eq_sum_range, comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    fun n => show (M ^ n) (α x) = α ((N ^ n) x) from LinearMap.congr_fun (this n) x]
theorem turn_walk {α : E →ₗ[ℂ] G} {Y : G →ₗ[ℂ] G} (hα : α† ∘ₗ α = 1) (hY : Proj Y) (L : ℕ) (A : ℝ) : Uni (Rot α Y) ∧
    (∑ n ∈ range (L + 1), (weight L A n : ℂ) • (Rot α Y ^ n * (Rot α Y)† ^ (L - n))) ∘ₗ α
      = α ∘ₗ reject L A (α† ∘ₗ Y ∘ₗ α) := by
  have B := (piso_of hα rfl).tgt
  have U : Uni (Rot α Y) := by simpa only [neg_sub, Rot] using (Uni.refl B).neg.mul (Uni.refl hY)
  have i : ∀ x, α† (α x) = x := LinearMap.congr_fun hα
  have ad : (Rot α Y)† = (1 - 2 * Y) * (2 * (α ∘ₗ α†) - 1) := by
    rw [Rot, adj_mul, two_mul, two_mul, sym_adj (sym_one.sub (hY.sym.add hY.sym)), sym_adj ((B.sym.add B.sym).sub sym_one)]
  have c : Commute (Rot α Y)† (Rot α Y) := U.left.trans U.right.symm
  refine ⟨U, ?_⟩
  have e := cheb_eval U.left U.right (Real.cosh (A / L)) L
  rw [aeval_eq_sum_range' (n := L + 1) (Nat.lt_succ_of_le (natDegree_map_le.trans (cheb_deg _ _ L))), mul_sum] at e
  have s : ∑ n ∈ range (L + 1), (weight L A n : ℂ) • (Rot α Y ^ n * (Rot α Y)† ^ (L - n))
      = (((Real.cosh A)⁻¹ : ℝ) : ℂ) • aeval (((Real.cosh (A / L) / 2 : ℝ) : ℂ) • (Rot α Y + (Rot α Y)†))
        (Chebyshev.T ℂ L) := by
    rw [← e, smul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (mem_range.1 hn))
    rw [mul_smul_comm, smul_smul, coeff_map, Nat.add_sub_cancel, (Commute.refl _).mul_pow, pow_add, mul_assoc,
      ← mul_assoc (_ ^ n), ← c.mul_pow, U.left, one_pow, one_mul, (c.pow_pow m n).eq, weight]
    congr 1; simp [div_eq_inv_mul]
  rw [s, reject, LinearMap.smul_comp, LinearMap.comp_smul, aeval_pull]
  ext1 x
  rw [ad]
  simp only [Rot, two_mul, comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.one_apply, map_smul, map_sub, map_add, i]
  push_cast
  module

variable {T T0 : ℕ} {g : ℝ} {Pi : E →ₗ[ℂ] E} {P : ℕ → E →ₗ[ℂ] E}
theorem bra_adj {s t : ℕ} (hs : s ≤ T) (ht : t ≤ T) (x : E) : bra T s ((bra T t)† x) = if s = t then x else 0 := by
  have : (bra T t : _ →ₗ[ℂ] E)† = col fun i => if i = Fin.ofNat (T + 1) t then 1 else 0 := by
    symm; rw [eq_adjoint_iff]; intro x y
    rw [PiLp.inner_apply, sum_eq_single (Fin.ofNat (T + 1) t) (fun k _ ne => by rw [col_ap, if_neg ne]; simp) (by simp)]
    simp [bra, cmp_apply]
  rw [this, bra, cmp_apply, col_ap]
  simp only [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs), Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]
  split_ifs <;> rfl
theorem gram_proj (s : Finset ℕ) (K : ℕ → G →ₗ[ℂ] E) (o : ∀ i ∈ s, ∀ k ∈ s, ∀ x, K i ((K k)† (K k x)) = if i = k then K k x else 0) :
    Proj (∑ i ∈ s, (K i)† ∘ₗ K i) := ⟨(Pos.sum _ fun _ _ => pos_gram' _).sym, by
  ext1 x
  simp only [Module.End.mul_apply, LinearMap.sum_apply, comp_apply]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  rw [map_sum, sum_congr rfl fun k hk => o i hi k hk x, sum_ite_eq, if_pos hi]⟩
theorem edges_proj (hPi : Proj Pi) (c : ℕ) : Proj (edges T Pi c) := by
  have r : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]; norm_num
  have lo : ∀ t < T, ∀ y : E, (edge T Pi t)† y = (((√2)⁻¹ : ℝ) : ℂ) • ((bra T (t + 1))† y - (bra T t)† y) := fun t ht y => by
    rw [edge, if_pos ht, map_smulₛₗ, map_sub, Complex.conj_ofReal]; rfl
  have hi : ∀ y : E, (edge T Pi T)† y = (bra T T)† ((1 - Pi) y) := fun y => by
    rw [edge, if_neg (lt_irrefl T), adjoint_comp, sym_adj hPi.compl.sym]; rfl
  refine gram_proj _ _ fun i hi' k hk x => ?_
  simp only [mem_filter, mem_range] at hi' hk
  rcases (Nat.lt_succ_iff.1 hk.1).lt_or_eq with b | rfl <;> rcases (Nat.lt_succ_iff.1 hi'.1).lt_or_eq with a | rfl
  · rw [lo k b]
    generalize edge T Pi k x = y
    simp only [edge, if_pos a, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, bra_adj a b, bra_adj a b.le,
      bra_adj a.le b, bra_adj a.le b.le, Nat.succ_inj, Nat.succ_eq_add_one, if_neg (show ¬ i + 1 = k by omega), if_neg (show ¬ i = k + 1 by omega)]
    split_ifs
    · linear_combination (norm := module) r • ((2 : ℂ) • y)
    · simp
  · rw [lo k b]
    generalize edge i Pi k x = y
    simp only [edge, if_neg (lt_irrefl i), comp_apply, map_smul, map_sub, bra_adj le_rfl b, bra_adj le_rfl b.le,
      if_neg (show ¬ i = k + 1 by omega), if_neg b.ne', map_zero, sub_self, smul_zero]
  · rw [hi]
    generalize (1 - Pi) (edge k Pi k x) = y
    simp only [edge, if_pos a, LinearMap.smul_apply, LinearMap.sub_apply, bra_adj a le_rfl, bra_adj a.le le_rfl,
      if_neg (show ¬ i + 1 = k by omega), if_neg a.ne, sub_self, smul_zero]
  · rw [hi]
    simp only [edge, if_neg (lt_irrefl i), comp_apply, bra_adj le_rfl le_rfl, if_true, hPi.compl.ap]
theorem marks_proj (hP : ∀ t, Proj (P t)) (hT : T0 ≤ T) : Proj (marks T T0 P) :=
  gram_proj _ (fun t => P t ∘ₗ bra T t) fun i hi k hk x => by
    rw [adjoint_comp, sym_adj (hP k).sym]
    simp only [comp_apply, bra_adj ((Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hT) ((Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hT)]
    split_ifs with e
    · rw [e, (hP k).ap, (hP k).ap]
    · exact map_zero _
/-- The state |𝗏⟩ of the four-valued register. -/
def prep (g : ℝ) : G →ₗ[ℂ] Reg (Fin 4) G := col fun c => ((![√0.499, √0.499, √g, √(1 - 2 * 0.499 - g)] c : ℝ) : ℂ) • 1
/-- Acc applies Π⁰, Π¹, Π^g or 0 according to that register. -/
def accept (T T0 : ℕ) (Pi : E →ₗ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E) :
    Reg (Fin 4) (Reg (Fin (T + 1)) E) →ₗ[ℂ] Reg (Fin 4) (Reg (Fin (T + 1)) E) :=
  blk ![edges T Pi 0, edges T Pi 1, marks T T0 P, 0]
/-- The test makes L rotations, n forward and L − n backward, with n in the state Σ √(weight n) |n⟩.  The amplitude with
which that register is back in its initial state is reject, on the range of |𝗏⟩. -/
theorem reject_walk (hPi : Proj Pi) (hP : ∀ t, Proj (P t)) (hT : T0 ≤ T) (g0 : 0 ≤ g) (g1 : g ≤ 0.001) {L : ℕ} (hL : 0 < L)
    (A : ℝ) : (prep g : Reg (Fin (T + 1)) E →ₗ[ℂ] _)† ∘ₗ prep g = 1 ∧ Proj (accept T T0 Pi P) ∧
      Uni (Rot (prep g) (accept T T0 Pi P)) ∧ (∀ n, 0 ≤ weight L A n) ∧ ∑ n ∈ range (L + 1), weight L A n = 1 ∧
      (∑ n ∈ range (L + 1), (weight L A n : ℂ) •
        (Rot (prep g) (accept T T0 Pi P) ^ n * (Rot (prep g) (accept T T0 Pi P))† ^ (L - n))) ∘ₗ prep g
      = prep g ∘ₗ reject L A (clock T T0 g Pi P) := by
  have s : ∀ c : ℝ, 0 ≤ c → ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = c := fun c h => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]
  have a : (prep g : Reg (Fin (T + 1)) E →ₗ[ℂ] _)† ∘ₗ prep g = 1 := gram_eq Proj.one fun x => by
    rw [prep, col_norm, Fin.sum_univ_four]
    simp only [LinearMap.smul_apply, nsmul, Matrix.cons_val, Module.End.one_apply]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt g0, Real.sq_sqrt (by linarith)]; ring
  have y : Proj (accept T T0 Pi P) := blk_proj fun c => by
    fin_cases c; exacts [edges_proj hPi 0, edges_proj hPi 1, marks_proj hP hT, Proj.zero]
  have h : (prep g)† ∘ₗ accept T T0 Pi P ∘ₗ prep g = clock T T0 g Pi P := by
    rw [prep, adj_col, accept, blk_col, row_col, Fin.sum_univ_four]
    simp only [sym_adj (sym_rsmul sym_one _), Matrix.cons_val, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, s g g0,
      s 0.499 (by norm_num), clock, smul_add]
    simp
    rfl
  have t := turn_walk a y L A
  rw [h] at t
  exact ⟨a, y, t.1, (weight_spec hL A).1, (weight_spec hL A).2, t.2⟩

variable {F : Fmt} {A : Type} [Fintype A]
instance : NormedAddCommGroup (Reg (Fin (T + 1)) (Sp F A)) := inferInstance
instance : InnerProductSpace ℂ (Reg (Fin (T + 1)) (Sp F A)) := inferInstance
/-- |𝗏⟩ and the rotation R_B R_A for the pair (j, z) of a prover. -/
def Par.prep (P : Par) (F : Fmt) (A : Type) [Fintype A] :
    Reg (Fin (P.T + 1)) (Sp F A) →ₗ[ℂ] Reg (Fin 4) (Reg (Fin (P.T + 1)) (Sp F A)) :=
  TableFilling.prep (RealClock.pg P.T P.q F.r F.ϖ)
def Run.turn (u : Run F A) (V : Iop F) (out : A → F.Prf) (P : Par) (j : Fin F.r) (z : F.Pt) :
    Reg (Fin 4) (Reg (Fin (P.T + 1)) (Sp F A)) →ₗ[ℂ] Reg (Fin 4) (Reg (Fin (P.T + 1)) (Sp F A)) :=
  Rot (P.prep F A) (accept P.T P.T0 (u.won V out j z)
    fun t => fr (u.upto P.T0 * (u.upto t)†) (cell (F.enc (j, z)) (avg F.valid)))
theorem Run.rej_walk (hF : F.Hyp) (u : Run F A) (V : Iop F) (out : A → F.Prf) {P : Par}
    (hP : P.Ok F) (q0 : 0 ≤ P.q) (j : Fin F.r) (z : F.Pt) :
    Uni (u.turn V out P j z) ∧ (∀ n, 0 ≤ weight P.L P.A n) ∧ ∑ n ∈ range (P.L + 1), weight P.L P.A n = 1 ∧
      (∑ n ∈ range (P.L + 1), (weight P.L P.A n : ℂ) • (u.turn V out P j z ^ n * (u.turn V out P j z)† ^ (P.L - n)))
        ∘ₗ P.prep F A ∘ₗ hist P.T ∘ₗ u.won V out j z = P.prep F A ∘ₗ u.rej V out P j z := by
  have L0 : 0 < P.L := by exact_mod_cast (show (0 : ℝ) < P.L by linarith [hP.A, hP.L])
  obtain ⟨-, -, a, b, c, d⟩ := reject_walk (u.block V out P.T0 j z).hPi (u.block V out P.T0 j z).hP' hP.T0
    (pg_range hF hP q0).1.le (pg_range hF hP q0).2 L0 P.A
  exact ⟨a, b, c, congrArg (· ∘ₗ hist P.T ∘ₗ u.won V out j z) d⟩

end TableFilling
