import QuantumEngine.PurifiedRunMean
/-! Abstract steps for compressed queries: one compressed query, and the second stage. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- ‖T v‖ ≤ c ‖v‖. -/
def Bd (T : E →ₗ[ℂ] E) (c : ℝ) : Prop := ∀ v, ‖T v‖ ≤ c * ‖v‖
theorem bd_sq {T : E →ₗ[ℂ] E} {c : ℝ} (hc : 0 ≤ c) : Bd T c ↔ ∀ v, ‖T v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 :=
  forall_congr' fun v => by rw [← mul_pow, pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
theorem Bd.adj {T : E →ₗ[ℂ] E} {c : ℝ} (h : Bd T c) (hc : 0 ≤ c) : Bd T† c :=
  (bd_sq hc).2 (adj_bound (sq_nonneg c) ((bd_sq hc).1 h))
theorem Bd.mul {T U : E →ₗ[ℂ] E} {c d : ℝ} (h : Bd T c) (k : Bd U d) (hc : 0 ≤ c) : Bd (T * U) (c * d) := fun v =>
  (h _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k v) hc)
theorem Bd.con {T U : E →ₗ[ℂ] E} {d : ℝ} (h : Bd T 1) (k : Bd U d) : Bd (T * U) d := one_mul d ▸ h.mul k one_pos.le
theorem Bd.con' {T U : E →ₗ[ℂ] E} {c : ℝ} (h : Bd T c) (k : Bd U 1) (hc : 0 ≤ c) : Bd (T * U) c := mul_one c ▸ h.mul k hc
theorem Bd.mono {T : E →ₗ[ℂ] E} {c d : ℝ} (h : Bd T c) (k : c ≤ d) : Bd T d := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right k (norm_nonneg v))
theorem Bd.add {T U : E →ₗ[ℂ] E} {c d : ℝ} (h : Bd T c) (k : Bd U d) : Bd (T + U) (c + d) := fun v =>
  (norm_add_le _ _).trans ((add_le_add (h v) (k v)).trans_eq (add_mul _ _ _).symm)
theorem Bd.sub {T U : E →ₗ[ℂ] E} {c d : ℝ} (h : Bd T c) (k : Bd U d) : Bd (T - U) (c + d) := fun v =>
  (norm_sub_le _ _).trans ((add_le_add (h v) (k v)).trans_eq (add_mul _ _ _).symm)
theorem Bd.two {T : E →ₗ[ℂ] E} {c : ℝ} (h : Bd T c) : Bd (2 * T) (2 * c) := by rw [two_mul, two_mul]; exact h.add h
theorem uni_bd {U : E →ₗ[ℂ] E} (u : Uni U) : Bd U 1 := (bd_sq one_pos.le).2 fun v => by rw [u.norm]; simp
theorem proj_bd {P : E →ₗ[ℂ] E} (p : Proj P) : Bd P 1 := fun v => by rw [one_mul]; exact p.le' v

/-- C = 1 − 2Q swaps ⊥ and +; O is the query, zero on ⊥; A is half its mean; K is O − A off ⊥. -/
structure Qry (Q O A K : E →ₗ[ℂ] E) (κ : ℝ) : Prop where
  q : Proj Q
  o : Bd O 1
  a : Bd A (1 / 2)
  k : Bd K κ
  κ0 : 0 ≤ κ
  qo : Bd (Q * O) √(1 / 2)
  oq : Bd (O * Q) √(1 / 2)
  mean : Q * O * Q = A * Q
  qa : Commute Q A
/-- S is a set of values of density at most 2s². -/
structure Thin (Q O A K S : E →ₗ[ℂ] E) (s : ℝ) : Prop where
  p : Proj S
  s0 : 0 ≤ s
  qs : Bd (Q * S) s
  so : Commute S O
  sa : Commute S A
  sk : Commute S K
  k : (O - A) * S = K * S
/-- The compressed query, and the part that keeps S and its complement and is O on S. -/
def cq (Q O : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (1 - 2 * Q) * O * (1 - 2 * Q)
def cq0 (Q O S : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (1 - S) * cq Q O * (1 - S) + S * O
section one
variable {Q O A K S : E →ₗ[ℂ] E} {κ s : ℝ} (h : Qry Q O A K κ) (t : Thin Q O A K S s)
include h
theorem Qry.adj : Qry Q O† A† K† κ := by
  have q := sym_adj h.q.sym
  refine ⟨h.q, h.o.adj one_pos.le, h.a.adj (by norm_num), h.k.adj h.κ0, h.κ0, ?_, ?_, ?_, comm_adj h.q.sym h.qa⟩
  · simpa only [adj_mul, q] using h.oq.adj (Real.sqrt_nonneg _)
  · simpa only [adj_mul, q] using h.qo.adj (Real.sqrt_nonneg _)
  · have := congrArg LinearMap.adjoint h.mean
    rwa [adj_mul, adj_mul, adj_mul, q, ← mul_assoc, comm_adj h.q.sym h.qa] at this
theorem Qry.cq_bd : Bd (cq Q O) 1 := ((uni_bd (Uni.refl h.q)).con h.o).con (uni_bd (Uni.refl h.q))
theorem Qry.cq_adj : (cq Q O)† = cq Q O† := by
  have s : (1 - 2 * Q)† = 1 - 2 * Q := by rw [two_mul]; exact sym_adj (sym_one.sub (h.q.sym.add h.q.sym))
  rw [cq, adj_mul, adj_mul, s, cq, mul_assoc]
include t
omit h in
theorem Thin.adj : Thin Q O† A† K† S s := by
  refine ⟨t.p, t.s0, t.qs, comm_adj t.p.sym t.so, comm_adj t.p.sym t.sa, comm_adj t.p.sym t.sk, ?_⟩
  have := congrArg LinearMap.adjoint (((t.so.sub_right t.sa).eq.trans t.k).trans t.sk.eq.symm)
  rwa [adj_mul, adj_mul, sym_adj t.p.sym, map_sub] at this
theorem Thin.sq (v : E) : ‖S (Q v)‖ ≤ s * ‖Q v‖ := by
  have := t.qs.adj t.s0 (Q v)
  rwa [adj_mul, sym_adj h.q.sym, sym_adj t.p.sym, Module.End.mul_apply, h.q.ap] at this
/-- On S the compressed query differs from O by at most s√(4κ² + 2). -/
theorem Thin.se : Bd (S * (cq Q O - O)) (s * √(4 * κ ^ 2 + 2)) := by
  have e : S * (cq Q O - O) = -(2 * (K * (S * Q) + S * (Q * (O * (1 - Q))))) := by
    rw [← mul_assoc K, ← t.k, ← (t.so.sub_right t.sa).eq, mul_assoc S, sub_mul O, ← h.mean, cq]; noncomm_ring
  have s0 := t.s0
  have κ0 := h.κ0
  intro v
  have a := (h.k _).trans (mul_le_mul_of_nonneg_left (t.sq h v) κ0)
  have b := (t.sq h (O ((1 - Q) v))).trans (mul_le_mul_of_nonneg_left (h.qo _) s0)
  have p := h.q.pyth v
  have c : 2 * (κ * ‖Q v‖ + √(1 / 2) * ‖(1 - Q) v‖) ≤ √(4 * κ ^ 2 + 2) * ‖v‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow _ ‖v‖, Real.sq_sqrt (by positivity), ← p]
    have w := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    generalize √(1 / 2 : ℝ) = z at *
    have : (4 * κ ^ 2 + 2 : ℝ) = 4 * (κ ^ 2 + z ^ 2) := by rw [w]; ring
    rw [this]; nlinarith [sq_nonneg (κ * ‖(1 - Q) v‖ - z * ‖Q v‖)]
  have d := (norm_add_le _ _).trans (add_le_add a b)
  rw [e, LinearMap.neg_apply, norm_neg, two_mul, LinearMap.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add d d).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left c s0]
theorem Thin.es : Bd ((cq Q O - O) * S) (s * √(4 * κ ^ 2 + 2)) := by
  have := (t.adj.se h.adj).adj (mul_nonneg t.s0 (Real.sqrt_nonneg _))
  rwa [← h.cq_adj, adj_mul, map_sub, adjoint_adjoint, adjoint_adjoint, sym_adj t.p.sym] at this
/-- Between two copies of S the compressed query differs from O by at most 6s². -/
theorem Thin.ses : Bd (S * (cq Q O - O) * S) (6 * s ^ 2) := by
  have x : Bd (S * Q * S) (s * s) := fun v => (t.sq h (S v)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (t.qs v) t.s0)
  have e : S * (cq Q O - O) * S = 2 * (2 * (A * (S * Q * S)) - O * (S * Q * S) - S * Q * S * O) := by
    rw [← mul_assoc A, ← mul_assoc A, ← t.sa.eq, mul_assoc S A, ← h.mean, mul_assoc _ S O, t.so.eq, ← mul_assoc O,
      ← mul_assoc O S Q, show O * S * Q = S * O * Q by rw [t.so.eq], cq]; noncomm_ring
  rw [e]
  exact ((((h.a.mul x (by norm_num)).two.sub (h.o.con x)).sub (x.con' h.o (mul_self_nonneg s))).two).mono
    (le_of_eq (by ring))
theorem Thin.rest : cq Q O - cq0 Q O S
    = S * (cq Q O - O) * S + S * (cq Q O - O) * (1 - S) + (1 - S) * ((cq Q O - O) * S) := by
  have : S * O * S = O * S := by rw [t.so.eq, mul_assoc, t.p.idem]
  calc _ = S * (cq Q O - O) * S + S * (cq Q O - O) * (1 - S) + (1 - S) * ((cq Q O - O) * S)
        + (O * S - S * O * S) := by rw [cq0]; noncomm_ring
    _ = _ := by rw [this, sub_self, add_zero]
theorem Thin.cq0_bd : Bd (cq0 Q O S) 1 := (bd_sq one_pos.le).2 fun v => by
  have a := (bd_sq one_pos.le).1 ((proj_bd t.p.compl).con h.cq_bd) ((1 - S) v)
  have b := (bd_sq one_pos.le).1 h.o (S v)
  rw [show O (S v) = S (O v) from (LinearMap.congr_fun t.so.eq v).symm] at b
  rw [show cq0 Q O S v = S (O v) + (1 - S) (cq Q O ((1 - S) v)) from add_comm _ _, t.p.split, ← t.p.pyth v]
  rw [Module.End.mul_apply] at a
  linarith
theorem Thin.rest_bd {r : ℝ} (r0 : 0 ≤ r)
    (hr : (s * √(4 * κ ^ 2 + 2)) ^ 2 + (6 * s ^ 2) ^ 2 + s * √(4 * κ ^ 2 + 2) * (6 * s ^ 2) ≤ r ^ 2) :
    Bd (cq Q O - cq0 Q O S) r := (bd_sq r0).2 fun v => by
  have a := t.ses h (S v)
  have b := t.se h ((1 - S) v)
  have c := ((proj_bd t.p.compl).con (t.es h)) (S v)
  have b0 : 0 ≤ s * √(4 * κ ^ 2 + 2) := mul_nonneg t.s0 (Real.sqrt_nonneg _)
  have d0 : 0 ≤ 6 * s ^ 2 := by positivity
  simp only [Module.End.mul_apply, t.p.ap] at a b c
  have ab := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add a b)) 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [t.rest h]
  simp only [LinearMap.add_apply, Module.End.mul_apply]
  rw [← map_add] at ab ⊢
  rw [t.p.split]
  refine (add_le_add ab c2).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))
  rw [← t.p.pyth v]
  generalize s * √(4 * κ ^ 2 + 2) = β at *
  generalize 6 * s ^ 2 = d at *
  nlinarith [mul_nonneg (mul_nonneg b0 d0) (sq_nonneg (‖S v‖ - ‖(1 - S) v‖)), sq_nonneg (d * ‖(1 - S) v‖)]
variable {I I0 : E →ₗ[ℂ] E} (cS : Commute I S) (cO : Commute I O) (c0 : Commute I0 S) (c1 : Commute I0 Q)
  (c2 : Commute I0 O) (e : I * (1 - S) = I0 * (1 - S))
omit h t in
include c1 c2 in
theorem cq_comm : Commute I0 (cq Q O) := by
  have : Commute I0 (1 - 2 * Q) := by rw [two_mul]; exact (Commute.one_right _).sub_right (c1.add_right c1)
  exact (this.mul_right c2).mul_right this
include cS cO c0 c1 c2 e
omit h t in
/-- A predicate that off S does not read the cell is kept. -/
theorem cq0_comm : Commute I (cq0 Q O S) := by
  have a : Commute I (1 - S) := (Commute.one_right _).sub_right cS
  have b : Commute I0 (1 - S) := (Commute.one_right _).sub_right c0
  refine Commute.add_right ?_ (cS.mul_right cO)
  show _ = _
  rw [← mul_assoc, ← mul_assoc, e, mul_assoc _ _ I, ← a.eq, e, b.eq, mul_assoc _ I0, (cq_comm c1 c2).eq, ← b.eq]
  simp only [mul_assoc]
theorem Thin.iri (pI : Proj I) (z : I * S * I0 = 0) (z' : I0 * S * I = 0) :
    Bd (I * (cq Q O - cq0 Q O S) * I) (6 * s ^ 2) := by
  have a : Commute I (1 - S) := (Commute.one_right _).sub_right cS
  have b : Commute I0 (1 - S) := (Commute.one_right _).sub_right c0
  have c : Commute I0 (cq Q O - O) := (cq_comm c1 c2).sub_right c2
  have z1 : I * (S * (cq Q O - O) * (1 - S)) * I = 0 := by
    rw [mul_assoc, mul_assoc, ← a.eq, e, mul_assoc S, ← mul_assoc _ I0, ← c.eq, ← mul_assoc, mul_assoc I0, ← mul_assoc, z,
      zero_mul]
  have z2 : I * ((1 - S) * ((cq Q O - O) * S)) * I = 0 := by
    rw [← mul_assoc, e, b.eq, mul_assoc _ I0, ← mul_assoc I0, c.eq, mul_assoc, mul_assoc _ I0, mul_assoc, z', mul_zero,
      mul_zero]
  rw [t.rest h, mul_add, mul_add, add_mul, add_mul, z1, z2, add_zero, add_zero]
  exact ((proj_bd pI).con (t.ses h)).con' (proj_bd pI) (by positivity)
end one

/-- V_n A_(n−1) ⋯ V_1 A_0 V_0. -/
def prd (V A : ℕ → E →ₗ[ℂ] E) : ℕ → E →ₗ[ℂ] E
  | 0 => V 0
  | n + 1 => V (n + 1) * (A n * prd V A n)
section two
variable {V A A0 : ℕ → E →ₗ[ℂ] E} {I Q : E →ₗ[ℂ] E} {r : ℝ}
theorem prd_bd (v : ∀ n, Bd (V n) 1) (a : ∀ n, Bd (A n) 1) : ∀ n, Bd (prd V A n) 1
  | 0 => v 0
  | n + 1 => (v _).con ((a n).con (prd_bd v a n))
theorem prd_comm (v : ∀ n, Commute I (V n)) (a : ∀ n, Commute I (A n)) : ∀ n, Commute I (prd V A n)
  | 0 => v 0
  | n + 1 => (v _).mul_right ((a n).mul_right (prd_comm v a n))
variable (v : ∀ n, Bd (V n) 1) (a : ∀ n, Bd (A n) 1) (a0 : ∀ n, Bd (A0 n) 1) (r0 : 0 ≤ r) (hr : ∀ n, Bd (A n - A0 n) r)
include v a a0 r0 hr
theorem prd_diff (n : ℕ) : Bd (prd V A n - prd V A0 n) (n * r) := by
  induction n with
  | zero => intro x; simp [prd]
  | succ n ih =>
    rw [show prd V A (n + 1) - prd V A0 (n + 1) = V (n + 1) * (A0 n * (prd V A n - prd V A0 n) + (A n - A0 n) * prd V A n)
      by rw [prd, prd]; noncomm_ring]
    exact ((v _).con (((a0 n).con ih).add ((hr n).con' (prd_bd v a n) r0))).mono (le_of_eq (by push_cast; ring))
variable (pI : Proj I) (cv : ∀ n, Commute I (V n)) (ca : ∀ n, Commute I (A0 n)) (hi : ∀ n, Bd (I * (A n - A0 n) * I) (r ^ 2))
include pI cv ca hi
theorem prd_ret (n : ℕ) : Bd (I * (prd V A n - prd V A0 n) * I) (n * (n + 1) / 2 * r ^ 2) := by
  induction n with
  | zero => intro x; simp [prd]
  | succ n ih =>
    have e : prd V A0 n * I = I * prd V A0 n * I := by rw [(prd_comm cv ca n).eq, mul_assoc, pI.idem]
    rw [show I * (prd V A (n + 1) - prd V A0 (n + 1)) * I = V (n + 1) * (A0 n * (I * (prd V A n - prd V A0 n) * I)
        + I * (A n - A0 n) * I * (prd V A0 n * I) + I * ((A n - A0 n) * (prd V A n - prd V A0 n)) * I) by
      rw [mul_assoc _ I (_ * I), ← mul_assoc I (prd V A0 n), ← e, ← mul_assoc (A0 n), ← mul_assoc (A0 n), ← (ca n).eq,
        prd, prd, ← mul_sub, ← mul_assoc I, (cv _).eq]
      noncomm_ring]
    exact ((v _).con ((((a0 n).con ih).add ((hi n).con' ((prd_bd v a0 n).con (proj_bd pI)) (sq_nonneg r))).add
      (((proj_bd pI).con ((hr n).mul (prd_diff v a a0 r0 hr n) r0)).con' (proj_bd pI) (by positivity)))).mono
      (le_of_eq (by push_cast; ring))
/-- The verdict on g + b against the verdict of the class-keeping run on g. -/
theorem verdict (pQ : Proj Q) (cq : Commute I Q) (n : ℕ) {g : E} (hg : I g = g) (b : E) :
    -(2 * (‖g‖ * (n * (n + 1) / 2 * r ^ 2 * ‖g‖ + ‖I b‖ + n * r * ‖b‖)))
      ≤ ‖Q (prd V A n (g + b))‖ ^ 2 - ‖Q (prd V A0 n g)‖ ^ 2 ∧
    ‖Q (prd V A n (g + b))‖ ^ 2 - ‖Q (prd V A0 n g)‖ ^ 2
      ≤ 2 * (‖g‖ * (n * (n + 1) / 2 * r ^ 2 * ‖g‖ + ‖I b‖ + n * r * ‖b‖)) + (n * r * ‖g‖ + ‖b‖) ^ 2 := by
  have d := prd_diff v a a0 r0 hr n
  have c := prd_comm cv ca n
  have rt := prd_ret v a a0 r0 hr pI cv ca hi n g
  have w := prd_bd v a n
  have w0 := prd_bd v a0 n
  generalize prd V A n = W at *
  generalize prd V A0 n = W0 at *
  set e := (W - W0) g + W b with he
  have e1 : ‖Q e‖ ≤ n * r * ‖g‖ + ‖b‖ := (pQ.le' _).trans ((norm_add_le _ _).trans (add_le_add (d g) (by simpa using w b)))
  have e2 : ‖I e‖ ≤ n * (n + 1) / 2 * r ^ 2 * ‖g‖ + ‖I b‖ + n * r * ‖b‖ := by
    rw [show I e = (I * (W - W0) * I) g + W0 (I b) + I ((W - W0) b) by
      simp only [he, Module.End.mul_apply, hg, map_add, LinearMap.sub_apply, map_sub,
        show I (W0 b) = W0 (I b) from LinearMap.congr_fun c.eq b]; abel]
    exact norm_add₃_le.trans (add_le_add (add_le_add rt (by simpa using w0 (I b))) ((pI.le' _).trans (d b)))
  have e3 : ‖Q (W0 g)‖ ≤ ‖g‖ := (pQ.le' _).trans (by simpa using w0 g)
  have e4 : ⟪Q (W0 g), Q e⟫_ℂ = ⟪Q (W0 g), I e⟫_ℂ := by
    rw [← pQ.sym, pQ.ap, ← pI.sym, show I (Q (W0 g)) = Q (W0 (I g)) from LinearMap.congr_fun (cq.mul_right c).eq g, hg]
  have e5 : |(⟪Q (W0 g), I e⟫_ℂ).re| ≤ _ := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul e3 e2 (norm_nonneg _) (norm_nonneg _)))
  rw [show W (g + b) = W0 g + e by simp only [he, map_add, LinearMap.sub_apply]; abel, map_add, nadd, e4]
  have := pow_le_pow_left₀ (norm_nonneg _) e1 2
  rw [abs_le] at e5
  constructor <;> nlinarith [sq_nonneg ‖Q e‖, e5.1, e5.2]
end two

theorem fam {ι : Type} [Fintype ι] (x g b i : ι → ℝ) {c u β γ : ℝ} (c0 : 0 ≤ c) (u0 : 0 ≤ u) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ)
    (hg : ∑ j, g j ^ 2 ≤ 1) (hb : ∑ j, b j ^ 2 ≤ β ^ 2) (hi : ∑ j, i j ^ 2 ≤ γ ^ 2)
    (h : ∀ j, -(2 * (g j * (c * g j + i j + u * b j))) ≤ x j ∧
      x j ≤ 2 * (g j * (c * g j + i j + u * b j)) + (u * g j + b j) ^ 2) :
    -(2 * (c + γ + u * β)) ≤ ∑ j, x j ∧ ∑ j, x j ≤ 2 * (c + γ + u * β) + (u + β) ^ 2 := by
  have cs : ∀ (f : ι → ℝ) (z : ℝ), 0 ≤ z → ∑ j, f j ^ 2 ≤ z ^ 2 → ∑ j, g j * f j ≤ z := fun f z z0 hf =>
    (le_abs_self _).trans (abs_le_of_sq_le_sq' ((Finset.sum_mul_sq_le_sq_mul_sq univ g f).trans
      ((mul_le_mul hg hf (by positivity) one_pos.le).trans_eq (one_mul _))) z0 |> abs_le.2)
  have a1 := mul_le_mul_of_nonneg_left hg c0
  have a2 := cs i γ γ0 hi
  have a3 := mul_le_mul_of_nonneg_left (cs b β β0 hb) u0
  have a4 := mul_le_mul_of_nonneg_left hg (sq_nonneg u)
  have e1 : ∑ j, 2 * (g j * (c * g j + i j + u * b j))
      = 2 * (c * ∑ j, g j ^ 2 + ∑ j, g j * i j + u * ∑ j, g j * b j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, (u * g j + b j) ^ 2 = u ^ 2 * ∑ j, g j ^ 2 + 2 * (u * ∑ j, g j * b j) + ∑ j, b j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have l := Finset.sum_le_sum fun j (_ : j ∈ univ) => (h j).1
  have r := Finset.sum_le_sum fun j (_ : j ∈ univ) => (h j).2
  rw [Finset.sum_neg_distrib, e1] at l
  rw [Finset.sum_add_distrib, e1, e2] at r
  constructor <;> nlinarith

end QueryEngine
