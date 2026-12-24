import Mathlib
import SignedWalk
/-! Attackers on a purified random oracle, and the proof that they meet the hypotheses of the clock bound. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace RealClock
open Classical
variable {E C : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup C] [InnerProductSpace ℝ C]

section diag
variable {ι : Type} [Fintype ι]
/-- Σ_i |i⟩⟨i| ⊗ X_i. -/
def blk (X : ι → E →ₗ[ℝ] E) : Reg ι E →ₗ[ℝ] Reg ι E where
  toFun x := WithLp.toLp 2 fun i => X i (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
@[simp] theorem blk_ap (X : ι → E →ₗ[ℝ] E) (x : Reg ι E) (i : ι) : blk X x i = X i (x i) := rfl
theorem blk_proj {X : ι → E →ₗ[ℝ] E} (h : ∀ i, Proj (X i)) : Proj (blk X) :=
  ⟨fun x y => by simp only [PiLp.inner_apply, blk_ap, (h _).sym], fun x => by ext1 i; exact (h i).idem _⟩
/-- The projector of a predicate on basis states. -/
def pj (p : ι → Prop) : Reg ι E →ₗ[ℝ] Reg ι E := blk fun i => if p i then 1 else 0
theorem pj_ap (p : ι → Prop) (x : Reg ι E) (i : ι) : pj p x i = if p i then x i else 0 := by
  rw [pj, blk_ap]; split_ifs <;> rfl
theorem pj_proj (p : ι → Prop) : Proj (pj p : Reg ι E →ₗ[ℝ] _) :=
  blk_proj fun i => by split_ifs; exacts [Proj.one, Proj.zero]
theorem nsq (x : Reg ι E) : ‖x‖^2 = ∑ i, ‖x i‖^2 := PiLp.norm_sq_eq_of_L2 _ x
theorem pj_fib {κ : Type} [Fintype κ] (f : ι → κ) (x : Reg ι E) : ∑ k, ‖pj (f · = k) x‖^2 = ‖x‖^2 := by
  simp only [nsq, pj_ap]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_eq_single (f i) (fun k _ ne => by simp [ne.symm]) (by simp)]; simp
theorem pj_sum {κ : Type} [Fintype κ] (f : ι → κ) (x : Reg ι E) : ∑ k, pj (f · = k) x = x := by
  ext1 i; simp [pj_ap]
end diag

variable {Y R A : Type} [Fintype Y] [Fintype R] [Fintype A]
/-- The state space: one cell for each point y, holding its answer, and work registers with basis A.  With C = ℂ this
is a complex space with the inner product Re⟨·|·⟩, and a unitary is an isometry of it. -/
abbrev Sp (Y R A C : Type) := Reg (Y → R) (Reg A C)
/-- The projector of a predicate on the cells and the work registers. -/
def pr (p : (Y → R) → A → Prop) : Sp Y R A C →ₗ[ℝ] Sp Y R A C := blk fun f => pj (p f)
/-- The projector on the uniform state over S in the cell of y. -/
def unif (y : Y) (S : Finset R) : Reg (Y → R) E →ₗ[ℝ] Reg (Y → R) E where
  toFun x := WithLp.toLp 2 fun f => if f y ∈ S then (#S : ℝ)⁻¹ • ∑ c ∈ S, x (Function.update f y c) else 0
  map_add' x z := by ext1 f; simp only [PiLp.add_apply]; split_ifs <;> simp [sum_add_distrib]
  map_smul' c x := by ext1 f; simp only [PiLp.smul_apply]; split_ifs <;> simp [smul_sum, smul_comm c]
theorem unif_ap (y : Y) (S : Finset R) (x : Reg (Y → R) E) (f) :
    unif y S x f = if f y ∈ S then (#S : ℝ)⁻¹ • ∑ c ∈ S, x (Function.update f y c) else 0 := rfl
theorem unif_cell (y : Y) {S D : Finset R} (h : D ⊆ S) (x : Reg (Y → R) E) :
    unif y S (pj (· y ∈ D) (unif y S x)) = ((#D : ℝ) / #S) • unif y S x := by
  ext1 f
  simp only [unif_ap, pj_ap, PiLp.smul_apply, Function.update_self, Function.update_idem]
  split_ifs
  · rw [← sum_subset h fun c _ n => if_neg n, sum_congr rfl fun c m => if_pos m, sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  · simp
theorem unif_proj (y : Y) {S : Finset R} (hS : S.Nonempty) : Proj (unif y S : Reg (Y → R) E →ₗ[ℝ] _) := by
  refine ⟨fun x z => ?_, fun x => ?_⟩
  · have k : ∀ x z : Reg (Y → R) E, ⟪unif y S x, z⟫ = ∑ p : (Y → R) × R,
        if p.1 y ∈ S ∧ p.2 ∈ S then (#S : ℝ)⁻¹ * ⟪x (Function.update p.1 y p.2), z p.1⟫ else 0 := fun x z => by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun f _ => ?_
      rw [unif_ap]; split_ifs with c
      · simp [c, inner_smul_left, sum_inner, mul_sum]
      · simp [c]
    rw [real_inner_comm _ x, k, k]
    refine Fintype.sum_bijective (fun p => (Function.update p.1 y p.2, p.1 y))
      (Function.Involutive.bijective fun p => by simp) _ _ fun p => ?_
    simp [and_comm, real_inner_comm]
  · have := unif_cell y (Subset.refl S) x
    rw [div_self (by exact_mod_cast hS.card_pos.ne'), one_smul] at this
    rw [← this]; congr 1; rw [this]; ext1 f; rw [pj_ap, unif_ap]; split_ifs <;> rfl
theorem unif_blk (y : Y) (S : Finset R) (X : E →ₗ[ℝ] E) (x : Reg (Y → R) E) :
    blk (fun _ => X) (unif y S x) = unif y S (blk (fun _ => X) x) := by
  ext1 f; simp only [blk_ap, unif_ap]; split_ifs <;> simp

/-- An attacker with T₀ steps.  Every step is controlled on the cells.  At the times Qs it is a query: it keeps the
point inp t that its input register names, and depends only on the cell of that point.  At other times it ignores the
cells. -/
structure Attacker (Y R A C : Type) [Fintype A] [NormedAddCommGroup C] [InnerProductSpace ℝ C] (T0 : ℕ)
    (Qs : Finset ℕ) where
  U : ℕ → (Y → R) → Reg A C ≃ₗᵢ[ℝ] Reg A C
  inp : ℕ → A → Y
  init : Reg A C
  unit : ‖init‖ = 1
  times : Qs ⊆ range T0
  keep : ∀ t ∈ Qs, ∀ f y x, pj (inp t · = y) (U t f x) = U t f (pj (inp t · = y) x)
  cell : ∀ t ∈ Qs, ∀ f f' y x, f y = f' y → U t f (pj (inp t · = y) x) = U t f' (pj (inp t · = y) x)
  idle : ∀ t ∉ Qs, ∀ f f', U t f = U t f'
/-- The marked times: T₀, the queries and the times just after them. -/
def marked (T0 : ℕ) (Qs : Finset ℕ) : Finset ℕ := insert T0 (Qs ∪ Qs.image (· + 1))
namespace Attacker
variable {T0 : ℕ} {Qs : Finset ℕ} (a : Attacker Y R A C T0 Qs)
def step (t : ℕ) : Sp Y R A C ≃ₗᵢ[ℝ] Sp Y R A C := LinearIsometryEquiv.piLpCongrRight 2 (a.U t)
/-- The first t steps. -/
def upto : ℕ → Sp Y R A C ≃ₗᵢ[ℝ] Sp Y R A C
  | 0 => .refl ℝ _
  | t + 1 => (upto t).trans (a.step t)
/-- All cells uniform. -/
def start : Sp Y R A C := WithLp.toLp 2 fun _ => (√(Fintype.card (Y → R)))⁻¹ • a.init
/-- The final state φ. -/
def final : Sp Y R A C := a.upto T0 a.start
/-- X at time t, in the frame of time T₀. -/
def frame (t : ℕ) (X : Sp Y R A C →ₗ[ℝ] Sp Y R A C) : Sp Y R A C →ₗ[ℝ] Sp Y R A C :=
  (a.upto T0).toLinearEquiv.toLinearMap ∘ₗ (a.upto t).symm.toLinearEquiv.toLinearMap ∘ₗ X ∘ₗ
    (a.upto t).toLinearEquiv.toLinearMap ∘ₗ (a.upto T0).symm.toLinearEquiv.toLinearMap

theorem frame_ap (t X x) : a.frame t X x = a.upto T0 ((a.upto t).symm (X (a.upto t ((a.upto T0).symm x)))) := rfl
theorem step_ap (t) (x : Sp Y R A C) (f) : a.step t x f = a.U t f (x f) := rfl
theorem frame_proj (t) {X} (h : Proj X) : Proj (a.frame t X) :=
  ⟨fun x y => by
    simp only [frame_ap]
    rw [← (a.upto T0).symm.inner_map_map, ← (a.upto t).inner_map_map, ← (a.upto T0).symm.inner_map_map x,
      ← (a.upto t).inner_map_map ((a.upto T0).symm x)]
    simp [h.sym], fun x => by simp [frame_ap, h.idem]⟩
theorem frame_top (X) : a.frame T0 X = X := by ext1 x; simp [frame_ap]
theorem frame_succ (t) {X} (h : ∀ x, X (a.step t x) = a.step t (X x)) : a.frame (t+1) X = a.frame t X := by
  ext1 x; simp [frame_ap, upto, h]
theorem frame_cell (p : (Y → R) → Prop) (t) : a.frame t (pj p) = pj p := by
  have : ∀ t, a.frame t (pj p) = a.frame 0 (pj p) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [a.frame_succ t fun x => by ext1 f; simp only [pj_ap, step_ap]; split_ifs <;> simp, ih]
  rw [this, ← this T0, frame_top]
theorem frame_mul (t X Z x) : a.frame t X (a.frame t Z x) = a.frame t (X ∘ₗ Z) x := by simp [frame_ap]
theorem frame_comm (t) {X Z : Sp Y R A C →ₗ[ℝ] Sp Y R A C} (h : ∀ x, X (Z x) = Z (X x)) (x) :
    a.frame t X (a.frame t Z x) = a.frame t Z (a.frame t X x) := by simp [frame_ap, h]
theorem frame_norm (t X x) : ‖a.frame t X x‖ = ‖X (a.upto t ((a.upto T0).symm x))‖ := by simp [frame_ap]
/-- Step t queries y, or at T₀ the output names y. -/
def names (pt : A → Y) (y : Y) (t : ℕ) : Sp Y R A C →ₗ[ℝ] Sp Y R A C :=
  blk fun _ => pj fun b => if t < T0 then t ∈ Qs ∧ a.inp t b = y else pt b = y
theorem names_step (pt y) {t} (ht : t < T0) (x) : a.names pt y t (a.step t x) = a.step t (a.names pt y t x) := by
  ext1 f
  simp only [names, blk_ap, step_ap, if_pos ht]
  by_cases q : t ∈ Qs
  · simpa only [q, true_and] using a.keep t q f y (x f)
  · have : ∀ z : Reg A C, pj (fun b => t ∈ Qs ∧ a.inp t b = y) z = 0 := fun z => by ext1 b; simp [pj_ap, q]
    rw [this, this, map_zero]
theorem unif_step (pt y) (S : Finset R) {t} (ht : t < T0) (z) (h : a.names pt y t z = 0) :
    unif y S (a.step t z) = a.step t (unif y S z) := by
  ext1 f
  simp only [unif_ap, step_ap]
  split_ifs
  swap; · rw [map_zero]
  rw [map_smul, map_sum]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  by_cases q : t ∈ Qs
  · rw [← pj_sum (a.inp t) (z _), map_sum, map_sum]
    refine sum_congr rfl fun y' _ => ?_
    by_cases e : y' = y
    · have := congrArg (· (Function.update f y c)) h
      simp only [names, blk_ap, if_pos ht, q, true_and, PiLp.zero_apply] at this
      rw [e, this, map_zero, map_zero]
    · exact a.cell t q _ _ _ _ (Function.update_of_ne e _ _)
  · rw [a.idle t q _ f]
theorem frame_unif (y : Y) {S D : Finset R} (h : D ⊆ S) (t x) : a.frame t (unif y S) (pj (· y ∈ D) (a.frame t (unif y S) x))
    = ((#D : ℝ) / #S) • a.frame t (unif y S) x := by
  rw [← a.frame_cell _ t]; simp [frame_ap, unif_cell y h]
theorem block [Nonempty R] (pt : A → Y) (y : Y) {Val : Finset R} (hV : Val.Nonempty) (w : (Y → R) → A → Prop)
    (w1 : ∀ f b, w f b → pt b = y ∧ f y ∈ Val) :
    Block T0 (#Val / Fintype.card R) (pj (· y ∈ Val)) (pr w) (fun t => a.frame t (unif y univ))
      (fun t => a.frame t (unif y Val)) fun t => a.frame t (a.names pt y t) where
  hV := pj_proj _
  hPi := blk_proj fun _ => pj_proj _
  hP t := a.frame_proj t (unif_proj y univ_nonempty)
  hP' t := a.frame_proj t (unif_proj y hV)
  hX t := a.frame_proj t (blk_proj fun _ => pj_proj _)
  dens := ⟨_, by positivity, le_rfl, a.frame_unif y (subset_univ _)⟩
  P'V t x := by
    rw [← a.frame_cell _ t]
    simp only [frame_ap, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    congr 2; ext1 f
    simp only [unif_ap, pj_ap, Function.update_self, Function.update_idem, mem_univ, if_true]
    split_ifs
    · rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hV.card_pos.ne'), one_smul]
    · rfl
  XV t x := by
    rw [← a.frame_cell _ t]
    exact a.frame_comm t (fun x => by ext1 f; simp only [names, blk_ap, pj_ap]; split_ifs <;> simp) x
  XP t := a.frame_comm t (unif_blk y _ _)
  XP1 t ht x := by
    rw [← a.frame_succ t (a.names_step pt y ht)]; exact a.frame_comm _ (unif_blk y _ _) x
  off t ht x h := by
    have := a.unif_step pt y univ ht _ (by simpa [frame_ap] using h)
    simp [frame_ap, upto, this]
  XX t ht x := by
    rw [← a.frame_succ t (a.names_step pt y ht)]
    exact a.frame_comm _ (fun x => by ext1 f; ext1 b; simp only [names, blk_ap, pj_ap]; split_ifs <;> rfl) x
  PiV x := by
    ext1 f; ext1 b
    simp only [pr, blk_ap, pj_ap]; split_ifs with c d
    exacts [rfl, absurd (w1 f b c).2 d, rfl]
  PiX x := by
    rw [frame_top]; ext1 f; ext1 b
    simp only [pr, names, blk_ap, pj_ap, lt_irrefl, if_false]; split_ifs with c d
    exacts [rfl, absurd (w1 f b c).1 d, rfl]
theorem marks (pt y) : Marks T0 (marked T0 Qs) fun t => a.frame t (a.names pt y t) := by
  have z : ∀ t < T0, t ∉ Qs → a.frame t (a.names pt y t) = 0 := fun t ht q => by
    have : a.names pt y t = 0 := by ext1 x; ext1 f; ext1 b; simp [names, pj_ap, ht, q]
    ext1 x; simp [this, frame_ap]
  refine ⟨fun t m => ?_, fun t ht m => ?_⟩
  · simp only [marked, mem_insert, mem_union, mem_image] at m
    rcases m with rfl | m | ⟨s, m, rfl⟩
    · exact self_mem_range_succ _
    all_goals have := mem_range.1 (a.times m); exact mem_range.2 (by omega)
  · simp only [marked, mem_insert, mem_union, mem_image, not_or, not_exists, not_and] at m
    exact ⟨z t (lt_of_le_of_ne ht m.1) m.2.1, fun s e => z s (by omega) fun q => m.2.2 s q e.symm⟩
theorem final_norm [Nonempty R] : ‖a.final‖^2 = 1 := by
  have : (0:ℝ) < Fintype.card (Y → R) := by exact_mod_cast Fintype.card_pos
  rw [final, LinearIsometryEquiv.norm_map, nsq]
  simp only [start, norm_smul, a.unit, mul_one, norm_eq_abs, sq_abs, inv_pow, sq_sqrt this.le, sum_const, card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ this.ne']
theorem names_sum (pt t) (x : Sp Y R A C) : ∑ y, ‖a.frame t (a.names pt y t) x‖^2 ≤ if t < T0 ∧ t ∉ Qs then 0 else ‖x‖^2 := by
  simp only [frame_norm]
  rw [← (a.upto T0).symm.norm_map x, ← (a.upto t).norm_map ((a.upto T0).symm x)]
  generalize a.upto t ((a.upto T0).symm x) = z
  simp only [names, nsq (ι := Y → R), blk_ap]
  rw [sum_comm]
  by_cases c : t < T0
  · by_cases q : t ∈ Qs
    · simp only [c, q, if_true, true_and, pj_fib, not_true, if_false, le_refl]
    · simp [c, q, nsq, pj_ap]
  · simp only [c, if_false, false_and, pj_fib, le_refl]
end Attacker

theorem sparse {P B : E →ₗ[ℝ] E} (hP : Proj P) (hB : Proj B) {e : ℝ} (e0 : 0 ≤ e) (h : ∀ x, P (B (P x)) = e • P x) (z : E) :
    ‖P (B z)‖^2 ≤ e * ‖z‖^2 := by
  have a := VP hP hB h (P (B z))
  have b := real_inner_le_norm z (B (P (B z)))
  rw [hP.idem] at a
  rw [← hB.sym, hP.sq] at b
  by_contra c
  have := mul_le_mul b b (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg ‖z‖, mul_nonneg e0 (sq_nonneg ‖z‖)]

/-- The scheme with a plain digest.  The output registers hold a point pt and a message msg; k is the setup value. -/
structure Scheme (K Y R A Mg D : Type) where
  pt : A → Y
  msg : A → Mg
  h : K → Mg → D
  dig : Y → D
  Val : Finset R
  Win : K → A → R → Prop
namespace Scheme
variable {K Mg D : Type} [Fintype K] [Fintype Mg] (S : Scheme K Y R A Mg D) {T0 : ℕ} {Qs : Finset ℕ}
/-- Π_y: the output names y, the digest holds, the answer G(y) is valid, and Win holds. -/
def won (k : K) (y : Y) : Sp Y R A C →ₗ[ℝ] Sp Y R A C :=
  pr fun f b => S.pt b = y ∧ S.h k (S.msg b) = S.dig y ∧ f y ∈ S.Val ∧ S.Win k b (f y)
/-- The message register holds m. -/
def holds (m : Mg) : Sp Y R A C →ₗ[ℝ] Sp Y R A C := pr fun _ b => S.msg b = m
/-- Hypothesis (E). -/
def HypE (ε : ℝ) : Prop := ∀ k y m, #{ρ ∈ S.Val | ∃ b, S.pt b = y ∧ S.msg b = m ∧ S.Win k b ρ} ≤ ε * #S.Val
variable (w : K → ℝ) (a : K → Attacker Y R A C T0 Qs)
/-- The submitted vector: the part of the final state with setup k that wins at y. -/
def sub (k : K) (y : Y) : Sp Y R A C := S.won k y (√(w k) • (a k).final)
def winProb : ℝ := ∑ k, ∑ y, ‖S.sub w a k y‖^2
/-- The density ϖ of valid answers. -/
def ϖ : ℝ := #S.Val / Fintype.card R
/-- The test of length L at the point y. -/
def test (T L : ℕ) (q : ℝ) (k : K) (y : Y) : Sp Y R A C → ℝ :=
  clockTest T L (marked T0 Qs) (pg T q 1 S.ϖ) (S.won k y) fun t => (a k).frame t (unif y S.Val)
/-- The chance of the output 1 if m is left alone, minus that if it is measured. -/
def advantage (T L : ℕ) (q : ℝ) : ℝ :=
  ∑ k, ∑ y, (S.test a T L q k y (S.sub w a k y) - ∑ m, S.test a T L q k y (S.holds m (S.sub w a k y)))
/-- κ. -/
def kappa (T : ℕ) (q v : ℝ) : ℝ := (2*q + 1)^2 * v / ((T+1)^2 * QQ T q 1 v)

theorem sub_valid (k y) : ∑ m ∈ univ.filter (S.h k · = S.dig y), S.holds m (S.sub w a k y) = S.sub w a k y := by
  ext1 f; ext1 b
  simp only [WithLp.ofLp_sum, Finset.sum_apply, holds, sub, won, pr, blk_ap, pj_ap, sum_ite_eq, mem_filter, mem_univ, true_and]
  split_ifs with c d d
  exacts [rfl, rfl, absurd d.2.1 c, rfl]
theorem adv (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {q : ℝ} {T : ℕ} (hT : T0 ≤ T) (hq : #Qs ≤ q)
    (qT : q ≤ T) (b0 : 0 < S.winProb w a) :
    Adv T0 T (marked T0 Qs) q 1 S.ϖ (S.winProb w a) (fun i : K × Y => pj (· i.2 ∈ S.Val)) (fun i => S.won i.1 i.2)
      (fun i t => (a i.1).frame t (unif i.2 univ)) (fun i t => (a i.1).frame t (unif i.2 S.Val))
      (fun i t => (a i.1).frame t ((a i.1).names S.pt i.2 t)) fun i => √(w i.1) • (a i.1).final := by
  have : Nonempty R := hV.to_subtype.map Subtype.val
  have q0 : 0 ≤ q := le_trans (Nat.cast_nonneg _) hq
  have c0 : (0:ℝ) < #S.Val := by exact_mod_cast hV.card_pos
  have v0 : 0 < S.ϖ := div_pos c0 (by exact_mod_cast Fintype.card_pos)
  have v1 : S.ϖ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
  have nm : ∀ t, ∑ i : K × Y, ‖(a i.1).frame t ((a i.1).names S.pt i.2 t) (√(w i.1) • (a i.1).final)‖^2
      ≤ if t < T0 ∧ t ∉ Qs then 0 else 1 := fun t => by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun k _ => (a k).names_sum S.pt t (√(w k) • (a k).final)).trans ?_
    split_ifs
    · simp
    · refine le_of_eq (Eq.trans (sum_congr rfl fun k _ => ?_) w1)
      rw [norm_smul, mul_pow, (a k).final_norm, mul_one, norm_eq_abs, sq_abs, sq_sqrt (w0 k)]
  exact
    { blk := fun i => (a i.1).block S.pt i.2 hV _ fun _ _ c => ⟨c.1, c.2.2.1⟩
      mk' := fun i => (a i.1).marks _ _
      init := fun i => by
        rw [map_smul, Attacker.frame_ap, Attacker.final, LinearIsometryEquiv.symm_apply_apply]
        congr 2; ext1 f
        show unif i.2 univ (a i.1).start f = (a i.1).start f
        simp only [unif_ap, Attacker.start, mem_univ, if_true, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast univ_nonempty.card_pos.ne'), one_mul]
      hT := hT, q0 := q0, qT := qT, r1 := le_rfl, v0 := v0, v1 := v1, b0 := b0
      one := fun t _ => (nm t).trans (by split_ifs <;> norm_num)
      hq := (sum_le_sum (g := fun t => if t ∈ Qs then 1 else 0) fun t ht => (nm t).trans (by
        by_cases c : t ∈ Qs <;> simp [c, mem_range.1 ht])).trans (by
          rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
          exact le_trans (by exact_mod_cast card_le_card inter_subset_right) hq)
      out := (nm T0).trans (by simp)
      hb := by rw [one_mul, Fintype.sum_prod_type]; rfl }
theorem in_bad (k y m) (x : Sp Y R A C) :
    pj (· y ∈ {ρ ∈ S.Val | ∃ b, S.pt b = y ∧ S.msg b = m ∧ S.Win k b ρ}) (S.holds m (S.won k y x))
      = S.holds m (S.won k y x) := by
  ext1 f; rw [pj_ap]; split_ifs with c
  · rfl
  · ext1 b
    simp only [won, holds, pr, blk_ap, pj_ap, PiLp.zero_apply]
    split_ifs with d d'
    exacts [absurd (mem_filter.2 ⟨d'.2.2.1, b, d'.1, d, d'.2.2.2⟩) c, rfl, rfl]
theorem bad {ε : ℝ} (hV : S.Val.Nonempty) (hE : S.HypE ε) (k y m t) (x : Sp Y R A C) :
    ‖(a k).frame t (unif y S.Val) (S.holds m (S.won k y x))‖^2 ≤ ε * ‖S.holds m (S.won k y x)‖^2 := by
  have c0 : (0:ℝ) < #S.Val := by exact_mod_cast hV.card_pos
  have := sparse ((a k).frame_proj t (unif_proj y hV)) (pj_proj _) (by positivity)
    ((a k).frame_unif y (filter_subset (fun ρ => ∃ b, S.pt b = y ∧ S.msg b = m ∧ S.Win k b ρ) _) t)
    (S.holds m (S.won k y x))
  rw [S.in_bad] at this
  exact this.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ c0).2 (hE _ _ _)) (sq_nonneg _))
theorem bound [FiniteDimensional ℝ C] (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q b : ℝ}
    (ε0 : 0 ≤ ε) (hE : S.HypE ε) {T L : ℕ} (hT : T0 ≤ T) (T4 : 4000 ≤ T) (hq : #Qs ≤ q) (qT : q ≤ T) (hL : 2 ≤ L)
    (b0 : 0 < b) (hb : b ≤ S.winProb w a) :
    b * (max (Short.vt L / (Short.vt L + (Phi0 T q 1 S.ϖ b + 1000))) (1 - (Phi0 T q 1 S.ϖ b + 1000) / (4 * L^2))
      - Short.vt L * kappa T q S.ϖ * ε) ≤ |S.advantage w a T L q| := by
  have h := S.adv w a w0 w1 hV hT hq qT (b0.trans_le hb)
  have q0 := h.q0; have v0 := h.v0; have v1 := h.v1
  obtain ⟨p0, p1⟩ := pg_le q0 qT le_rfl v0 v1
  have t4 : (4000:ℝ) ≤ T := by exact_mod_cast T4
  have p2 : pg T q 1 S.ϖ ≤ 0.001 := p1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hM : ∀ i : K × Y, marked T0 Qs ⊆ range (T+1) := fun i => (h.mk' i).1.trans (range_mono (Nat.succ_le_succ hT))
  choose e θ s using fun i => spec_ex (h.blk i).hPi (h.blk i).hP' (hM i) p0.le p2
  have k := h.short_test_accept T4 (by rw [Fintype.sum_prod_type]; rfl) e θ s L hL (fun _ => S.holds) ε ε0
    (fun i x => by
      simp only [holds, pr, nsq (ι := Y → R), blk_ap]; rw [sum_comm]; simp only [pj_fib, le_refl])
    (fun i m x => by ext1 f; ext1 b; simp only [won, holds, pr, blk_ap, pj_ap]; split_ifs <;> rfl)
    (fun i m x t _ => S.bad a hV hE i.1 i.2 m t x)
  simp only [← fun i => clock_walk (h.blk i).hPi (h.blk i).hP' (hM i) p0.le p2 (s i) L] at k
  rw [← sum_sub_distrib, Fintype.sum_prod_type] at k
  have l2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have vt0 : 0 < Short.vt L := by unfold Short.vt; nlinarith
  have Q0 : 0 < QQ T q 1 S.ϖ := lt_of_lt_of_le (by positivity) (Qlo q0 qT le_rfl v0 v1)
  have m : (#(marked T0 Qs) : ℝ) ≤ 2 * q + 1 := by
    have : #(marked T0 Qs) ≤ #Qs + #Qs + 1 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
    have : (#(marked T0 Qs) : ℝ) ≤ #Qs + #Qs + 1 := by exact_mod_cast this
    linarith
  have κ : k0 T q 1 S.ϖ * (#(marked T0 Qs) / (T+1)) ≤ kappa T q S.ϖ :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (by positivity)) (by unfold k0; positivity)).trans_eq
      (by unfold k0 kappa; field_simp)
  have Φ : Phi0 T q 1 S.ϖ (S.winProb w a) ≤ Phi0 T q 1 S.ϖ b := by unfold Phi0; gcongr
  have Φ0 : 0 ≤ Phi0 T q 1 S.ϖ (S.winProb w a) := by unfold Phi0; positivity
  set x := max _ _ - Short.vt L * kappa T q S.ϖ * ε
  rcases le_total x 0 with c | c
  · exact (mul_nonpos_of_nonneg_of_nonpos b0.le c).trans (abs_nonneg _)
  · refine le_trans (mul_le_mul hb ?_ c (b0.le.trans hb)) (k.trans (le_abs_self _))
    refine sub_le_sub (max_le_max ?_ ?_) ?_ <;> gcongr
end Scheme

theorem long_length {T L : ℕ} {q v b : ℝ} (T4 : 4000 ≤ T) (b0 : 0 < b) (b1 : b ≤ 1) (hQ : 2^10 ≤ QQ T q 1 v)
    (hL : L = ⌈√(Phi0 T q 1 v b)⌉₊) : L ≤ 2.28 * (T+1) * √(QQ T q 1 v / b) ∧ Phi0 T q 1 v b ≤ L^2 ∧ 4000 ≤ L := by
  have t4 : (4000:ℝ) ≤ T := by exact_mod_cast T4
  have s : 32 ≤ √(QQ T q 1 v / b) := le_sqrt_of_sq_le (by rw [le_div_iff₀ b0]; nlinarith)
  have r : √(5.02 * QQ T q 1 v / b) ≤ 2.241 * √(QQ T q 1 v / b) := by
    rw [mul_div_assoc, sqrt_mul (by norm_num)]; gcongr; exact sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have e : √(Phi0 T q 1 v b) = (T+1) * (√(5.02 * QQ T q 1 v / b) + 1.16) := by
    rw [Phi0, sqrt_one, mul_one, ← mul_pow, sqrt_sq (by positivity)]
  have a := Nat.le_ceil √(Phi0 T q 1 v b)
  have c := Nat.ceil_lt_add_one (sqrt_nonneg (Phi0 T q 1 v b))
  rw [← hL] at a c
  refine ⟨?_, by rw [← sq_sqrt (show 0 ≤ Phi0 T q 1 v b by unfold Phi0; positivity)]; gcongr, ?_⟩
  · rw [e] at c; nlinarith
  · rw [e] at a
    exact_mod_cast (show (4000:ℝ) ≤ L by nlinarith [sqrt_nonneg (5.02 * QQ T q 1 v / b)])

/-- One query: add the answer to a register.  The register is then the message. -/
def reader (R : Type) [Fintype R] [AddGroup R] : Attacker Unit R R ℂ 1 {0} where
  U t f := if t = 0 then LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.addLeft (f ())) else .refl ℝ _
  inp _ _ := ()
  init := ket 0 1
  unit := by simp [ket]
  times := Subset.refl _
  keep t _ f y x := by
    have : ∀ z : Reg R ℂ, pj (fun _ => () = y) z = z := fun z => by ext1 b; simp [pj_ap]
    rw [this, this]
  cell t _ f f' y x e := by rw [show f = f' from funext fun _ => e]
  idle t q f f' := by rw [if_neg (by simpa using q), if_neg (by simpa using q)]
/-- A constant hash, and a proof whose message survives one challenge. -/
def constScheme (R : Type) [Fintype R] : Scheme Unit Unit R R R Unit :=
  { pt := fun _ => (), msg := id, h := fun _ _ => (), dig := id, Val := univ, Win := fun _ b ρ => b = ρ }
theorem reader_wins (R : Type) [Fintype R] [AddGroup R] : (constScheme R).HypE (1 / Fintype.card R) ∧
    (constScheme R).winProb (fun _ => 1) (fun _ => reader R) = 1 := by
  refine ⟨fun k y m => ?_, ?_⟩
  · have : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    simp only [constScheme, card_univ, one_div, inv_mul_cancel₀ this.ne', Nat.cast_le_one]
    exact card_le_one.2 fun a x b y => by simp_all
  · refine Eq.trans ?_ (reader R).final_norm
    simp only [Scheme.winProb, Scheme.sub, univ_unique, sum_singleton, sqrt_one, one_smul]
    congr 2; ext1 f; ext1 b
    simp only [Scheme.won, pr, blk_ap, pj_ap, constScheme]
    split_ifs with c
    · rfl
    · have : -f () + b ≠ 0 := fun e => c (by simp [neg_add_eq_zero.1 e])
      have n : ¬ b = f () := fun e => this (by simp [e])
      simp [Attacker.final, Attacker.upto, Attacker.step_ap, Attacker.start, reader, ket, this, n]
end RealClock
