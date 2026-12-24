import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
/-! The instability bound 8 Q^2 I for Zhandry's compressed oracle (ePrint 2018/276), with value-controlled
queries. It follows Lemma 5.7 of Chiesa, Manohar and Spooner (ePrint 2019/834), which has the constant 6. -/
namespace HashProofs.CompressedOracleModel
open Finset Function
variable {Y H : Type*} [Fintype Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- v = |+> - |bot> -/
noncomputable def v (Y : Type*) [Fintype Y] : Option Y → ℝ
  | none => -1
  | some _ => (√(Fintype.card Y : ℝ))⁻¹
/-- (<v| ⊗ 1) φ -/
noncomputable def m (φ : Option Y → H) : H := ∑ c, v Y c • φ c
/-- C = 1 - v v* on (cell) ⊗ H -/
noncomputable def Cop (φ : Option Y → H) : Option Y → H := fun c => φ c - v Y c • m φ
/-- squared norm on (cell) ⊗ H -/
noncomputable def nsq (φ : Option Y → H) : ℝ := ∑ c, ‖φ c‖ ^ 2

omit [InnerProductSpace ℝ H] in
theorem nsq_nonneg (φ : Option Y → H) : 0 ≤ nsq φ := sum_nonneg fun _ _ => sq_nonneg _

theorem v_some_sq (y : Y) : v Y (some y) ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
  simp [v]

theorem v_sq [Nonempty Y] : ∑ c, v Y c ^ 2 = 2 := by
  rw [Fintype.sum_option]
  have : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [v_some_sq, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ this]
  simp [v]; norm_num

/-- C |bot> = |+> -/
theorem Cop_bot (h : H) : Cop (Y := Y) (fun c => c.elim h fun _ => 0)
    = fun c => c.elim 0 fun _ => (√(Fintype.card Y : ℝ))⁻¹ • h := by
  funext c
  cases c <;> simp [Cop, m, v, Fintype.sum_option]

theorem m_add (φ ψ : Option Y → H) : m (φ + ψ) = m φ + m ψ := by
  simp [m, sum_add_distrib]

theorem Cop_add (φ ψ : Option Y → H) : Cop (φ + ψ) = Cop φ + Cop ψ := by
  funext c
  simp only [Cop, m_add, Pi.add_apply, smul_add]; abel

/-- C fixes everything orthogonal to v -/
theorem Cop_fix (φ : Option Y → H) (h : m φ = 0) : Cop φ = φ := by
  funext c; simp [Cop, h]

/-- C is an involution (so also C |+> = |bot>) -/
theorem Cop_Cop [Nonempty Y] (φ : Option Y → H) : Cop (Cop φ) = φ := by
  have : m (Cop φ) = - m φ := by
    have h : m (Cop φ) = m φ - (∑ c, v Y c ^ 2) • m φ := by
      rw [sum_smul]
      conv_lhs => unfold m
      simp only [Cop, smul_sub, sum_sub_distrib, smul_smul, sq]
      rfl
    rw [h, v_sq, two_smul]; abel
  funext c
  rw [Cop, this, Cop]; simp

/-- C is an isometry -/
theorem nsq_Cop [Nonempty Y] (φ : Option Y → H) : nsq (Cop φ) = nsq φ := by
  have h1 : ∑ c, inner ℝ (φ c) (v Y c • m φ) = ‖m φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => enter [2]; unfold m
    rw [sum_inner]
    simp [inner_smul_left, inner_smul_right]
  have h2 : ∑ c, ‖v Y c • m φ‖ ^ 2 = 2 * ‖m φ‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← sum_mul, v_sq]
  unfold nsq Cop
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
  ring

theorem m_sq_le (φ : Option Y → H) (S : Finset (Option Y)) (h : ∀ c, c ∉ S → φ c = 0) :
    ‖m φ‖ ^ 2 ≤ (∑ c ∈ S, v Y c ^ 2) * nsq φ := by
  have e : m φ = ∑ c ∈ S, v Y c • φ c := by
    unfold m
    exact (sum_subset (subset_univ S) fun c _ hc => by simp [h c hc]).symm
  have h1 : ‖m φ‖ ≤ ∑ c ∈ S, |v Y c| * ‖φ c‖ := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_smul]
  have h2 := sum_mul_sq_le_sq_mul_sq S (fun c => |v Y c|) (fun c => ‖φ c‖)
  simp only [sq_abs] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem m_sq_le_two [Nonempty Y] (φ : Option Y → H) : ‖m φ‖ ^ 2 ≤ 2 * nsq φ := by
  have := m_sq_le φ univ (by simp)
  rwa [v_sq] at this

/-- value-controlled operator: U c acts on H when the cell holds c -/
def Uop (U : Option Y → H →+ H) (φ : Option Y → H) : Option Y → H := fun c => U c (φ c)

omit [InnerProductSpace ℝ H] in
theorem nsq_Uop (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) (φ : Option Y → H) :
    nsq (Uop U φ) ≤ nsq φ :=
  sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hU c _) 2

omit [InnerProductSpace ℝ H] in
theorem add_sq_le (a b : H) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- One step, direction bot-side → S: φ vanishes on S, ‖Π_S C U C φ‖² ≤ 8 ‖Π_S v‖² ‖φ‖². -/
theorem step_in [Nonempty Y] (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖)
    (S : Finset (Option Y)) (φ : Option Y → H) (h : ∀ c ∈ S, φ c = 0) :
    ∑ c ∈ S, ‖Cop (Uop U (Cop φ)) c‖ ^ 2 ≤ 8 * (∑ c ∈ S, v Y c ^ 2) * nsq φ := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun c hc => ?_
  have a1 := m_sq_le_two φ
  have a2 := m_sq_le_two (Uop U (Cop φ))
  have a3 := nsq_Uop U hU (Cop φ)
  rw [nsq_Cop] at a3
  have b1 : ‖U c (Cop φ c)‖ ^ 2 ≤ v Y c ^ 2 * ‖m φ‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hU c _) 2).trans (le_of_eq ?_)
    simp [Cop, h c hc, norm_smul, mul_pow]
  have b2 := add_sq_le (U c (Cop φ c)) (-(v Y c • m (Uop U (Cop φ))))
  rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg] at b2
  refine b2.trans ?_
  have p := sq_nonneg (v Y c)
  nlinarith [mul_le_mul_of_nonneg_left a1 p, mul_le_mul_of_nonneg_left a2 p,
    mul_le_mul_of_nonneg_left a3 p]

/-- One step, direction S → bot-side: φ lives on S, ‖(1-Π_S) C U C φ‖² ≤ 8 ‖Π_S v‖² ‖φ‖². -/
theorem step_out [Nonempty Y] (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖)
    (S S' : Finset (Option Y)) (hS : ∀ c ∈ S', c ∉ S) (φ : Option Y → H)
    (h : ∀ c, c ∉ S → φ c = 0) :
    ∑ c ∈ S', ‖Cop (Uop U (Cop φ)) c‖ ^ 2 ≤ 8 * (∑ c ∈ S, v Y c ^ 2) * nsq φ := by
  set w : Option Y → H := fun c => -(v Y c • m φ) with hw
  have e : Uop U (Cop φ) = Uop U φ + Uop U w := by
    funext c; simp [Uop, Cop, hw, sub_eq_add_neg]
  have a1 := m_sq_le φ S h
  have a2 := m_sq_le (Uop U φ) S (fun c hc => by simp [Uop, h c hc])
  have a3 := nsq_Uop U hU φ
  have p : 0 ≤ ∑ c ∈ S, v Y c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b1 : ∑ c ∈ S', ‖Cop (Uop U w) c‖ ^ 2 ≤ 2 * ‖m φ‖ ^ 2 := by
    calc _ ≤ nsq (Cop (Uop U w)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ nsq w := by rw [nsq_Cop]; exact nsq_Uop U hU w
      _ = _ := by
          simp only [nsq, hw, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          rw [← sum_mul, v_sq]
  have b2 : ∑ c ∈ S', ‖Cop (Uop U φ) c‖ ^ 2 ≤ 2 * ‖m (Uop U φ)‖ ^ 2 := by
    calc _ = ∑ c ∈ S', v Y c ^ 2 * ‖m (Uop U φ)‖ ^ 2 := by
          refine sum_congr rfl fun c hc => ?_
          have : Uop U φ c = 0 := by simp [Uop, h c (hS c hc)]
          simp [Cop, this, norm_smul, mul_pow]
      _ ≤ ∑ c, v Y c ^ 2 * ‖m (Uop U φ)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = _ := by rw [← sum_mul, v_sq]
  rw [e, Cop_add]
  refine (sum_le_sum fun c _ => add_sq_le _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left a3 p]

open Classical in
/-- number of values on the other side of p from bot -/
noncomputable def flips (p : Option Y → Prop) : ℕ := (univ.filter fun y => ¬ (p (some y) ↔ p none)).card

open Classical in
theorem v_sum_flips (p : Option Y → Prop) :
    ∑ c ∈ univ.filter (fun c => ¬ (p c ↔ p none)), v Y c ^ 2
      = (flips p : ℝ) / Fintype.card Y := by
  rw [sum_filter, Fintype.sum_option]
  simp only [v_some_sq, not_true, ite_false, zero_add]
  rw [← sum_filter, sum_const, nsmul_eq_mul, flips, div_eq_mul_inv]

open Classical in
/-- a one-cell operation: additive, contractive, moves at most κ·(flip fraction) of the mass into p -/
structure Block (κ : ℝ) (T : (Option Y → H) → Option Y → H) : Prop where
  add : ∀ φ ψ, T (φ + ψ) = T φ + T ψ
  contr : ∀ φ, nsq (T φ) ≤ nsq φ
  flip : ∀ (p : Option Y → Prop) φ, (∀ c, p c → φ c = 0) →
    ∑ c ∈ univ.filter p, ‖T φ c‖ ^ 2 ≤ κ * ((flips p : ℝ) / Fintype.card Y) * nsq φ

/-- the query C U C -/
noncomputable def query (U : Option Y → H →+ H) (φ : Option Y → H) : Option Y → H :=
  Cop (Uop U (Cop φ))

theorem block_query [Nonempty Y] (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) :
    Block 8 (query U) := by
  classical
  refine ⟨fun φ ψ => ?_, fun φ => ?_, fun p φ h => ?_⟩
  · unfold query
    rw [Cop_add φ ψ, ← Cop_add (Uop U _)]; congr 1; funext c; simp [Uop]
  · unfold query
    rw [nsq_Cop]; exact (nsq_Uop U hU _).trans (nsq_Cop φ).le
  · rw [← v_sum_flips]
    by_cases h0 : p none
    · refine step_out U hU _ _ (fun c hc => ?_) φ (fun c hc => h c ?_)
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢; simp [hc, h0]
      · simpa [h0] using hc
    · have := step_in U hU (univ.filter p) φ (fun c hc => h c (mem_filter.mp hc).2)
      simpa [h0, query] using this

/-- a privately sampled entry: |bot> ⊗ h ↦ Σ_y N^(-1/2) |y> ⊗ U_y h (fresh cell; the non-bot part,
absent for a fresh cell, is dropped) -/
noncomputable def sample (U : Option Y → H →+ H) (φ : Option Y → H) : Option Y → H :=
  fun c => c.elim 0 fun y => (√(Fintype.card Y : ℝ))⁻¹ • U (some y) (φ none)

theorem block_sample [Nonempty Y] (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) :
    Block 1 (sample U) := by
  classical
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have k : ∀ (φ : Option Y → H) y, ‖sample U φ (some y)‖ ^ 2 ≤ v Y (some y) ^ 2 * nsq φ := by
    intro φ y
    have h1 : ‖φ none‖ ^ 2 ≤ nsq φ :=
      single_le_sum (f := fun c => ‖φ c‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ none)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU (some y) (φ none)) 2
    simp only [sample, Option.elim, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, v]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (sq_nonneg _)
  refine ⟨fun φ ψ => ?_, fun φ => ?_, fun p φ h => ?_⟩
  · funext c; cases c <;> simp [sample]
  · rw [nsq, Fintype.sum_option]
    have : ∑ y, ‖sample U φ (some y)‖ ^ 2 ≤ nsq φ := by
      refine (sum_le_sum fun y _ => k φ y).trans (le_of_eq ?_)
      simp only [v_some_sq, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    simpa [sample] using this
  · rw [← v_sum_flips, one_mul]
    by_cases h0 : p none
    · have : ∀ c, sample U φ c = 0 := fun c => by cases c <;> simp [sample, h _ h0]
      simp only [this, norm_zero]
      simpa using mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (nsq_nonneg φ)
    · have e : univ.filter (fun c => ¬ (p c ↔ p none)) = univ.filter p := by
        ext c; simp [h0]
      rw [e, sum_mul]
      refine sum_le_sum fun c hc => ?_
      cases c with
      | none => exact absurd (mem_filter.mp hc).2 h0
      | some y => exact k φ y

/-! ### Global state: database ⊗ query register ⊗ H -/
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- state: amplitude (in H) of database D and query register x -/
abbrev St (X Y H : Type*) := (X → Option Y) → X → H

open Classical in
/-- probability mass of "measured database lies in P" -/
noncomputable def mass (P : (X → Option Y) → Prop) (Ψ : St X Y H) : ℝ :=
  ∑ D ∈ univ.filter P, ∑ x, ‖Ψ D x‖ ^ 2

/-- number of non-bot cells -/
def size (D : X → Option Y) : ℕ := (univ.filter fun x => (D x).isSome).card

/-- direct sum over (x, D - x) of one-cell operations on cell x -/
def lift (T : (X → Option Y) → X → (Option Y → H) → Option Y → H) (Ψ : St X Y H) : St X Y H :=
  fun D x => T (update D x none) x (fun c => Ψ (update D x c) x) (D x)

theorem sum_blocks (x : X) (g : (X → Option Y) → ℝ) :
    ∑ D, g D = ∑ D ∈ univ.filter (fun D : X → Option Y => (D x).isNone), ∑ c, g (update D x c) := by
  rw [← sum_product']
  refine sum_nbij' (fun D => (update D x none, D x)) (fun p => update p.1 x p.2) ?_ ?_ ?_ ?_ ?_
  · intro D _; simp
  · intro D _; simp
  · intro D _; simp
  · rintro ⟨D, c⟩ h
    have : D x = none := by simpa using h
    simp [← this]
  · intro D _; simp

omit [InnerProductSpace ℝ H] in
open Classical in
theorem mass_blocks (P : (X → Option Y) → Prop) (Ψ : St X Y H) :
    mass P Ψ = ∑ x, ∑ D ∈ univ.filter (fun D : X → Option Y => (D x).isNone),
      ∑ c ∈ univ.filter (fun c => P (update D x c)), ‖Ψ (update D x c) x‖ ^ 2 := by
  rw [mass, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter, sum_blocks x]
  simp only [sum_filter (p := fun c => P (update _ x c))]

omit [InnerProductSpace ℝ H] [NormedAddCommGroup H] [Fintype X] [Fintype Y] in
theorem lift_update (T : (X → Option Y) → X → (Option Y → H) → Option Y → H) (Ψ : St X Y H)
    (D : X → Option Y) (x : X) (h : (D x).isNone) (c : Option Y) :
    lift T Ψ (update D x c) x = T D x (fun c => Ψ (update D x c) x) c := by
  have : D x = none := by simpa using h
  simp [lift, ← this]

omit [InnerProductSpace ℝ H] in
theorem mass_mono (P : (X → Option Y) → Prop) (Ψ : St X Y H) :
    mass P Ψ ≤ mass (fun _ => True) Ψ :=
  sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [InnerProductSpace ℝ H] in
theorem mass_add (P : (X → Option Y) → Prop) (Ψ Φ : St X Y H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : mass P Ψ ≤ a ^ 2) (h2 : mass P Φ ≤ b ^ 2) : mass P (Ψ + Φ) ≤ (a + b) ^ 2 := by
  classical
  unfold mass at *
  rw [← sum_product'] at *
  set s := univ.filter P ×ˢ (univ : Finset X)
  have cs := sum_mul_sq_le_sq_mul_sq s (fun p => ‖Ψ p.1 p.2‖) (fun p => ‖Φ p.1 p.2‖)
  have c2 : ∑ p ∈ s, ‖Ψ p.1 p.2‖ * ‖Φ p.1 p.2‖ ≤ a * b := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg ha hb)).2
    rw [mul_pow]
    exact cs.trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc _ ≤ ∑ p ∈ s, (‖Ψ p.1 p.2‖ ^ 2 + 2 * (‖Ψ p.1 p.2‖ * ‖Φ p.1 p.2‖) + ‖Φ p.1 p.2‖ ^ 2) := by
        refine sum_le_sum fun p _ => ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Ψ p.1 p.2) (Φ p.1 p.2)) 2
        simp only [Pi.add_apply]
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
        nlinarith

omit [InnerProductSpace ℝ H] in
theorem lift_contr {κ : ℝ} {T : (X → Option Y) → X → (Option Y → H) → Option Y → H}
    (hT : ∀ D x, Block κ (T D x)) (Ψ : St X Y H) :
    mass (fun _ => True) (lift T Ψ) ≤ mass (fun _ => True) Ψ := by
  rw [mass_blocks, mass_blocks]
  refine sum_le_sum fun x _ => sum_le_sum fun D hD => ?_
  have := (hT D x).contr (fun c => Ψ (update D x c) x)
  simpa [nsq, lift_update T Ψ D x (mem_filter.mp hD).2] using this

omit [Fintype Y] in
theorem size_erase_le (D : X → Option Y) (x : X) (c : Option Y) :
    size (update D x none) ≤ size (update D x c) := by
  refine card_le_card fun z hz => ?_
  by_cases h : z = x
  · subst h; simp at hz
  · simpa [h] using hz

omit [Fintype Y] in
theorem size_le_erase (D : X → Option Y) (x : X) : size D ≤ size (update D x none) + 1 := by
  refine le_trans (card_le_card (t := insert x _) fun z hz => ?_) (card_insert_le _ _)
  by_cases h : z = x
  · simp [h]
  · simpa [h] using hz

omit [InnerProductSpace ℝ H] in
theorem Block.zero {κ : ℝ} {T : (Option Y → H) → Option Y → H} (h : Block κ T) : T 0 = 0 := by
  have := h.add 0 0
  simpa using this

omit [InnerProductSpace ℝ H] in
theorem lift_supp {κ : ℝ} {T : (X → Option Y) → X → (Option Y → H) → Option Y → H}
    (hT : ∀ D x, Block κ (T D x)) (Ψ : St X Y H) (t : ℕ) (h : ∀ D, t < size D → Ψ D = 0)
    (D : X → Option Y) (hD : t + 1 < size D) : lift T Ψ D = 0 := by
  funext x
  have : (fun c => Ψ (update D x c) x) = 0 := by
    funext c
    have h1 := size_erase_le D x c
    have h2 := size_le_erase D x
    rw [h _ (by omega)]; rfl
  simp [lift, this, (hT _ x).zero]

/-- instability of P up to size < Q: adding one uniform entry flips P (either way) w.p. ≤ I -/
def Instab (P : (X → Option Y) → Prop) (Q : ℕ) (I : ℝ) : Prop :=
  ∀ D x, D x = none → size D < Q →
    (flips (fun c => P (update D x c)) : ℝ) / Fintype.card Y ≤ I

omit [InnerProductSpace ℝ H] in
theorem lift_flip {κ I : ℝ} {Q : ℕ} (hκ : 0 ≤ κ)
    {T : (X → Option Y) → X → (Option Y → H) → Option Y → H}
    (hT : ∀ D x, Block κ (T D x)) (P : (X → Option Y) → Prop) (hI : Instab P Q I)
    (Ψ : St X Y H) (h : ∀ D, Q ≤ size D → Ψ D = 0) (hP : ∀ D, P D → Ψ D = 0) :
    mass P (lift T Ψ) ≤ κ * I * mass (fun _ => True) Ψ := by
  rw [mass_blocks, mass_blocks, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  have hx := (mem_filter.mp hD).2
  have hx' : D x = none := by simpa using hx
  simp only [lift_update T Ψ D x hx]
  by_cases hs : size D < Q
  · have := (hT D x).flip (fun c => P (update D x c)) (fun c => Ψ (update D x c) x)
      (fun c hc => by rw [hP _ hc]; rfl)
    refine this.trans ?_
    simp only [filter_true]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hI D x hx' hs) hκ)
      (nsq_nonneg _)
  · have z : ∀ c, Ψ (update D x c) = 0 := fun c => by
      have h1 := size_erase_le D x c
      rw [← hx', update_eq_self] at h1
      exact h _ (by omega)
    have : (fun c => Ψ (update D x c) x) = 0 := by funext c; rw [z c]; rfl
    rw [this, (hT D x).zero]
    simp [z]

omit [InnerProductSpace ℝ H] in
/-- amplitudes add: one block step raises sqrt(mass P) by at most sqrt(κ I) -/
theorem lift_step {κ I a : ℝ} {Q : ℕ} (hκ : 0 ≤ κ) (hI0 : 0 ≤ I) (ha : 0 ≤ a)
    {T : (X → Option Y) → X → (Option Y → H) → Option Y → H}
    (hT : ∀ D x, Block κ (T D x)) (P : (X → Option Y) → Prop) (hI : Instab P Q I)
    (Ψ : St X Y H) (h : ∀ D, Q ≤ size D → Ψ D = 0) (h1 : mass (fun _ => True) Ψ ≤ 1)
    (hm : mass P Ψ ≤ a ^ 2) : mass P (lift T Ψ) ≤ (a + √(κ * I)) ^ 2 := by
  classical
  set Ψ1 : St X Y H := fun D => if P D then Ψ D else 0 with e1
  set Ψ2 : St X Y H := fun D => if P D then 0 else Ψ D with e2
  have e : lift T Ψ = lift T Ψ1 + lift T Ψ2 := by
    funext D x
    simp only [lift, Pi.add_apply]
    rw [← Pi.add_apply, ← (hT _ x).add]
    congr 1; funext c
    simp only [e1, e2, Pi.add_apply]; split_ifs <;> simp
  have m1 : mass (fun _ => True) Ψ1 = mass P Ψ := by
    simp only [mass, filter_true, sum_filter]
    refine sum_congr rfl fun D _ => ?_
    simp only [e1]; split_ifs <;> simp
  have m2 : mass (fun _ => True) Ψ2 ≤ mass (fun _ => True) Ψ := by
    refine sum_le_sum fun D _ => sum_le_sum fun x _ => ?_
    simp only [e2]; split_ifs <;> simp
  rw [e]
  refine mass_add P _ _ ha (Real.sqrt_nonneg _) ?_ ?_
  · exact (mass_mono _ _).trans ((lift_contr hT _).trans (m1 ▸ hm))
  · rw [Real.sq_sqrt (mul_nonneg hκ hI0)]
    refine (lift_flip hκ hT P hI Ψ2 (fun D hD => by simp [e2, h D hD])
      (fun D hD => by simp [e2, hD])).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg hκ hI0) (m2.trans h1)

/-- States reachable with q quantum queries and s privately sampled entries. Lemma 4 of
ledger-registered-claims is the case s = 0; soundness-through-recursion uses the general case. -/
inductive Reach : ℕ → ℕ → St X Y H → Prop
  /-- empty database, any vector of norm ≤ 1 on the adversary's registers -/
  | init (Ψ) (h0 : ∀ D, D ≠ (fun _ => none) → Ψ D = 0) (h1 : ∑ x, ‖Ψ (fun _ => none) x‖ ^ 2 ≤ 1) :
      Reach 0 0 Ψ
  /-- any norm-nonincreasing map on (query register ⊗ H); it may even be controlled on D -/
  | adv {q s Ψ} (A : (X → Option Y) → (X → H) → X → H)
      (hA : ∀ D φ, ∑ x, ‖A D φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) :
      Reach q s Ψ → Reach q s (fun D => A D (Ψ D))
  /-- C U C on cell x, U any additive contraction of H controlled on (D - x, x, cell value) -/
  | query {q s Ψ} (U : (X → Option Y) → X → Option Y → H →+ H)
      (hU : ∀ D x c h, ‖U D x c h‖ ≤ ‖h‖) :
      Reach q s Ψ → Reach (q + 1) s (lift (fun D x => query (U D x)) Ψ)
  | sample {q s Ψ} (U : (X → Option Y) → X → Option Y → H →+ H)
      (hU : ∀ D x c h, ‖U D x c h‖ ≤ ‖h‖) :
      Reach q s Ψ → Reach q (s + 1) (lift (fun D x => sample (U D x)) Ψ)

theorem Reach.inv [Nonempty Y] {q s : ℕ} {Ψ : St X Y H} (h : Reach q s Ψ) :
    mass (fun _ => True) Ψ ≤ 1 ∧ ∀ D, q + s < size D → Ψ D = 0 := by
  induction h with
  | init Ψ h0 h1 =>
    refine ⟨?_, fun D hD => h0 D ?_⟩
    · simp only [mass, filter_true]
      rw [sum_eq_single (fun _ => none) (fun D _ hD => by simp [h0 D hD]) (by simp)]
      exact h1
    · rintro rfl; simp [size] at hD
  | adv A hA _ ih =>
    refine ⟨(sum_le_sum fun D _ => hA D _).trans ih.1, fun D hD => ?_⟩
    have := hA D 0
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at this
    have z := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      (le_antisymm this (sum_nonneg fun _ _ => sq_nonneg _))
    funext x
    simp only [ih.2 D hD]
    simpa using z x (mem_univ x)
  | query U hU _ ih =>
    exact ⟨(lift_contr (fun D x => block_query _ (hU D x)) _).trans ih.1, fun D hD =>
      lift_supp (fun D x => block_query _ (hU D x)) _ _ ih.2 D (by omega)⟩
  | sample U hU _ ih =>
    exact ⟨(lift_contr (fun D x => block_sample _ (hU D x)) _).trans ih.1, fun D hD =>
      lift_supp (fun D x => block_sample _ (hU D x)) _ _ ih.2 D (by omega)⟩

/-- The instability bound, amplitude form: sqrt Pr[D ∈ P] ≤ q sqrt(8 I) + s sqrt(I). -/
theorem instability_bound_amp [Nonempty Y] (P : (X → Option Y) → Prop) (hP : ¬ P fun _ => none)
    {Q : ℕ} {I : ℝ} (hI0 : 0 ≤ I) (hI : Instab P Q I) {q s : ℕ} {Ψ : St X Y H}
    (h : Reach q s Ψ) (hQ : q + s ≤ Q) : mass P Ψ ≤ (q * √(8 * I) + s * √I) ^ 2 := by
  induction h with
  | init Ψ h0 h1 =>
    have : mass P Ψ = 0 := by
      classical
      refine sum_eq_zero fun D hD => ?_
      have : D ≠ fun _ => none := by
        rintro rfl; exact hP (by simpa using hD)
      simp [h0 D this]
    simp [this]
  | adv A hA _ ih => exact (sum_le_sum fun D _ => hA D _).trans (ih hQ)
  | query U hU hr ih =>
    have := lift_step (by norm_num) hI0 (by positivity) (fun D x => block_query _ (hU D x)) P hI _
      (fun D hD => hr.inv.2 D (by omega)) hr.inv.1 (ih (by omega))
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  | sample U hU hr ih =>
    have := lift_step (by norm_num) hI0 (by positivity) (fun D x => block_sample _ (hU D x)) P hI _
      (fun D hD => hr.inv.2 D (by omega)) hr.inv.1 (ih (by omega))
    refine this.trans (le_of_eq ?_)
    rw [one_mul]; push_cast; ring

/-- The instability bound: Pr[D ∈ P] ≤ 8 Q² I, Q counting queries and sampled entries. -/
theorem instability_bound [Nonempty Y] (P : (X → Option Y) → Prop) (hP : ¬ P fun _ => none)
    {Q : ℕ} {I : ℝ} (hI0 : 0 ≤ I) (hI : Instab P Q I) {q s : ℕ} {Ψ : St X Y H}
    (h : Reach q s Ψ) (hQ : q + s ≤ Q) : mass P Ψ ≤ 8 * Q ^ 2 * I := by
  refine (instability_bound_amp P hP hI0 hI h hQ).trans ?_
  have h1 : √I ≤ √(8 * I) := Real.sqrt_le_sqrt (by linarith)
  have h2 : ((q : ℝ) + s) ≤ Q := by exact_mod_cast hQ
  have h3 : q * √(8 * I) + s * √I ≤ Q * √(8 * I) := by
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) s)
    have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (8 * I))
    linarith
  refine (pow_le_pow_left₀ (by positivity) h3 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.Cop_bot
#print axioms HashProofs.CompressedOracleModel.Cop_Cop
#print axioms HashProofs.CompressedOracleModel.Cop_fix
#print axioms HashProofs.CompressedOracleModel.step_in
#print axioms HashProofs.CompressedOracleModel.step_out
#print axioms HashProofs.CompressedOracleModel.instability_bound_amp
#print axioms HashProofs.CompressedOracleModel.instability_bound
