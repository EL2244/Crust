import Graupel.Keygen.Checks.Proof.Digits
import Graupel.Keygen.Checks.Proof.Shares
import Graupel.Keygen.Checks.Proof.Counts
import Common.Projection.Main
/-! # The checks joined: lengths, exact digit sums and claims -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical Common Common.Projection Finset
open scoped ENNReal

/-! ## Uniform families, for any decidable equality on the index -/
theorem odds_some' {J : Type} [Fintype J] [DecidableEq J] {C : J → Type} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    (j₀ : J) (E : C j₀ → Prop) : odds (unif (∀ j, C j)) (fun c => E (c j₀)) = odds (unif (C j₀)) E := by
  convert odds_some j₀ E
theorem odds_pow {n : ℕ} {C : Type} [Fintype C] [Nonempty C] (E : Fin n → C → Prop) {e : ℝ≥0∞}
    (h : ∀ k, odds (unif C) (E k) ≤ e) : odds (unif (Fin n → C)) (fun c => ∀ k, E k (c k)) ≤ e ^ n := by
  have h1 : odds (unif (Fin n → C)) (fun c => ∀ k, E k (c k)) = ∏ k, odds (unif C) (E k) := by
    convert odds_all (C := fun _ : Fin n => C) E
  rw [h1]
  exact (Finset.prod_le_prod' fun k _ => h k).trans (by simp)

/-! ## Lengths -/
theorem shrinks_eq (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (c b : ℝ) (v : ι → ℤ) (o : Fin k → ℤ) :
    shrinks k M c b v o =
      odds (unif (Fin k → ι → Fin 4)) fun u => ((normSq M (image u v o) : ℤ) : ℝ) ≤ c * b ^ 2 := by
  unfold shrinks odds unif
  congr!
theorem projection_any {ι : Type} [Fintype ι] [DecidableEq ι] {M T B : ℕ} (v : ι → ℤ) (o : Fin 512 → ℤ) (hT : 1 ≤ T)
    (hT' : T ≤ 128) (hB : 0 < B) (hM : 16 * B ≤ M ^ 2) (hv : (T : ℤ) * B ≤ 128 * normSq M v) :
    odds (unif (Fin 512 → ι → Fin 4)) (fun bits => 128 * normSq M (image bits v o) ≤ 88 * T * B) ≤ 2 ^ (-136.26 : ℝ) := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTr' : (T : ℝ) ≤ 128 := by exact_mod_cast hT'
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hMr : (16 : ℝ) * B ≤ (M : ℝ) ^ 2 := by exact_mod_cast hM
  have hvr : (T : ℝ) * B ≤ 128 * ((normSq M v : ℤ) : ℝ) := by exact_mod_cast hv
  have h0 : (0 : ℝ) < T * B / 128 := by positivity
  have hsq : √((T : ℝ) * B / 128) ^ 2 = T * B / 128 := Real.sq_sqrt h0.le
  have h4 : 4 * √((T : ℝ) * B / 128) ≤ M := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg M) ?_
    rw [mul_pow, hsq]; nlinarith
  have h := Common.Projection.uses.2 √((T : ℝ) * B / 128) ι M v o (Real.sqrt_pos.2 h0) h4 (by rw [hsq]; linarith)
  have e : ∀ bits : Fin 512 → ι → Fin 4, (128 * normSq M (image bits v o) ≤ 88 * T * B) ↔
      ((normSq M (image bits v o) : ℤ) : ℝ) ≤ 88 * √((T : ℝ) * B / 128) ^ 2 := fun bits => by
    rw [hsq]
    constructor
    · intro e
      have e' : (128 : ℝ) * ((normSq M (image bits v o) : ℤ) : ℝ) ≤ 88 * T * B := by exact_mod_cast e
      linarith
    · intro e
      have e' : (128 : ℝ) * ((normSq M (image bits v o) : ℤ) : ℝ) ≤ 88 * T * B := by linarith
      exact_mod_cast e'
  exact (odds_mono fun bits => (e bits).1).trans ((shrinks_eq 512 M 88 _ v o).ge.trans h)

theorem lenSq_le_padded {n : ℕ} (hn : n ≤ 61440) (v : Fin n → ZMod P') :
    lenSq (centred v) ≤ normSq P' (padded (centred v)) := by
  unfold lenSq normSq
  have e : ∑ i, centred v i ^ 2 = ∑ j ∈ univ.map (Fin.castLEEmb hn), ((padded (centred v) j : ZMod P').valMinAbs) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : padded (centred v) (Fin.castLEEmb hn i) = centred v i := by
      unfold padded; rw [dif_pos (by simp)]; rfl
    rw [this]; unfold centred; rw [ZMod.coe_valMinAbs]
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem l1_le {n : ℕ} (v : Fin n → ℤ) {B c : ℤ} (h : lenSq v ≤ B) (hc : n * B ≤ c ^ 2) (hc0 : 0 ≤ c) :
    ∑ i, |v i| ≤ c := by
  have h1 : (∑ i, |v i|) ^ 2 ≤ (n : ℤ) * ∑ i, |v i| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => |v i|)
  simp only [sq_abs] at h1
  have h2 : (n : ℤ) * ∑ i, v i ^ 2 ≤ n * B := mul_le_mul_of_nonneg_left h (by positivity)
  exact abs_le_of_sq_le_sq' (h1.trans (h2.trans hc)) hc0 |>.2

theorem normSq_le_lenSq {n M : ℕ} [NeZero M] (x y : Fin n → ℤ) (h : ∀ r, (x r : ZMod M) = y r) :
    normSq M x ≤ lenSq y := by
  unfold normSq lenSq
  refine Finset.sum_le_sum fun r _ => ?_
  have := ZMod.natAbs_min_of_le_div_two M (x r : ZMod M).valMinAbs (y r) (by rw [ZMod.coe_valMinAbs, h r])
    (ZMod.natAbs_valMinAbs_le _)
  rw [← Int.natAbs_sq, ← Int.natAbs_sq (y r)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2

/-! ## Digit sums -/
theorem join_mod {p T : ℕ} {ι : Type} [Fintype ι] (hp : 0 < p) (hT : T ≤ 128) (w : ι → ZMod p) (z : ι → ℤ)
    (mask : Fin (Nat.clog 3 p) → ZMod P') (hz : ∑ i, |z i| ≤ 1900000000000) (hs : Small T (digitSum w z mask)) :
    ((joined (digitSum w z mask) : ℤ) : ZMod p) = ∑ i, w i * (z i : ZMod p) + (joined mask : ℤ) := by
  have hJ : ∀ k, |(digitSum w z mask k).valMinAbs| ≤ 5260000000000 := fun k => by
    have h1 := hs k
    have h2 : (T : ℤ) ≤ 128 := by exact_mod_cast hT
    exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [digits_holds P' p ι w z mask _ _ hp hz hJ (by norm_num) (by norm_num [P'])]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]

/-! ## The groups -/
variable {L : Layout} {T : ℕ} (U : Upload L)

/-- The mask of a group, as integers. -/
def groupMask (b : Fin L.G) (r : Fin 512) : ℤ := ∑ i, L.pick b r i * centred U.mask i
/-- The shown projection less the true one, modulo a prime of the group. -/
def gap (bits : Bits) (shown : Shown L) (l : Fin 34) (b : Fin L.G) (r : Fin 512) : ZMod (prime l) :=
  if l ∈ L.holds b then ((shown b r - Projection.image bits (U.error b) (groupMask U b) r : ℤ) : ZMod (prime l)) else 0

theorem image_error (bits : Bits) (b : Fin L.G) (r : Fin 512) :
    Projection.image bits (U.error b) (groupMask U b) r = Projection.image bits (U.ct b) 0 r -
      ∑ i, Projection.image bits (fun j => U.lin b j i) 0 r * U.values i + ∑ i, L.pick b r i * centred U.mask i := by
  unfold Projection.image Upload.error groupMask
  simp only [Pi.zero_apply, add_zero, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := (univ : Finset (Fin L.X ⊕ Fin 128)))]

theorem form_eq {R γ ρ ι κ : Type} [CommRing R] [Fintype ρ] [Fintype ι] [Fintype κ] (S : Finset γ) (a : γ → R)
    (β : ρ → R) (s c : γ → ρ → R) (m : γ → ρ → ι → R) (x : ι → R) (k : γ → ρ → κ → R) (y : κ → R) :
    ∑ b ∈ S, a b * ∑ r, β r * (s b r - (c b r - ∑ i, m b r i * x i + ∑ i, k b r i * y i)) =
      ∑ b ∈ S, a b * ∑ r, β r * (s b r - c b r) -
        (∑ i, (-∑ b ∈ S, a b * ∑ r, β r * m b r i) * x i + ∑ i, (∑ b ∈ S, a b * ∑ r, β r * k b r i) * y i) := by
  have h1 : ∑ i, (∑ b ∈ S, a b * ∑ r, β r * m b r i) * x i = ∑ b ∈ S, a b * ∑ r, β r * ∑ i, m b r i * x i := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∑ i, (∑ b ∈ S, a b * ∑ r, β r * k b r i) * y i = ∑ b ∈ S, a b * ∑ r, β r * ∑ i, k b r i * y i := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [neg_mul, Finset.sum_neg_distrib, h1, h2]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

theorem gap_form (bits : Bits) (shown : Shown L) (l : Fin 34)
    (c : (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) :
    ∑ b, c.1 b * ∑ r, c.2 r * gap U bits shown l b r = groupTotal U bits shown l c -
      ∑ i, groupWeight U bits l c i * ((Sum.elim U.values (centred U.mask) i : ℤ) : ZMod (prime l)) := by
  have e : ∑ b, c.1 b * ∑ r, c.2 r * gap U bits shown l b r = ∑ b with l ∈ L.holds b, c.1 b * ∑ r, c.2 r *
      ((shown b r - Projection.image bits (U.error b) (groupMask U b) r : ℤ) : ZMod (prime l)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold gap
    by_cases h : l ∈ L.holds b
    · simp only [if_pos h]
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
  rw [e, Fintype.sum_sum_type]
  simp only [image_error, groupTotal, groupWeight, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, Int.cast_add, Int.cast_sum,
    Int.cast_mul]
  exact form_eq _ _ _ _ _ _ _ _ _

theorem prime_inj : Function.Injective prime := by decide +kernel

theorem no_gap (bits : Bits) (shown : Shown L) (b : Fin L.G) (h : ∀ l r, gap U bits shown l b r = 0) :
    normSq (L.modulus b) (Projection.image bits (U.error b) (groupMask U b)) ≤ lenSq (shown b) := by
  have : NeZero (L.modulus b) := ⟨Finset.prod_ne_zero_iff.2 fun l _ => (prime_prime l).ne_zero⟩
  refine normSq_le_lenSq _ _ fun r => ?_
  rw [eq_comm, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Layout.modulus
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun l _ l' _ hne => ?_) fun l hl => ?_
  · exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (prime_prime l) (prime_prime l')).2 fun e => hne (prime_inj e))
  · have := h l r
    unfold gap at this
    rw [if_pos hl] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

/-- With short masks and a short u, all values have a small l1 norm. -/
theorem values_small (hT : T ≤ 128) (hS : U.Sized) (hm : ¬ (T * 2 ^ 63 : ℤ) ≤ 128 * lenSq (centred U.mask))
    (hu : ¬ (T * 2 ^ 69 : ℤ) ≤ 128 * lenSq (centred U.u)) :
    ∑ i, |Sum.elim U.values (centred U.mask) i| ≤ 1900000000000 ∧ ∑ i, |U.secret i| ≤ 1900000000000 := by
  have hT' : (T : ℤ) ≤ 128 := by exact_mod_cast hT
  have h1 : ∑ i, |centred U.mask i| ≤ 515000000000 :=
    l1_le (B := 2 ^ 63) _ (by nlinarith [not_le.1 hm]) (by norm_num) (by norm_num)
  have h2 : ∑ i, |centred U.u i| ≤ 2 ^ 38 := l1_le (B := 2 ^ 69) _ (by nlinarith [not_le.1 hu]) (by norm_num) (by norm_num)
  have h3 : ∑ k, |(U.centre + centred U.u) k| ≤ ∑ k, |U.centre k| + ∑ k, |centred U.u k| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ => abs_add_le _ _
  have h4 : 0 ≤ ∑ k, |U.centre k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 := hS.1
  refine ⟨?_, by linarith⟩
  rw [Fintype.sum_sum_type]
  unfold Upload.values
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith

instance (l : Fin 34) : Fact (prime l).Prime := ⟨prime_prime l⟩
instance (l : Fin 6) : Fact (primeQ l).Prime := ⟨prime_prime _⟩
instance : Fact q.Prime := ⟨by norm_num [q]⟩

theorem row' {p : ℕ} [Fact p.Prime] {γ ι : Type} [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (d : γ → ι → ZMod p) (hd : d ≠ 0) (τ : ZMod p) :
    odds (unif ((γ → ZMod p) × (ι → ZMod p))) (fun c => ∑ b, c.1 b * ∑ r, c.2 r * d b r = τ) ≤ 2 / p := by
  convert row d hd τ
theorem line' {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) (τ : ZMod p) :
    odds (unif (ι → ZMod p)) (fun β => ∑ i, β i * v i = τ) ≤ 1 / p := by
  refine le_of_eq ?_
  convert line v hv τ
theorem share' {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (T : ℕ) (H : Finset ℕ) (a : ι → ZMod p)
    (y : ℕ → ι → ZMod p) (n₀ : ZMod p) (n : ℕ → ZMod p) (h : ∀ i ∈ H, 0 < i ∧ i < p)
    (hf : ¬ ∀ j, OnPoly T H (a j) fun i => y i j) :
    odds (unif (ι → ZMod p)) (fun β => OnPoly T H (∑ j, β j * a j + n₀) fun i => ∑ j, β j * y i j + n i) ≤ 1 / p := by
  convert share_holds p ι T H a y n₀ n h hf

/-! ## The three kinds of claim, over the second coin -/
theorem groups_le (hT : T ≤ 128) (hz : ∑ i, |Sum.elim U.values (centred U.mask) i| ≤ 1900000000000) (bits : Bits)
    (shown : Shown L) (l : Fin 34) (hl : gap U bits shown l ≠ 0) :
    odds (unif (Weights L)) (Groups T U bits shown) ≤ 2 ^ (-133.88 : ℝ) := by
  refine (odds_mono (F := fun w : Weights L => ∀ k, ∑ b, (w.1 l k).1 b * ∑ r, (w.1 l k).2 r * gap U bits shown l b r =
      (joined (U.digitMask l k) : ℤ)) fun w h k => ?_).trans (odds_prod_le' fun _ => ?_)
  · have h1 := join_mod (prime_prime l).pos hT _ _ _ hz (h l k).1
    rw [gap_form, ← (h l k).2, h1]; ring
  · refine (odds_some' (C := fun l => Fin (count l) → (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) l
      fun c => ∀ k, ∑ b, (c k).1 b * ∑ r, (c k).2 r * gap U bits shown l b r = (joined (U.digitMask l k) : ℤ)).le.trans ?_
    exact (odds_pow (fun k (c : (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) =>
      ∑ b, c.1 b * ∑ r, c.2 r * gap U bits shown l b r = (joined (U.digitMask l k) : ℤ))
      fun k => row' _ hl _).trans (counts_holds.2.2.2.2.2.1 l)

theorem key_le (hT : T ≤ 128) (hz : ∑ i, |U.secret i| ≤ 1900000000000) (h : U.t ≠ fun r => ∑ i, U.A r i * U.secret i) :
    odds (unif (Weights L)) (Key T U) ≤ 2 ^ (-137.99 : ℝ) := by
  have hv : (fun r => U.t r - ∑ i, U.A r i * (U.secret i : ZMod q)) ≠ 0 := fun e => h (funext fun r => sub_eq_zero.1 (congrFun e r))
  refine (odds_mono (F := fun w : Weights L => ∀ k, ∑ r, w.2.1 k r * (U.t r - ∑ i, U.A r i * (U.secret i : ZMod q)) =
      (joined (U.digitMaskT k) : ℤ)) fun w h k => ?_).trans (odds_prod_le fun _ => odds_prod_le' fun _ => ?_)
  · have h1 := join_mod (Fact.out : q.Prime).pos hT _ _ _ hz (h k).1
    have h2 : ∑ i, (∑ r, w.2.1 k r * U.A r i) * (U.secret i : ZMod q) = ∑ r, w.2.1 k r * ∑ i, U.A r i * (U.secret i : ZMod q) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← (h k).2, h1, h2]; ring
  · exact (odds_pow (fun k (β : Fin 1536 → ZMod q) => ∑ r, β r * (U.t r - ∑ i, U.A r i * (U.secret i : ZMod q)) =
      (joined (U.digitMaskT k) : ℤ)) fun k => line' _ hv _).trans counts_holds.2.2.2.2.2.2.1

theorem shares_le (hT : T ≤ 128) (hz : ∑ i, |U.secret i| ≤ 1900000000000) (hH : ∀ i ∈ U.honest, 1 ≤ i ∧ i ≤ 128) (l : Fin 6)
    (h : ¬ ∀ j, OnPoly T U.honest ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) fun i => U.point l i j) :
    odds (unif (Weights L)) (Shares T U) ≤ 2 ^ (-277.83 : ℝ) := by
  have hk : ∑ j, |U.secret (L.key j)| ≤ 1900000000000 := by
    refine le_trans ?_ hz
    rw [← Finset.sum_map univ L.key fun i => |U.secret i|]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  have hp : ∀ l, 128 < primeQ l := by decide +kernel
  refine (odds_mono (F := fun w : Weights L => ∀ k, OnPoly T U.honest
      (∑ j, w.2.2 l k j * ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) + ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l)))
      fun i => ∑ j, w.2.2 l k j * U.point l i j + U.maskPoint l k i) fun w h k => ?_).trans
    (odds_prod_le fun _ => odds_prod_le fun _ => ?_)
  · have h1 := join_mod (Fact.out : (primeQ l).Prime).pos hT _ _ _ hk (h l k).1
    have h2 := (h l k).2
    rw [h1] at h2
    have e : ∑ j, w.2.2 l k j * ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) + ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l)) =
        ∑ j, w.2.2 l k j * (U.secret (L.key j) : ZMod (primeQ l)) + ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l)) -
          ∑ j, w.2.2 l k j * (U.d j : ZMod (primeQ l)) := by
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]; exact h2
  · refine (odds_some' (C := fun l => Fin 10 → Fin 15360 → ZMod (primeQ l)) l fun c => ∀ k, OnPoly T U.honest
      (∑ j, c k j * ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) + ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l)))
      fun i => ∑ j, c k j * U.point l i j + U.maskPoint l k i).le.trans ?_
    exact (odds_pow (fun k (β : Fin 15360 → ZMod (primeQ l)) => OnPoly T U.honest
      (∑ j, β j * ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) + ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l)))
      fun i => ∑ j, β j * U.point l i j + U.maskPoint l k i)
      fun k => share' T _ _ (U.point l) _ _ (fun i hi => ⟨(hH i hi).1, (hH i hi).2.trans_lt (hp l)⟩) h).trans
      (counts_holds.2.2.2.2.2.2.2 l)

theorem two_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ≥0∞) ^ a ≤ 2 ^ b := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem sound_holds : Sound := by
  intro L T U answer hL h1 hT hS hF
  by_cases hm : (T * 2 ^ 63 : ℤ) ≤ 128 * lenSq (centred U.mask)
  · refine le_trans (odds_prod_le' fun w => ?_) le_self_add
    refine (odds_mono fun bits h => ?_).trans (projection_any (M := P') (B := 2 ^ 63) (padded (centred U.mask))
      (centred U.mask₂) h1 hT (by norm_num) (by norm_num [P']) ?_)
    · exact_mod_cast h.1.2.1
    · have := lenSq_le_padded (by norm_num) U.mask
      push_cast; linarith
  by_cases hu : (T * 2 ^ 69 : ℤ) ≤ 128 * lenSq (centred U.u)
  · refine le_trans (odds_prod_le' fun w => ?_) le_self_add
    refine (odds_mono fun bits h => ?_).trans (projection_any (M := P') (B := 2 ^ 69) (padded (centred U.u))
      (centred U.mask₃) h1 hT (by norm_num) (by norm_num [P']) ?_)
    · exact_mod_cast h.1.2.2
    · have := lenSq_le_padded (by norm_num) U.u
      push_cast; linarith
  obtain ⟨hz, hz'⟩ := values_small U hT hS hm hu
  rcases hF with h | h | ⟨b, h⟩ | h | ⟨l, h⟩
  · exact absurd h hm
  · exact absurd h hu
  · refine (odds_mono (F := fun c : Bits × Weights L =>
        128 * normSq (L.modulus b) (Projection.image c.1 (U.error b) (groupMask U b)) ≤ 88 * T * L.boundSq b ∨
        ((∃ l, gap U c.1 (answer c.1) l ≠ 0) ∧ Groups T U c.1 (answer c.1) c.2)) fun c h => ?_).trans
      ((odds_or _ _ _).trans (add_le_add (odds_prod_le' fun _ => ?_) (odds_prod_le fun bits => ?_)))
    · by_cases hg : ∃ l, gap U c.1 (answer c.1) l ≠ 0
      · exact Or.inr ⟨hg, h.2.1⟩
      · have := no_gap U c.1 (answer c.1) b fun l r => by
          have e : gap U c.1 (answer c.1) l = 0 := by by_contra e; exact hg ⟨l, e⟩
          rw [e]; rfl
        exact Or.inl (by linarith [h.1.1 b])
    · exact projection_any _ _ h1 hT (hL b).1 (hL b).2 h
    · by_cases hg : ∃ l, gap U bits (answer bits) l ≠ 0
      · obtain ⟨l, hl⟩ := hg
        exact (odds_mono fun w h => h.2).trans (groups_le U hT hz bits _ l hl)
      · rw [odds_false _ fun w h => hg h.1]; exact zero_le
  · exact le_trans (odds_prod_le fun bits => (odds_mono fun w h => h.2.2.1).trans
      ((key_le U hT hz' h).trans (two_le (by norm_num)))) le_add_self
  · exact le_trans (odds_prod_le fun bits => (odds_mono fun w h => h.2.2.2).trans
      ((shares_le U hT hz' hS.2 l h).trans (two_le (by norm_num)))) le_add_self
end Graupel.Keygen.Checks
