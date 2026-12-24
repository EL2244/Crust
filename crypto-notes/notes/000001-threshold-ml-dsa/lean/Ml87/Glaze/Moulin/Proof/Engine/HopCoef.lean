import Ml87.Glaze.Moulin.Proof.Engine.FactsPrime
import Ml87.Glaze.Moulin.Proof.Engine.HintPi
import Ml87.Glaze.Moulin.Proof.Engine.HopPi
-- A copy of `Moulin.Proof.Engine.HopCoef`, cut to what is used here, with no constant changed.
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Q' : Type} {R : Q' → Type} {d N M : ℕ}

def coef (d : ℕ) (μ : PMF ℤ) : PMF O := (Subgaussian.pi fun _ : Fin (16384 / d) => μ).map fun v => poly d (nth v)
def bell (d : ℕ) : PMF O := coef d (gauss 3.2 0)
def even (d N : ℕ) : PMF O := coef d (upto N)
def modOf : Field G → ℕ | .line l => l.mod | .ka _ | .kb _ => QK | _ => Q
def flatLaw : PMF (Field G → O) := (Subgaussian.pi fun f : Field oneSeat => even f.stride (modOf f)).map fun u f => u f.merged

theorem law_below (a : (x : Q') → PMF (R x)) (N : ℕ) : lawOf a (below N : Coin.Prog Q' R ℤ) = upto N := rfl
theorem law_elt (a : (x : Q') → PMF (R x)) (d : ℕ) (p : Coin.Prog Q' R ℤ) : lawOf a (elt d p) = coef d (lawOf a p) := by
  rw [lawOf_elt_family, law_family]; rfl
theorem law_even (a : (x : Q') → PMF (R x)) (d N : ℕ) : lawOf a (elt d (below N) : Coin.Prog Q' R O) = even d N := by
  rw [law_elt, law_below]; rfl
theorem law_flat (a : (x : Q') → PMF (R x)) : lawOf a (flat : Coin.Prog Q' R (Field G → O)) = flatLaw := by
  unfold flat; rw [lawOf_map, law_family]; unfold flatLaw
  congr 2; funext f; rw [law_even]; cases f <;> rfl
theorem law_bell (H : Bytes → Out) (d : ℕ) : lawOf (askLaw H) (elt d (Coin.call (Ask.gauss 3.2 0))) = bell d := by
  rw [law_elt, lawOf_call]; rfl
theorem law_hard (d : ℕ) : lawOf (portLaw true) (hard (G := G) d) = bell d := by
  unfold hard draw; rw [law_elt, lawOf_call]; rfl
theorem In_coef (hd : d ∣ 16384) {μ : PMF ℤ} {x : O} (h : x ∈ (coef d μ).support) : In d x := by
  unfold coef at h
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact In_poly hd _
theorem poly_congr {v w : ℕ → ℤ} (h : ∀ i < 16384 / d, v i = w i) : poly d v = poly d w :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem low_poly (v : Fin (16384 / 1) → ℤ) (g : Fin 42) :
    low (poly 1 (nth v)) g = poly 128 (nth fun i : Fin (16384 / 128) => v ⟨128 * i.val + g.val, by omega⟩) := by
  unfold low strand
  refine poly_congr fun i hi => ?_
  rw [co_poly, if_pos ⟨one_dvd _, by omega⟩, Nat.div_one (128 * i + ↑g)]
  simp only [nth]
  rw [dif_pos (show 128 * i + ↑g < 16384 / 1 by omega), dif_pos hi]
theorem mean_low (μ : PMF ℤ) (φ : (Fin 42 → O) → ℝ≥0∞) :
    mean (coef 1 μ) (fun x => φ (low x)) = mean (Subgaussian.pi fun _ => coef 128 μ) φ := by
  unfold coef; rw [Base.mean_map]
  have hl : ∀ v : Fin (16384 / 1) → ℤ, low (poly 1 (nth v)) =
      fun g => poly 128 (nth fun i : Fin (16384 / 128) => v ⟨128 * i.val + g.val, by omega⟩) :=
    fun v => funext fun g => low_poly v g
  simp only [hl]
  let e : Fin 42 × Fin (16384 / 128) → Fin (16384 / 1) := fun k => ⟨128 * k.2.val + k.1.val, by omega⟩
  have he : Injective e := fun k k' h => by
    have := congrArg Fin.val h; simp only [e] at this
    ext <;> simp <;> omega
  refine (mean_pi_comp (fun _ => μ) he fun w => φ fun g => poly 128 (nth fun i => w (g, i))).trans ?_
  refine (mean_pi_curry (fun _ _ => μ) fun w => φ fun g => poly 128 (nth (w g))).symm.trans ?_
  exact mean_pi_map _ (fun _ v => poly 128 (nth v)) (fun _ => rfl) φ
theorem mean_upto (hN : 0 < N) (g : ℤ → ℝ≥0∞) : mean (upto N) g = (N : ℝ≥0∞)⁻¹ * ∑ i ∈ range N, g i := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  unfold upto; rw [Base.mean_map]; unfold mean
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.add_sub_cancel, ← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => g i) (n + 1)
theorem sum_periodic (M k : ℕ) (F : ℕ → ℝ≥0∞) (hF : ∀ q i, F (M * q + i) = F i) :
    ∑ i ∈ range (M * k), F i = k * ∑ r ∈ range M, F r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_add, ih]; simp only [hF]; push_cast; ring
theorem sum_affine (hM : 0 < M) {a : ℤ} (ha : IsCoprime a M) (c : ℤ) (g : ℤ → ℝ≥0∞) :
    ∑ r ∈ range M, g ((a * r + c) % M) = ∑ r ∈ range M, g r := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hu : IsUnit (a : ZMod (n + 1)) := by
    obtain ⟨u, v, h⟩ := ha
    refine IsUnit.of_mul_eq_one (u : ZMod (n + 1)) ?_
    have := congrArg (fun z : ℤ => (z : ZMod (n + 1))) h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self, mul_zero, add_zero] at this
    rw [mul_comm]; exact this
  let f : ZMod (n + 1) ≃ ZMod (n + 1) := (Units.mulLeft hu.unit).trans (Equiv.addRight (c : ZMod (n + 1)))
  rw [show ∑ r ∈ range (n + 1), g ((a * r + c) % ↑(n + 1)) = ∑ x : ZMod (n + 1), g ((a * (x.val : ℤ) + c) % ↑(n + 1))
      from (Fin.sum_univ_eq_sum_range (fun r => g ((a * r + c) % ↑(n + 1))) (n + 1)).symm,
    show ∑ r ∈ range (n + 1), g r = ∑ x : ZMod (n + 1), g (x.val : ℤ) from (Fin.sum_univ_eq_sum_range (fun r => g r) (n + 1)).symm]
  conv_rhs => rw [← f.sum_comp]
  refine sum_congr rfl fun x _ => congrArg g ?_
  have : ((a * (x.val : ℤ) + c : ℤ) : ZMod (n + 1)) = f x := by
    simp only [f, Equiv.trans_apply, Units.mulLeft_apply, Equiv.coe_addRight, IsUnit.unit_spec]; push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← this, ZMod.val_intCast]
theorem upto_affine (hN : 0 < N) (hM : M ∣ N) {a : ℤ} (ha : IsCoprime a M) (c : ℤ) :
    (upto N).map (fun z => (a * z + c) % M) = upto M := by
  obtain ⟨k, rfl⟩ := hM
  have hM : 0 < M := Nat.pos_of_mul_pos_right hN
  have hk : 0 < k := Nat.pos_of_mul_pos_left hN
  refine Base.ext_mean fun g => ?_
  rw [Base.mean_map, mean_upto hN, mean_upto hM]
  rw [sum_periodic M k (fun i => g ((a * i + c) % M)) fun q i => by
    push_cast; congr 1; rw [show a * (M * q + i : ℤ) + c = a * i + c + M * (a * q) by ring, Int.add_mul_emod_self_left]]
  rw [sum_affine hM ha, ← mul_assoc]
  congr 1
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hM.ne')) (Or.inl (ENNReal.natCast_ne_top M)), mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k), mul_one]
theorem pos_affine (hd : d ∣ 16384) (a : ℤ) {c : O} (hc : In d c) (w : ℕ → ℤ) :
    pos M (a • poly d w + c) = poly d fun i => (a * w i + co c (d * i)) % M := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  refine ext_co fun n hn => ?_
  unfold pos
  rw [co_onCo, if_pos hn, co_add, co_smul, co_poly, co_poly]
  by_cases h : d ∣ n
  · have h2 : n / d < 16384 / d := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, Nat.mul_div_cancel_left _ hd0]; exact Nat.div_lt_of_lt_mul (hk ▸ hn)
    rw [if_pos ⟨h, h2⟩, if_pos ⟨h, h2⟩, Nat.mul_div_cancel' h]
  · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1), (In_iff hd).1 hc n h]; simp
theorem even_affine (hd : d ∣ 16384) (hN : 0 < N) (hM : M ∣ N) {a : ℤ} (ha : IsCoprime a M) {c : O} (hc : In d c) :
    (even d N).map (fun x => pos M (a • x + c)) = even d M := by
  refine Base.ext_mean fun g => ?_
  unfold even coef
  rw [Base.mean_map, Base.mean_map, Base.mean_map]
  have h (v : Fin (16384 / d) → ℤ) : pos M (a • poly d (nth v) + c) =
      poly d (nth fun i : Fin (16384 / d) => (a * v i + co c (d * i)) % M) := by
    rw [pos_affine hd a hc]
    exact poly_congr fun i hi => by simp only [nth, dif_pos hi]
  simp only [h]
  exact mean_pi_map _ (fun (i : Fin (16384 / d)) z => (a * z + co c (d * i)) % M) (fun i => upto_affine hN hM ha _)
    fun v => g (poly d (nth v))
theorem even_shift (hd : d ∣ 16384) (hN : 0 < N) (hM : M ∣ N) {c : O} (hc : In d c) :
    (even d N).map (fun x => pos M (x + c)) = even d M := by
  simpa using even_affine hd hN hM isCoprime_one_left hc
theorem even_pos (hd : d ∣ 16384) (hN : 0 < N) (hM : M ∣ N) : (even d N).map (pos M) = even d M := by
  simpa using even_shift hd hN hM (In_zero hd)
theorem even_smul (hd : d ∣ 16384) (hN : 0 < N) {a : ℤ} (ha : IsCoprime a N) :
    (even d N).map (fun x => pos N (a • x)) = even d N := by
  simpa using even_affine hd hN dvd_rfl ha (In_zero hd)
theorem Q_pos : 0 < Q := by norm_num
theorem Q0_pos : 0 < Q0 := by norm_num
theorem Q0_dvd : Q0 ∣ Q := Q0_dvd_Q
theorem In_any (x : O) : In 1 x := (In_iff (one_dvd _)).2 fun i h => absurd (one_dvd i) h
end Moulin.Engine.Hop
