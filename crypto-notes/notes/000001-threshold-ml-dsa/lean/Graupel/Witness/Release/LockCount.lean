import Common.Channels.Proof.PadsLaw
import Graupel.LockHides.Proof.Support
import Graupel.Witness.Release.Other
open Graupel.Live.Sums Graupel.Proof Common.Hop
/-! # Graupel: a shut lock opens seldom, and a wrong mask leaves a long response -/
noncomputable section
namespace Graupel.Unlocked
open Classical Finset Function Common Graupel.Control Graupel.Live Graupel.Luck.Tie
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {s : Scene E}

/-! ## Counting -/
theorem pi_le {n k : ℕ} {X : Type} [Fintype X] [Nonempty X] (V : Fin n → Finset X) (few : ∀ i, #(V i) ≤ k) (P : (Fin n → X) → Prop)
    [DecidablePred P] {fin : Fintype (Fin n → X)} (h : ∀ v, P v → ∀ i, v i ∈ V i) : avg (unif (Fin n → X)) (fun v => if P v then 1 else 0) ≤ (k / Fintype.card X : ℝ≥0∞) ^ n := by
  obtain rfl : fin = Pi.instFintype := Subsingleton.elim ..
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype, ← mul_sum]
  rw [sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, mul_pow, mul_comm, ENNReal.inv_pow]
  refine mul_le_mul_left ?_ _
  have : #{v | P v} ≤ k ^ n := (card_le_card (t := Fintype.piFinset V) fun v m => Fintype.mem_piFinset.2 (h v (mem_filter.1 m).2)).trans
    ((Fintype.card_piFinset V).trans_le ((prod_le_pow_card _ _ k fun i _ => few i).trans_eq (by simp)))
  exact_mod_cast this
/-- The residues y with ρ + y / 769 within 309 / 2048 of an integer. -/
def window (ρ : ℝ) : Finset ZP := (Icc ⌈-769 * ρ - 117⌉ (⌈-769 * ρ - 117⌉ + 234)).image Int.cast
theorem window_card (ρ) : #(window ρ) ≤ 235 := card_image_le.trans (by rw [Int.card_Icc]; omega)
theorem mem_window {ρ : ℝ} {y z : ℤ} (h : |2048 * (ρ + y / 769) - 2048 * z| ≤ 309) : (y : ZP) ∈ window ρ := by
  refine mem_image.2 ⟨y - 769 * z, mem_Icc.2 ⟨Int.ceil_le.2 ?_, ?_⟩, ?_⟩
  · push_cast; linarith [(abs_le.1 h).1]
  · have := Int.le_ceil (-769 * ρ - 117)
    rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [(abs_le.1 h).2]
  · push_cast; rw [show (769 : ZP) = 0 from rfl, zero_mul, sub_zero]

/-! ## The first 16 places -/
/-- The products of a matrix with d g at the places 0 to 15, modulo P. -/
def places (g : LockSecret) (d : ℤ) : LockMatrix →+ (Fin 16 → ZP) where
  toFun B i := lockDot (B 0) (fun k => (g k : ZP)) (i.castLE (by decide)) * d
  map_zero' := funext fun i => by simp [lockDot, ringMul]
  map_add' B B' := funext fun i => by
    simp only [lockDot, ringMul, Pi.add_apply, ← add_mul, ← sum_add_distrib]
    exact congrArg (· * _) (sum_congr rfl fun c _ => sum_congr rfl fun e _ => by split_ifs <;> ring)
theorem product_cast (B : LockMatrix) (g : LockSecret) (d : ℤ) (i : Fin 16) :
    ((Lock.product B g (i.castLE (by decide)) * d : ℤ) : ZP) = places g d B i := by
  have row : (i.castLE (by decide) : LockPlace).divNat = 0 := Fin.ext (by simp only [Fin.coe_divNat, Fin.val_castLE, Fin.val_zero]; omega)
  have col : (i.castLE (by decide) : LockPlace).modNat = i.castLE (by decide) := Fin.ext (by simp only [Fin.coe_modNat, Fin.val_castLE]; omega)
  simp only [Lock.product, places, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lockDot, ringMul, row, col, Int.cast_mul, Int.cast_sum,
    apply_ite (Int.cast : ℤ → ZP), Int.cast_neg, ZMod.coe_valMinAbs]
/-- The secret has a coefficient that is not 0 modulo P, and those from 240 on are 0. -/
def Usable (g : LockSecret) : Prop := (∃ k, (g k : ZP) ≠ 0) ∧ ∀ k, 240 ≤ k.val % 256 → g k = 0
theorem places_onto {g : LockSecret} {d : ℤ} (h : Usable g) (unit : (d : ZP) ≠ 0) : Surjective (places g d) := by
  have : Fact (Nat.Prime P) := ⟨by norm_num [P]⟩
  obtain ⟨⟨k, hk⟩, high⟩ := h
  obtain ⟨⟨c, e₀⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨t, ht, top⟩ := exists_max_image {e : Fin 256 | (g (finProdFinEquiv (c, e)) : ZP) ≠ 0} id ⟨e₀, mem_filter.2 ⟨mem_univ _, hk⟩⟩
  replace ht := (mem_filter.1 ht).2
  have low : t.val < 240 := by_contra fun u => ht (by
    rw [high _ (by simp only [finProdFinEquiv_apply_val]; omega), Int.cast_zero])
  let put : (Fin 16 → ZP) →+ LockMatrix := ⟨⟨fun b _ c' k => if c' = c then ∑ j : Fin 16, if k + t = j.castLE (by decide) then b j else 0 else 0,
    by funext _ c' k; simp⟩, fun b b' => by
      funext _ c' k
      simp only [Pi.add_apply]
      split_ifs
      · rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
      · simp⟩
  refine Surjective.of_comp (g := put) (Finite.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((places g d).comp put)).2 fun b zero => ?_))
  by_contra ne
  obtain ⟨i, hi, most⟩ := exists_max_image {j | b j ≠ 0} id (let ⟨j, u⟩ := ne_iff.1 ne; ⟨j, mem_filter.2 ⟨mem_univ _, u⟩⟩)
  replace hi := (mem_filter.1 hi).2
  have at' (e : Fin 256) : put b 0 c (i.castLE (by decide) - e) = ∑ j : Fin 16, if i.castLE (by decide) - e + t = j.castLE (by decide) then b j else 0 :=
    if_pos rfl
  have := congrFun zero i
  simp only [AddMonoidHom.comp_apply, places, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lockDot, Pi.zero_apply, mul_eq_zero, unit, or_false] at this
  rw [sum_eq_single c (fun c' _ u => by simp [ringMul, put, u]) (by simp), ringMul, sum_eq_single t (fun e _ u => ?_) (by simp), at',
    sub_add_cancel, sum_eq_single i (fun j _ u => if_neg fun e => u (Fin.castLE_injective _ e).symm) (by simp), if_pos rfl] at this
  · split_ifs at this <;> simp [hi, ht] at this
  by_cases far : (g (finProdFinEquiv (c, e)) : ZP) = 0
  · rw [far, mul_zero]
  have le : e.val ≤ t.val := top e (mem_filter.2 ⟨mem_univ _, far⟩)
  rw [at', sum_eq_zero fun j _ => ?_]
  · simp
  split_ifs with same
  swap; · rfl
  by_contra nz
  have back : j.val ≤ i.val := most j (mem_filter.2 ⟨mem_univ _, nz⟩)
  have := congrArg Fin.val same
  have ne : e.val ≠ t.val := fun z => u (Fin.ext z)
  simp only [Fin.val_add, Fin.sub_def, Fin.val_castLE] at this
  omega
theorem keys_usable (n : Fin 5) : avg keyGenDist (fun κ => if Usable (κ.g n) then 0 else 1) ≤ 1 / 2 ^ 30 := by
  have law (G : LockSecret → ℝ≥0∞) : avg keyGenDist (fun κ => G (κ.g n)) = avg lockSecret G := by
    unfold keyGenDist keyGen
    iterate 2 rw [lazy_sample]; refine avg_same fun _ => ?_
    refine (congrArg (avg · _) (lazy_three Oracle.dist (x := .expandA _) (y := .halvesSk _) (z := .halvesOk _) _ nofun nofun nofun)).trans ?_
    refine avg_same fun A => avg_same fun h => avg_same fun h' => ?_
    iterate 2 rw [lazy_sample]; refine avg_same fun _ => ?_
    rw [lazy_sample]
    refine (avg_along (ψ := fun g => G (g n)) fun g => ?_).trans ((avg_map' _ (fun g : Fin 5 → LockSecret => g n) G).symm.trans
      (congrArg (avg · G) (Lock.each_coordinate (fun _ : Fin 5 => lockSecret) n)))
    iterate 4 rw [lazy_sample]; refine avg_same fun _ => ?_
    exact avg_pure ..
  rw [law fun g => if Usable g then 0 else 1]
  refine (avg_le_avg (F' := fun g => if g = 0 then 1 else 0) fun g m => ?_).trans ?_
  · have each := Up.Sums.Wit.of_each m
    by_cases v : g = 0
    · rw [if_pos v]; split_ifs <;> simp
    refine (if_pos ⟨by_contra fun zero => v (funext fun k => ?_), fun k high => ?_⟩).trans_le zero_le
    · have small : |g k| ≤ 1 := by
        have := each k
        split_ifs at this
        exacts [Up.Sums.Wit.trit_small this, by rw [(PMF.mem_support_pure_iff ..).1 this]; simp]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (not_not.1 (not_exists.1 zero k))
      have := abs_le.1 small
      simp only [P, Pi.zero_apply] at *
      omega
    · have := each k
      rw [if_neg (by omega)] at this
      exact (PMF.mem_support_pure_iff ..).1 this
  have half : ternary 0 ≤ 1 / 2 := by
    rw [ternary, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [PMF.uniformOfFintype_apply]
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc 2, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul, ENNReal.inv_mul_cancel (by simp) (by simp)]
  rw [avg, tsum_eq_single 0 fun g u => by simp [u], if_pos rfl, mul_one, lockSecret, each_apply]
  refine (prod_le_prod_of_subset_of_le_one' (subset_univ {i : Fin (4 * 256) | i.val < 30}) fun _ _ _ => PMF.coe_le_one ..).trans
    ((prod_le_pow_card _ _ (1 / 2) fun i m => ?_).trans_eq ?_)
  · rw [if_pos (by have := (mem_filter.1 m).2; omega)]; exact half
  · rw [Fin.card_filter_val_lt, one_div, one_div, ENNReal.inv_pow]; rfl

/-! ## Decoding -/
theorem lock_added_le (m x u) : |added E .lock m x u| ≤ 61 := by
  have most : |Noise.lock.value u| ≤ 121 * 2 ^ 53 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (Builds.Value.scan_le _) (abs_nonneg _))).trans ?_)
    decide +kernel
  have most' : |(Noise.lock.value u : ℝ)| ≤ 121 * 2 ^ 53 := by exact_mod_cast most
  rw [added, smudge, Round.out_eq, show Noise.lock.bits = 54 from rfl]
  generalize E.scaled 54 m x = C
  generalize Noise.lock.value u = d at most'
  have lo := Int.floor_le (((C : ℝ) + d + 2 ^ 54 / 2) / 2 ^ 54)
  have hi := Int.lt_floor_add_one (((C : ℝ) + d + 2 ^ 54 / 2) / 2 ^ 54)
  rw [abs_le] at most' ⊢
  constructor <;> linarith [most'.1, most'.2]
theorem smudge_near {S : Finset Party} (small : #S ≤ 4) (x : Party → ZQ) (u : Party → NoiseBytes) {r e : ℝ}
    (aim : EqModOne (∑ j ∈ S, x j) (r + e)) (tiny : |(2 ^ 11 : ℕ) * e| ≤ 1 / 4) :
    ∃ z : ℤ, |(∑ j ∈ S, smudge E .lock (2 ^ 11) (x j) (u j) : ℤ) - 2048 * r - 2048 * z| ≤ 245 := by
  choose k hk using fun j => E.scaled_near 54 (2 ^ 11) (x j)
  obtain ⟨z, hz⟩ := (EqModOne.sum S fun j _ => Up.aims_val (x j)).differ aim
  rw [← q6] at hz
  refine ⟨z + ∑ j ∈ S, k j, ?_⟩
  have near (j : Party) : |(smudge E .lock (2 ^ 11) (x j) (u j) : ℝ) - 2048 * ((x j).val / Q + k j)| ≤ 61 + 1 / 512 := by
    have a := abs_le.1 (lock_added_le (E := E) (2 ^ 11) (x j) (u j)); have b := abs_le.1 (hk j)
    rw [added, show Noise.lock.bits = 54 from rfl] at a
    push_cast at b
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have all := (abs_sum_le_sum_abs _ S).trans (sum_le_card_nsmul _ _ _ fun j _ => near j)
  have card : (#S : ℝ) ≤ 4 := by exact_mod_cast small
  rw [nsmul_eq_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib, hz] at all
  push_cast at tiny ⊢
  rw [abs_le] at all tiny ⊢
  constructor <;> nlinarith [all.1, all.2, tiny.1, tiny.2]
theorem digit_of {B : ℕ} {y : ℕ → ℕ} (h : ∀ i, y i < B) (n : ℕ) :
    ∑ i ∈ range n, y i * B ^ i < B ^ n ∧ ∀ k < n, (∑ i ∈ range n, y i * B ^ i) / B ^ k % B = y k := by
  have pos : 0 < B := (Nat.zero_le _).trans_lt (h 0)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine ⟨by have := Nat.mul_le_mul_right (B ^ n) (Nat.succ_le_of_lt (h n)); rw [pow_succ, mul_comm _ B]; have := ih.1; rw [Nat.succ_mul] at *; omega, fun k lt => ?_⟩
    rcases (Nat.lt_succ_iff.1 lt).lt_or_eq with lt | rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [show y (k + m + 1) * B ^ (k + m + 1) = B ^ k * (B * (y (k + m + 1) * B ^ m)) by ring, Nat.add_mul_div_left _ _ (by positivity),
        Nat.add_mul_mod_self_left, ih.2 k lt]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ih.1, zero_add, Nat.mod_eq_of_lt (h k)]
/-- If the string of the first signer decodes, then each of its symbols is the digit of the string. -/
theorem symbol_eq {S : Finset Party} {j : Party} (small : #S ≤ 4) (first : rank S j = 0) {L : LockShare} {uk : Key}
    (h : Live.decodeString S j L = uk) (i : Fin 16) : ((L (i.castLE (by decide))).val + 64) % 2048 / 128 = number uk / 16 ^ i.val % 16 := by
  have bits : symbolBits #S = 4 := if_pos (by omega)
  let symbol (i : ℕ) : ℕ := ((L (.ofNat _ i)).val + 64) % 2048 / 128
  obtain ⟨most, digit⟩ := digit_of (B := 16) (y := symbol) (fun _ => by simp only [symbol]; omega) 64
  have form (b : Fin 32) : (uk b).val = (∑ i ∈ range 64, symbol i * 16 ^ i) / 256 ^ b.val % 256 := by
    rw [← h]
    simp only [Live.decodeString, bits, show #{k ∈ S | k < j} = 0 from first, zero_mul, zero_add, Fin.val_ofNat, pow_mul]
    rfl
  generalize ∑ i ∈ range 64, symbol i * 16 ^ i = n at most digit form
  have whole : number uk = n := by
    rw [number, sum_congr rfl fun b _ => by rw [form b], ← sum_range fun b => n / 256 ^ b % 256 * 256 ^ b, digits_sum]
    exact Nat.mod_eq_of_lt (most.trans_eq (by norm_num))
  rw [whole, digit i (by omega), show i.castLE (by decide) = Fin.ofNat (64 * 256) i.val from Fin.ext (Nat.mod_eq_of_lt (by omega)).symm]
/-- The signers' shares of the lock add up to the mask. -/
theorem lock_fit (h : s.Formed F T N) (k : s.Sound T N C) (π : LockPlace) (inside : π.val < lockPlaces #s.S) : ∃ e : ℝ,
    |(2 ^ 11 : ℕ) * e| ≤ 1 / 4 ∧ EqModOne (∑ j ∈ s.S, lockValues (s.p j) s.S s.B s.ct π) (Lock.mask s.B s.κ.g ((s.value.val : ℤ) - s.v'.val)
      ((Up.Sums.armed s.κ.below s.α s.a.position s.c).rejected s.v') π + e) := by
  obtain ⟨a, K, e⟩ := h.secrets
  have takes : (setup E T N C).Takes s.S := ⟨h.inside, h.many⟩
  have fits : (setup E T N C).Fits := Two.Actual.fits _ _ _ E.host T N C (h.many.trans takes.card_le) k.most k.few
  obtain ⟨-, lock⟩ := ((Two.Up.Sums.fitted _ _ s.κ.below a s.S fits k.exact takes).1 s.α s.a.position k.passes).2 s.c k.good 0
  have own : (setup E T N C).ctL 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position s.c = s.ctv :=
    congrFun (congrFun (congrFun (congrFun (k.alike.value 0) _) _) _) _
  rw [own] at lock
  have share (ct : Ciphertext) (j : Party) (hj : j ∈ s.S) : phaseShare (s.p j) s.S ct = Two.Up.Setup.phaseShare
      (setup E T N C) s.S (Two.Up.Setup.share _ (Two.Up.Setup.whole _ s.κ.below) a) ct j := by rw [e j hj]; rfl
  obtain ⟨y, hy, aim⟩ := fit_at (lock s.B s.v') k.most nofun ⟨π, inside⟩
  have place : Fin.ofNat (64 * 256) π.val = π := Fin.ofNat_val_eq_self π
  rw [Up.Sums.plainLock, place] at aim
  refine ⟨y, hy, Eq.mpr (congrArg (EqModOne · _) (sum_congr rfl fun j hj => ?_)) aim⟩
  have products : Two.Up.Setup.switched (setup E T N C) 0 s.κ.below.table ((setup E T N C).ctD s.ctv s.v')
      ((setup E T N C).ctB 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v')) = s.ct := by
    rw [show (setup E T N C).ctB 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v') = _ from
      congrFun (congrFun (congrFun (congrFun (k.alike.reject 0) s.κ.table) s.block) _) _]
    exact funext fun m => congrFun (congrFun (congrFun (k.alike.switch 0) s.κ.table) m) _
  simp only [lockValues, Two.Up.Setup.ofLock, share _ j hj, place, products]
  rfl
theorem symbol_near {M : ℤ} {y : ℕ} (h : (((M : ZMod (2 ^ 11)) + (y * 128 : ℕ)).val + 64) % 2048 / 128 = y) :
    ∃ z : ℤ, |M - 2048 * z| ≤ 64 := by
  have val : (((M : ZMod (2 ^ 11)) + (y * 128 : ℕ)).val : ℤ) = (M + y * 128) % 2048 := by
    rw [show (M : ZMod (2 ^ 11)) + (y * 128 : ℕ) = ((M + y * 128 : ℤ) : ZMod (2 ^ 11)) by push_cast; rfl, ZMod.val_intCast]; rfl
  generalize ((M : ZMod (2 ^ 11)) + (y * 128 : ℕ)).val = n at h val
  exact ⟨(M + 64) / 2048, abs_le.2 (by omega)⟩
theorem mask_near (h : s.Formed F T N) (k : s.Sound T N C) (small : #s.S ≤ 4) {j : Party} (m : j ∈ s.S) (first : rank s.S j = 0)
    (opens : Live.decodeString s.S j (∑ i ∈ s.S, s.lockShare F i) = s.unlock F j) (i : Fin 16) : ∃ z : ℤ, |2048 * Lock.mask s.B s.κ.g
      ((s.value.val : ℤ) - s.v'.val) ((Up.Sums.armed s.κ.below s.α s.a.position s.c).rejected s.v') (i.castLE (by decide)) - 2048 * z| ≤ 309 := by
  have bits : symbolBits #s.S = 4 := if_pos (by omega)
  have pos := card_pos.2 ⟨j, m⟩
  have symbol := symbol_eq small first opens i
  have digits := symbols_sum m (s.unlock F) (π := i.castLE (by decide)) (i := i) (by rw [bits]; omega) (by rw [first]; simp)
  have inside : (i.castLE (by decide) : LockPlace).val < lockPlaces #s.S := by
    rw [lockPlaces, if_pos (by omega), Fin.val_castLE]; omega
  generalize (i.castLE (by decide) : LockPlace) = π at *
  obtain ⟨e, tiny, aim⟩ := lock_fit h k π inside
  obtain ⟨z, near⟩ := smudge_near (E := E) small _ (fun n => s.coins F n .lockNoise s.view' (s.lockHash F) π) aim tiny
  have pads := congrFun (pads_cancel h .lock ⟨s.view', s.a, s.lockHash F⟩) π
  rw [bits, pow_mul] at digits
  have sum : (∑ i ∈ s.S, s.lockShare F i) π = ((∑ n ∈ s.S, smudge E .lock (2 ^ 11) (lockValues (s.p n) s.S s.B s.ct π)
      (s.coins F n .lockNoise s.view' (s.lockHash F) π) : ℤ) : ZMod (2 ^ 11)) + (number (s.unlock F j) / 16 ^ i.val % 16 * 128 : ℕ) := by
    rw [Finset.sum_apply] at pads ⊢
    simp only [Scene.lockShare, if_pos inside, sum_add_distrib]
    rw [pads, ← Nat.cast_sum, digits, Int.cast_sum]
    exact add_zero _
  rw [sum] at symbol
  obtain ⟨z', near'⟩ := symbol_near symbol
  refine ⟨z' - z, ?_⟩
  generalize (∑ n ∈ s.S, smudge E .lock (2 ^ 11) (lockValues (s.p n) s.S s.B s.ct π) (s.coins F n .lockNoise s.view' (s.lockHash F) π) : ℤ) = M
    at near near'
  have near' : |(M : ℝ) - 2048 * z'| ≤ 64 := by exact_mod_cast near'
  rw [abs_le] at near near' ⊢
  push_cast
  constructor <;> linarith [near.1, near.2, near'.1, near'.2]
/-- Matrix n moves the mask on the grid 1 / P, by a unit. -/
def Leads (g : Fin 5 → LockSecret) (d r : ℤ) (n : Fin 5) : Prop := ∃ u : ℤ, (u : ZP) ≠ 0 ∧ ∀ B X π,
  Lock.mask (update B n X) g d r π = Lock.mask (update B n 0) g d r π + (Lock.product X (g n) π * u : ℤ) / 769
theorem some_leads (g) {d r : ℤ} (small : |d| < 769 ^ 4) (shut : d ≠ 0 ∨ r = 1) : ∃ n, Leads g d r n := by
  have zero (n π) : Lock.product 0 (g n) π = 0 := by simp [Lock.product, lockDot, ringMul]
  have unit {u : ℤ} (h : ¬ 769 ∣ u) : (u : ZP) ≠ 0 := fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e)
  have lead (n : Fin 5) (u : ℤ) (h : ¬ 769 ∣ u) (e : if n = 4 then r = u else d = 769 ^ (3 - n.val) * u) : Leads g d r n := by
    refine ⟨u, unit h, fun B X π => ?_⟩
    fin_cases n <;> simp [Lock.mask, Fin.sum_univ_four, zero, update_apply, P, P4] at e ⊢ <;> subst e <;> push_cast <;> ring
  rcases shut with ne | rfl
  swap; · exact ⟨4, lead 4 1 (by decide) rfl⟩
  by_cases a : 769 ∣ d
  swap; · exact ⟨3, lead 3 d a (by simp)⟩
  obtain ⟨d, rfl⟩ := a
  by_cases b : 769 ∣ d
  swap; · exact ⟨2, lead 2 d b (by simp)⟩
  obtain ⟨d, rfl⟩ := b
  by_cases c : 769 ∣ d
  swap; · exact ⟨1, lead 1 d c (by simp; ring)⟩
  obtain ⟨d, rfl⟩ := c
  refine ⟨0, lead 0 d (fun ⟨e, he⟩ => ?_) (by simp; ring)⟩
  have := abs_lt.1 small
  omega
theorem windows_seldom {f : LockMatrix →+ (Fin 16 → ZP)} (onto : Surjective f) (ρ : Fin 16 → ℝ) :
    avg (unif LockMatrix) (fun X => if ∀ i, f X i ∈ window (ρ i) then 1 else 0) ≤ 1 / 2 ^ 27 := by
  refine le_of_eq_of_le (Channels.Pads.mean_unif_onto f onto fun v => if ∀ i, v i ∈ window (ρ i) then 1 else 0)
    ((pi_le (fun i => window (ρ i)) (fun _ => window_card _) _ fun _ u => u).trans ?_)
  rw [ZMod.card, show ((235 : ℕ) : ℝ≥0∞) / (P : ℕ) = .ofReal (235 / 769) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp [P],
    ← ENNReal.ofReal_pow (by norm_num), show (1 / 2 ^ 27 : ℝ≥0∞) = .ofReal (1 / 2 ^ 27) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- Matrix n leads in the lock of the scene. -/
abbrev LeadsIn (s : Scene E) (n : Fin 5) : Prop :=
  Leads s.κ.g ((s.value.val : ℤ) - s.v'.val) ((Up.Sums.armed s.κ.below s.α s.a.position s.c).rejected s.v') n
/-- The string of the first signer decodes for few values of the leading matrix. -/
theorem opens_seldom (h : s.Formed F T N) (k : s.Sound T N C) (small : #s.S ≤ 4) {n} (lead : LeadsIn s n) (usable : Usable (s.κ.g n))
    {j : Party} (m : j ∈ s.S) (first : rank s.S j = 0) (B : Fin 5 → LockMatrix) : avg (unif LockMatrix) (fun X =>
      if Live.decodeString s.S j (∑ i ∈ s.S, Scene.lockShare F { s with B := update B n X } i) = s.unlock F j then 1 else 0) ≤ 1 / 2 ^ 27 := by
  let ρ (i : Fin 16) : ℝ := Lock.mask (update B n 0) s.κ.g ((s.value.val : ℤ) - s.v'.val)
    ((Up.Sums.armed s.κ.below s.α s.a.position s.c).rejected s.v') (i.castLE (by decide))
  obtain ⟨u, unit, split⟩ := lead
  refine le_trans (avg_le_avg' fun X => ?_) (windows_seldom (places_onto usable unit) ρ)
  by_cases opens : Live.decodeString s.S j (∑ i ∈ s.S, Scene.lockShare F { s with B := update B n X } i) = s.unlock F j
  swap; · rw [if_neg opens]; exact zero_le
  rw [if_pos opens, if_pos fun i => ?_]
  obtain ⟨z, near⟩ := mask_near (s := { s with B := update B n X }) ⟨h.secrets, h.many, h.inside, h.wide, h.w⟩
    ⟨k.few, k.most, k.exact, k.passes, k.good, k.alike⟩ small m first opens i
  rw [← product_cast]
  exact mem_window (split B X _ ▸ near :)

/-! ## A wrong mask -/
/-- The masks m for which R + m decodes to a value that is short after adding o. -/
def shortSet (b : ℕ) (R : ZMod (2 ^ 8 * q)) (o : Fq) : Finset (ZMod (2 ^ 8 * q)) := (Icc (-b : ℤ) b ×ˢ range 256).image
  fun y => (256 * ((y.1 : Fq) - o).val + y.2 : ℕ) - 128 - R
theorem shortSet_card (b R o) : #(shortSet b R o) ≤ (2 * b + 1) * 256 :=
  card_image_le.trans (by rw [card_product, Int.card_Icc, card_range]; exact Nat.mul_le_mul_right _ (by omega))
theorem mem_shortSet {b : ℕ} {R m : ZMod (2 ^ 8 * q)} {o : Fq} (h : (((((R + m).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq) + o).valMinAbs.natAbs < b) :
    m ∈ shortSet b R o := by
  refine mem_image.2 ⟨((((((R + m).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq) + o).valMinAbs, ((R + m).val + 128) % 256),
    mem_product.2 ⟨mem_Icc.2 (by dsimp only; omega), mem_range.2 (Nat.mod_lt _ (by decide))⟩, ?_⟩
  dsimp only
  rw [ZMod.coe_valMinAbs, add_sub_cancel_right, ZMod.val_natCast, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm m]
  have lt := ZMod.val_lt (R + m)
  have back := ZMod.natCast_zmod_val (R + m)
  generalize (R + m).val = x at lt back ⊢
  rw [← back, show (128 : ZMod (2 ^ 8 * q)) = ((128 : ℕ) : ZMod (2 ^ 8 * q)) from Nat.cast_ofNat.symm, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  simp only [q] at lt ⊢
  omega
attribute [irreducible] shortSet
theorem short_seldom (R : ResponseShare) (o : Vec 5 Fq) : avg (unif ResponseShare) (fun m =>
    if size (centred ((fun i => (((((R + m) i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + o)) < 524288 - 196 then 1 else 0) ≤ 1 / 2 ^ 30 := by
  have few := pi_le (fun i : Fin (5 * 256) => shortSet (524288 - 196) (R i) (o i)) (fun _ => shortSet_card ..)
    (fun m => size (centred ((fun i => (((((R + m) i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + o)) < 524288 - 196) (fin := inferInstance)
    fun m short i => mem_shortSet ((le_sup (f := fun i => (centred ((fun i => (((((R + m) i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + o) i).natAbs)
      (mem_univ i)).trans_lt short)
  have half : (((2 * (524288 - 196) + 1) * 256 : ℕ) / Fintype.card (ZMod (2 ^ 8 * q)) : ℝ≥0∞) ≤ 1 / 2 := by
    rw [ZMod.card, ENNReal.div_le_iff (by simp [q]) (ENNReal.natCast_ne_top _), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (by norm_num [q] : (2 * (524288 - 196) + 1) * 256 * 2 ≤ 2 ^ 8 * q)
  refine few.trans ((pow_le_pow_left' half _).trans ((pow_le_pow_of_le_one zero_le (by simp) (by norm_num : 30 ≤ 5 * 256)).trans_eq ?_))
  rw [one_div, one_div, ENNReal.inv_pow]
end Graupel.Unlocked
