import SigningProofs.LaneStages
import SigningProofs.RoundErrors
import SigningProofs.FieldFacts
/-! The lane: weights, the integers E, lane_check_modq, the identity negacyclic_fold, check_iff_mod_l, coins. -/
namespace EitherOrderSigning.RingIntegerLemmas
open Finset OneMessageSigner RoundingExtraction DecisionTreeGames Round Polynomial
theorem weightsM {Z U : ℤ} (z : 2 ^ 18 ≤ Z ∧ Z < 2 ^ 19) (u : 2 ^ 18 < U ∧ U < 2 * 261888) :
    Reach (bin 19 ++ [2 * Z - 2 ^ 19 + 1]) 0 (2 * Z) ∧ Reach (bin 19 ++ [2 * U - 2 ^ 19]) 0 (2 * U - 1) ∧ Reach (bin 1 ++ [-1]) (-1) 1 := by
  refine ⟨?_, ?_, (bin_reach 1).snoc _ (by decide)⟩
  · convert (bin_reach 19).snoc (2 * Z - 2 ^ 19 + 1) (by rw [abs_le]; omega) using 1 <;> omega
  · convert (bin_reach 19).snoc (2 * U - 2 ^ 19) (by rw [abs_le]; omega) using 1 <;> omega
/-- E_k[i] over the integers; a = A centred -/
def Ez (a : Fin 8 → Fin 7 → N → ℤ) (z : Vec 7 ℤ) (c : N → ℤ) (t w u : Vec 8 ℤ) : Vec 8 ℤ := fun p =>
  ∑ j, nmul (a p.1 j) (fun i => z (j, i)) p.2 - 8192 * nmul c (fun i => t (p.1, i)) p.2 - 523776 * w p - u p
/-- no wrap: |E| ≤ 2^51 for ALL bits, by the load test -/
theorem E_bound {a z c t w u} {Z n : ℤ} (hz : Le z Z) (ha : ∀ k, ∑ j, ∑ i, |a k j i| ≤ n) (hc : ∀ i, |c i| ≤ 1) (ht : In 0 1023 t)
    (hw : In 0 15 w) (hu : Le u (2 ^ 19)) (load : Z * n + 2 ^ 32 < 2 ^ 51) : Le (Ez a z c t w u) (2 ^ 51) := fun p => by
  have z0 : 0 ≤ Z := (abs_nonneg _).trans (hz (0, 0))
  have h1 : |∑ j, nmul (a p.1 j) (fun i => z (j, i)) p.2| ≤ Z * n := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    nmul_bound _ _ _ Z z0 le_rfl (fun _ => hz _) _).trans (by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (ha _) z0))
  have h2 := nmul_bound c (fun i => t (p.1, i)) 256 1023 (by norm_num) ((sum_le_card_nsmul _ _ 1 fun i _ => hc i).trans_eq (by simp))
    (fun i => by have := ht (p.1, i); rw [abs_le]; omega) p.2
  have := hw p; have := hu p
  simp only [Ez, abs_le] at *; omega
/-- E = 0 mod q is R's ring equation -/
theorem E_R (a z u) (c : OneMessageSigner.Ch) (t1 : Vec 8 (Fin 1024)) (w : Vec 8 (Fin 16)) :
    (∀ p, (8380417 : ℤ) ∣ Ez a z c.1 (fun p => (t1 p).val) (fun p => (w p).val) u p) ↔
    key (fun k j i => (a k j i : Fq)) (z, -u) - cq c (scale 8192 t1) = scale 523776 w := by
  rw [_root_.funext_iff]
  refine forall_congr' fun p => ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8380417).symm.trans ?_).trans sub_eq_zero
  have : cq c (scale 8192 t1) p = 8192 * (nmul c.1 (fun i => ((t1 (p.1, i)).val : ℤ)) p.2 : ℤ) := by
    simp only [cq, scale, mq, nm_cast, nm, mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [Pi.sub_apply, this]
  simp only [Ez, key, Av, Pi.add_apply, scale, mq, ← nm_cast, Pi.neg_apply]
  exact Eq.congr_left (by push_cast; ring)

abbrev Wd := Fin 16 → Fin 256
def int8 (x : Fin 256) : ℤ := if x.val < 128 then x.val else x.val - 256
/-- a coin word as a polynomial of signed bytes -/
noncomputable def bp (c : Wd) : ℤ[X] := ∑ t, monomial t.val (int8 (c t))
theorem bp_coeff (c) (t : Fin 16) : (bp c).coeff t = int8 (c t) := by simp [bp, coeff_monomial, Fin.val_inj]
theorem bp_deg (c) : (bp c).natDegree ≤ 15 := natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_monomial_le _).trans (by omega)
theorem bp_inj : Function.Injective fun c => (bp c).map (Int.castRingHom Fq) := fun c c' e => funext fun t => by
  have := congrArg (·.coeff t) e
  simp only [coeff_map, bp_coeff, eq_intCast] at this
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 this
  ext; unfold int8 at this; push_cast at this; split_ifs at this <;> omega
def Bd (p : ℤ[X]) (d : ℕ) (B : ℤ) : Prop := p.natDegree ≤ d ∧ ∀ k, |p.coeff k| ≤ B
theorem int8_le (x) : |int8 x| ≤ 128 := by unfold int8; rw [abs_le]; split <;> omega
theorem Bd.sum {ι} [Fintype ι] {p : ι → ℤ[X]} {d B} (h : ∀ i, Bd (p i) d B) : Bd (∑ i, p i) d (Fintype.card ι * B) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (h i).1, fun k => by
    rw [finset_sum_coeff]; exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => (h i).2 k).trans_eq (by simp))⟩
theorem Bd.mul {p d B} (c) (h : Bd p d B) : Bd (bp c * p) (15 + d) (16 * (128 * B)) := by
  have b0 : 0 ≤ B := (abs_nonneg _).trans (h.2 0)
  rw [bp, sum_mul]
  refine Bd.sum (ι := Fin 16) fun t => ⟨natDegree_mul_le.trans (add_le_add ((natDegree_monomial_le _).trans (by omega)) h.1), fun k => ?_⟩
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
  exact mul_le_mul (int8_le _) (by split; exact h.2 _; simpa using b0) (abs_nonneg _) (by norm_num)
theorem Bd.one (c) {e B : ℤ} (h : |e| ≤ B) : Bd (bp c * Polynomial.C e) 15 (128 * B) :=
  ⟨(natDegree_mul_C_le ..).trans (bp_deg c), fun k => by
    rw [coeff_mul_C, abs_mul]
    refine mul_le_mul ?_ h (abs_nonneg _) (by norm_num)
    by_cases l : k < 16
    · exact (bp_coeff c ⟨k, l⟩).symm ▸ int8_le _
    · rw [coeff_eq_zero_of_natDegree_lt (by have := bp_deg c; omega)]; norm_num⟩
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
noncomputable def Ph (E : I → J → K → L → ℤ) (a : I → Wd) (b : J → Wd) (c : K → Wd) (e : L → Wd) : ℤ[X] :=
  ∑ l, bp (e l) * ∑ k, bp (c k) * ∑ j, bp (b j) * ∑ i, bp (a i) * Polynomial.C (E i j k l)
omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] in
theorem Ph_bd {E : I → J → K → L → ℤ} (hE : ∀ i j k l, |E i j k l| ≤ 2 ^ 51)
    (n : Fintype.card I * Fintype.card J * Fintype.card K * Fintype.card L ≤ 2 ^ 26) (a b c e) : Bd (Ph E a b c e) 60 (2 ^ 117) :=
  (Bd.sum fun l => Bd.mul (e l) (Bd.sum fun k => Bd.mul (c k) (Bd.sum fun j => Bd.mul (b j) (Bd.sum fun i => Bd.one (a i) (hE i j k l))))).imp_right
    fun h k => (h k).trans (by zify at n; linarith)
abbrev Fl := ZMod (2 ^ 127 - 1)
instance : Fact (Nat.Prime (2 ^ 127 - 1)) := ⟨BinaryFields.l_prime⟩
def rdl (c : Fin (2 ^ 128)) : Fl := (c.val % 2 ^ 127 : ℕ)
theorem hit_rdl (d) : Hit rdl d ((d + 1) / 2 ^ 127) := by
  have := hit_l (2 ^ 127 - 2) d
  rw [show ((2 ^ 127 - 2 : ℕ) : ℝ) + 2 = 2 ^ 127 by norm_num] at this; exact this
/-- lane_check_modq: a polynomial that q does not divide differs from q V' in F_l[X] -/
theorem lane_check_modq {p v : ℤ[X]} (hp : Bd p 60 (2 ^ 117)) (hv : Bd v 60 (2 ^ 100)) (nq : p.map (Int.castRingHom Fq) ≠ 0) :
    Pr (fun x => p.eval₂ (Int.castRingHom Fl) (rdl x) = 8380417 * v.eval₂ (Int.castRingHom Fl) (rdl x)) ≤ 61 / 2 ^ 127 := by
  obtain ⟨i, ni⟩ : ∃ i, ¬ (8380417 : ℤ) ∣ p.coeff i := not_forall.1 fun h => nq (Polynomial.ext fun i => by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8380417).2 (h i))
  have := root_map (Int.castRingHom Fl) (hit_rdl 60) (p := p) (q := Polynomial.C 8380417 * v) (i := i) (fun e => ni (by
    rw [coeff_C_mul] at e
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 ^ 127 - 1)).1 (by simpa only [eq_intCast] using e)
    have := abs_le.1 (hp.2 i); have := abs_le.1 (hv.2 i)
    have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; push_cast; omega); omega)) hp.1 ((natDegree_C_mul_le ..).trans hv.1)
  simp only [eval₂_mul, eval₂_C] at this; norm_num at this ⊢; exact this
section
variable {R : Type} [CommRing R]
/-- negacyclic_fold: Y^m Y^d = -Y^(m + d - 256) past 255 -/
theorem negacyclic_fold (a : R) (W c t : N → R) : ∑ i, W i * (-a * nm c t i) =
    ∑ m, ∑ d, (if m.val + d.val < 256 then -a * W (m + d) else a * W (m + d)) * (t m * c d) := by
  simp only [nm, mul_sum]; rw [sum_comm, sum_comm (f := fun m d : N => _ * (t m * c d))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  refine sum_congr rfl fun m _ => ?_
  have := m.val_lt; have := d.val_lt
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sg, ZMod.val_add]
  split_ifs <;> first | omega | (push_cast; ring)
end
theorem bits_sum (n y : ℕ) : ∑ k ∈ range n, (y.testBit k).toInt * (2 ^ k : ℕ) = (y % 2 ^ n : ℕ) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ n) with p | p <;> simp [p]
omit [DecidableEq I] [DecidableEq J] in
/-- check_iff_mod_l: the true B* pass the check iff the claim holds mod l -/
theorem check_iff_mod_l {K' : Type} [CommRing K'] [CharP K' 2] (g : K'ˣ) {l} (ord : orderOf g = l) (ka : I → ℤ) (b : J → I → Bool) (y : J → ℕ)
    (hy : ∀ j, y j < 2 ^ 127) (v : ℤ) : let G j := ∏ i, leaf g (ka i) (b j i)
    ∏ k ∈ range 127, (∏ j, (1 + (((y j).testBit k).toNat : K') * (G j + 1))) ^ 2 ^ k = (g ^ v : K'ˣ) ↔
    ∑ j, y j * ∑ i, ka i * (b j i).toInt ≡ v [ZMOD l] := by
  have pz : ∀ (n) (f : ℕ → ℤ), ∏ k ∈ range n, ((g ^ f k : K'ˣ) : K') = (g ^ ∑ k ∈ range n, f k : K'ˣ) := fun n f => by
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, sum_range_succ, ih, zpow_add, Units.val_mul]
  intro G
  simp only [G, leaf_prod, ← leaf.eq_1, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, pz, Units.val_inj, zpow_eq_zpow_iff_modEq, ord,
    sum_mul (s := (univ : Finset J))]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, bits_sum, Nat.mod_eq_of_lt (hy _)]
  simp only [mul_comm]
section
variable (f : (ZMod 2)[X]) (m : f.Monic) [CharP (AdjoinRoot f) 2]
include m
theorem ev_inj {d a b : ℕ} (dg : f.natDegree = d) (l : d ≤ 130) (h : a ^^^ b < 2 ^ d)
    (e : BinaryFields.ev (AdjoinRoot.root f) a = BinaryFields.ev (AdjoinRoot.root f) b) : a = b := by
  subst dg
  have z : BinaryFields.ev (AdjoinRoot.root f) (a ^^^ b) = 0 := by rw [BinaryFields.ev_xor, e, CharTwo.add_self_eq_zero]
  have hi : ∀ i, f.natDegree ≤ i → (a ^^^ b).testBit i = false := fun i q =>
    Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos q))
  rw [BinaryFields.ev, ← sum_subset (range_subset_range.2 l) fun i _ q => by rw [hi i (by simpa using q)]; rfl, ← Fin.sum_univ_eq_sum_range
    fun i => if (a ^^^ b).testBit i then AdjoinRoot.root f ^ i else 0] at z
  have := BinaryFields.pack f m (fun t => if (a ^^^ b).testBit t then 1 else 0) (by simpa only [ite_smul, one_smul, zero_smul] using z)
  refine Nat.xor_eq_zero_iff.1 (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases q : i < f.natDegree
  · simpa [-Nat.testBit_xor] using this ⟨i, q⟩
  · rw [hi i (by omega), Nat.zero_testBit]
/-- coins in K: d roots err d / 2^128 -/
theorem hit_K (dg : f.natDegree = 128) (d) : Hit (fun c : Fin (2 ^ 128) => BinaryFields.ev (AdjoinRoot.root f) c) d (d / 2 ^ 128) := by
  have := hit_inj (φ := fun c : Fin (2 ^ 128) => BinaryFields.ev (AdjoinRoot.root f) c)
    (fun a b e => Fin.ext (ev_inj f m dg (by omega) (Nat.xor_lt_two_pow a.2 b.2) e)) d
  rwa [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
/-- coins in K' (a word read mod P'): d roots err d / 2^127 -/
theorem hit_K' (dg : f.natDegree = 127) (d) : Hit (fun c : Fin (2 ^ 128) => BinaryFields.ev (AdjoinRoot.root f) c) d (d / 2 ^ 127) := by
  have := hit_of (φ := fun c : Fin (2 ^ 128) => BinaryFields.ev (AdjoinRoot.root f) c) (fun c => (c.val / 2 ^ 127, BinaryFields.ev (AdjoinRoot.root f) c))
    (range 2 ×ˢ ·) (fun a b e => Fin.ext (ev_inj f m dg (by omega) (by
      rw [← Nat.div_eq_zero_iff_lt (by positivity), Nat.xor_div_two_pow, (Prod.mk.inj e).1, Nat.xor_self]) (Prod.mk.inj e).2))
    (fun S c q => mem_product.2 ⟨mem_range.2 (by omega), q⟩) (d := d) (n := 2 * d) fun S h => by rw [card_product, card_range]; omega
  rwa [Fintype.card_fin, show ((2 * d : ℕ) : ℝ) / (2 ^ 128 : ℕ) = d / 2 ^ 127 by push_cast; ring] at this
end
end EitherOrderSigning.RingIntegerLemmas
#print axioms EitherOrderSigning.RingIntegerLemmas.hit_rdl
#print axioms EitherOrderSigning.RingIntegerLemmas.hit_K
#print axioms EitherOrderSigning.RingIntegerLemmas.hit_K'
#print axioms EitherOrderSigning.RingIntegerLemmas.weightsM
#print axioms EitherOrderSigning.RingIntegerLemmas.E_bound
#print axioms EitherOrderSigning.RingIntegerLemmas.E_R
#print axioms EitherOrderSigning.RingIntegerLemmas.negacyclic_fold
#print axioms EitherOrderSigning.RingIntegerLemmas.check_iff_mod_l
