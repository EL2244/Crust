import Ml87.Glaze.Groups.Proof.Check.Listing
import Ml87.Glaze.Common.Tools.GaussMass
-- A copy of `Ml87.Glaze.Joined.Proof.Check.Met` for keys on small groups.
/-! # A deal that passes all tests of the specification -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
open Centred (waves_cancel wave_zero)
variable {L : Line} {ρ : Row}

/-- A rest with one entry in each part. -/
def spike (a b : ℤ) : Pair := (Pi.single 0 a, Pi.single 0 b)
theorem poly_spike (a b : ℤ) (j : Fin 15) : polyOf (spike a b) j = Pi.single 0 (if j = 0 then a else if j = 7 then b else 0) := by
  funext k
  have := j.2
  simp only [polyOf, spike, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero]
  split_ifs <;> first | rfl | (exfalso; simp at *; omega)
theorem square_single (v : ℤ) : polyMul (Pi.single 0 v) (conjugate (Pi.single 0 v)) = (Pi.single 0 (v ^ 2) : Fin 256 → ℤ) := by
  rw [show conjugate (Pi.single 0 v) = Pi.single 0 v from funext fun k => by by_cases h : k = 0 <;> simp [conjugate, h]]
  exact funext fun t => by simp [polyMul, Pi.single_apply, sq]
/-- Step 1 on such a rest, and the one target of step 3. -/
def level (L : Line) (a b : ℤ) : ℤ :=
  (a ^ 2 * ((L.reduced 0).2 * 2 ^ 64)).tdiv ((L.reduced 0).1 * L.D ^ 2) + (b ^ 2 * ((L.reduced 1).2 * 2 ^ 64)).tdiv ((L.reduced 1).1 * L.D ^ 2)
def aim (L : Line) (g : ℤ) : ℤ := L.follow.scale / 2 ^ 20 * (max ((g * L.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
theorem gamma_spike (a b : ℤ) : L.gamma (spike a b) = Pi.single 0 (level L a b) := by
  funext t
  simp only [gamma, poly_spike, square_single, sum_filter, Fin.sum_univ_three]
  by_cases h : t = 0
  · subst h; simp [Fin.sum_univ_succ, Row.sort, level]
  · have : Fin.castLE (show 128 ≤ 256 by norm_num) t ≠ 0 := fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
    simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]
theorem spike_passes {a b : ℤ} (r : 0 ≤ room L (Pi.single 0 (level L a b))) (c0 : 0 ≤ aim L (level L a b) ∧ aim L (level L a b) ≤ 2 ^ 46)
    (fit : 60 * (aim L (level L a b) / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2) : (L.keyCheck (spike a b)).isSome := by
  rw [check_eq, gamma_spike]
  generalize level L a b = g at *
  have tg (z) : target L (Pi.single 0 g) z = aim L g := by
    rw [target, show atRoot (Pi.single 0 g) z = 2 ^ 48 * g by
      rw [atRoot, sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2, zero_mul]]; simp, Int.mul_ediv_cancel_left _ (by norm_num), aim]
  have z0 : ∑ t : Fin 128 with t ≠ 0, (Pi.single 0 g : Fin 128 → ℤ) t ^ 2 = 0 := sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2]; rfl
  generalize aim L g = c at tg c0 fit
  generalize (Pi.single 0 g : Fin 128 → ℤ) = G at *
  have ct {t} (z : t ≠ 0) : clipped L G t = 0 := by
    have a := waves_cancel z
    have b : |c * ∑ z, cosine t z| ≤ 2 ^ 46 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [clipped, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : clipped L G 0 = (128 * (c * 2 ^ 48) + 2 ^ 86) / 2 ^ 87 := by simp [clipped, tg, wave_zero]
  have ar (z) : atRoot (clipped L G) z = 2 ^ 48 * clipped L G 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by rw [ct (mem_filter.1 ht).2, zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ kappa L.toRow L.follow.scale G 0 ∧ kappa L.toRow L.follow.scale G 0 ≤ c / 2 ^ 32 + 2 := by
    simp only [kappa_eq, if_true, ar, tg, inf'_const, cz]; omega
  have kg : selfAdjoint (kappa L.toRow L.follow.scale G) = Pi.single 0 (kappa L.toRow L.follow.scale G 0) := funext fun i => by
    have z {t} (z : t ≠ 0) : kappa L.toRow L.follow.scale G t = 0 := by rw [kappa_eq, if_neg z, ct z]
    by_cases e : i = 0
    · subst e; rfl
    · have e' : i.val ≠ 0 := fun e' => e (Fin.ext e')
      rw [Pi.single_eq_of_ne e, selfAdjoint]
      split_ifs
      exacts [z fun h => e' (congrArg Fin.val h), rfl, neg_eq_zero.2 (z fun h => by have : 256 - i.val = 0 := congrArg Fin.val h; omega)]
  rw [kg, if_pos]
  · rfl
  generalize kappa L.toRow L.follow.scale G 0 = k at k0
  have kk := pow_le_pow_left₀ k0.1 k0.2 2
  have one (v : ℤ) : ∑ t : Fin 256, (Pi.single 0 v : Fin 256 → ℤ) t ^ 2 = v ^ 2 := by simp [Pi.single_apply]
  have two : polyMul (Pi.single 0 k) (Pi.single 0 k) = (Pi.single 0 (k ^ 2) : Fin 256 → ℤ) := funext fun t => by
    simp [polyMul, Pi.single_apply, sq]
  refine ⟨⟨r, by rw [z0]; simpa using r⟩, by rw [abs_le]; omega, ?_⟩
  rw [K3, two, one, one, sub_self, mul_zero]
  exact ⟨by omega, sq_nonneg _⟩

/-- The entry of a copy on each part, by the class and the size of its set. -/
def sizes (ρ : Row) (z : ℕ) : ℤ × ℤ := (List.lookup z ((List.lookup (ρ.T, ρ.N, ρ.h, ⌊1000 * ρ.width.1⌋) [
  ((7, 10, 2, 700), [(1, 6321, 4353)]), ((17, 25, 3, 700), [(1, 10484, 7205), (9, 5818, 3998)]),
  ((17, 25, 4, 700), [(1, 10046, 6904), (5, 51109, 35129), (9, -46001, -31618)]), ((17, 25, 5, 700), [(1, 18218, 12521)]), ((13, 19, 2, 700), [(1, 14121, 9704)]),
  ((13, 19, 3, 700), [(1, 9434, 6484), (7, 2922, 2008)]), ((7, 10, 3, 700), [(1, 6775, 4636)]), ((17, 25, 4, 1000), [(1, 27408, 19427)])]).getD [])).getD 0
/-- The entry of a rest in a set of `t` signers, for the entries `v` of the copies. -/
def left (ρ : Row) (t : ℕ) (v : ℕ → ℤ) : ℤ := (∑ z ∈ Icc 1 ρ.m, ∑ j ∈ Icc 1 z, (t - 1).choose (j - 1) * (ρ.N - t).choose (z - j) * (ρ.fold z * (ρ.weight t z j * v z)) + 2 ^ 28 * ρ.folds) / (2 ^ 29 * ρ.folds)
def entries (ρ : Row) (x : Copy ρ) : Pair := spike (sizes ρ #x.set).1 (sizes ρ #x.set).2
/-- The key is zero, and the polynomial is `x^(T - 1)` in each place. -/
def witness (ρ : Row) : Deal ρ := ⟨entries ρ, fun i => -entries ρ (.own i), fun i _ => xAt i ^ (ρ.T - 1)⟩
theorem numbers : ∀ L ∈ lines, let a := left L.toRow L.T' fun z => (sizes L.toRow z).1; let b := left L.toRow L.T' fun z => (sizes L.toRow z).2; let g := level L a b
    0 ≤ 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * g ∧ (0 ≤ aim L g ∧ aim L g ≤ 2 ^ 46) ∧ 60 * (aim L g / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2 ∧
    (256 * 7 * (⌊1000 * L.width.1⌋ * L.D) ^ 2 * L.floor / 10 ^ 9 / 2 ≤ a ^ 2 ∧ 256 * 8 * (⌊1000 * L.width.2⌋ * L.D) ^ 2 * L.floor / 10 ^ 9 / 2 ≤ b ^ 2) ∧ 2 ≤ L.T := by decide +kernel
/-- The sets that hold `i`, by size and count of signers. -/
theorem card_sets {S : Finset (Party ρ)} {i} (iS : i ∈ S) {z j : ℕ} (j1 : 1 ≤ j) (jz : j ≤ z) :
    #{Z : Finset (Party ρ) | i ∈ Z ∧ #Z = z ∧ #(Z ∩ S) = j} = (#S - 1).choose (j - 1) * (ρ.N - #S).choose (z - j) := by
  rw [← card_erase_of_mem iS, show ρ.N - #S = #Sᶜ by rw [card_compl, Fintype.card_fin], ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun Z => ((Z ∩ S).erase i, Z \ S)) (fun y => insert i (y.1 ∪ y.2)) (fun Z hZ => ?_) (fun y hy => ?_) (fun Z hZ => ?_) fun y hy => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    obtain ⟨a, c, e⟩ := hZ
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨erase_subset_erase _ inter_subset_right, ?_⟩, fun k hk => mem_compl.2 (mem_sdiff.1 hk).2, ?_⟩
    · rw [card_erase_of_mem (mem_inter.2 ⟨a, iS⟩), e]
    · have := card_sdiff_add_card_inter Z S; omega
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hy
    obtain ⟨⟨a, b⟩, c, e⟩ := hy
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S := by simpa using a hk
    have r (k) (hk : k ∈ y.2) : k ∉ S := by simpa using c hk
    have cut : insert i (y.1 ∪ y.2) ∩ S = insert i y.1 := by ext k; simp only [mem_inter, mem_insert, mem_union]; grind
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, cut]
    refine ⟨mem_insert_self .., ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp only [mem_union]; grind), card_union_of_disjoint (disjoint_left.2 fun k a b => r k b (p k a).2)]; omega
    · rw [card_insert_of_notMem fun h => (p i h).1 rfl]; omega
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    ext k; simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff]; grind
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hy
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S := by simpa using hy.1.1 hk
    have r (k) (hk : k ∈ y.2) : k ∉ S := by simpa using hy.2.1 hk
    refine Prod.ext (ext fun k => ?_) (ext fun k => ?_) <;> simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff] <;> grind
theorem sum_sets (c : ρ.Class) {S : Finset (Party ρ)} {i} (iS : i ∈ S) (v : ℕ → ℤ) : ∑ x : Copy ρ with i ∈ x.window, ρ.weight #S #x.set #(x.set ∩ S) * v #x.set =
    ∑ z ∈ Icc 1 ρ.m, ∑ j ∈ Icc 1 z, (#S - 1).choose (j - 1) * (ρ.N - #S).choose (z - j) * (ρ.fold z * (ρ.weight #S z j * v z)) := by
  rw [Groups.sum_held c i fun Z => ρ.weight #S #Z #(Z ∩ S) * v #Z, sum_sigma',
    ← sum_fiberwise_of_maps_to (t := (Icc 1 ρ.m).sigma (Icc 1 ·)) (g := fun Z => (⟨#Z, #(Z ∩ S)⟩ : Σ _ : ℕ, ℕ)) fun Z hZ => by
      obtain ⟨a, b⟩ := (mem_filter.1 hZ).2
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨card_pos.2 ⟨i, a⟩, b⟩, card_pos.2 ⟨i, mem_inter.2 ⟨a, iS⟩⟩, card_le_card inter_subset_left⟩]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨z1, zm⟩ := mem_Icc.1 (mem_sigma.1 hy).1
  obtain ⟨j1, jz⟩ := mem_Icc.1 (mem_sigma.1 hy).2
  rw [sum_congr rfl (g := fun _ => ρ.fold y.1 • (ρ.weight #S y.1 y.2 * v y.1)) fun Z hZ => by rw [← (mem_filter.1 hZ).2], sum_const, filter_filter,
    filter_congr (q := fun Z => i ∈ Z ∧ #Z = y.1 ∧ #(Z ∩ S) = y.2) fun Z _ => by
      simp only [Sigma.ext_iff, heq_eq_eq]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1 ▸ zm⟩, h.2⟩⟩, card_sets iS j1 jz]
  simp only [nsmul_eq_mul]; push_cast; ring
theorem rest_witness (c : ρ.Class) {S : Finset (Party ρ)} {i} (h : i ∈ S) :
    ((witness ρ).heldBy i).rest S i = spike (left ρ #S fun z => (sizes ρ z).1) (left ρ #S fun z => (sizes ρ z).2) := by
  rw [Groups.rest_held, Deal.rest, left, left, ← sum_sets c h, ← sum_sets c h]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;>
    simp only [divided, witness, entries, spike, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
      Pi.single_eq_of_ne, ne_eq, not_false_eq_true, mul_zero, sum_const_zero, half_zero c]
theorem witness_secret : (witness ρ).secret = 0 := secret_zero fun _ => add_neg_cancel _
theorem witness_mem (c : ρ.Class) (T : 2 ≤ ρ.T) : witness ρ ∈ (deal ρ).support := by
  have := dealt c (entries ρ) (fun i => -entries ρ (.own i)) (Pi.single ⟨ρ.T - 2, by omega⟩ 1)
  rwa [secret_zero fun _ => add_neg_cancel _, show (fun i : Party ρ => modp (0 : Pair).1 + ∑ e : Fin (ρ.T - 1), xAt i ^ (e.val + 1) • (Pi.single ⟨ρ.T - 2, by omega⟩ 1 : Fin (ρ.T - 1) → Response) e) =
    fun i _ => xAt i ^ (ρ.T - 1) from funext fun i => funext fun k => by
      rw [sum_eq_single ⟨ρ.T - 2, by omega⟩ (fun e _ ne => by rw [Pi.single_eq_of_ne ne, smul_zero]) (by simp)]
      simp [modp, show ρ.T - 2 + 1 = ρ.T - 1 by omega]] at this
open Polynomial in
/-- The first `T - 1` values of `x^(T - 1)` do not give zero at 0. -/
theorem first_ne (c : ρ.Class) (T : 2 ≤ ρ.T) : ∑ i ∈ ({i | i.val < ρ.T - 1} : Finset (Party ρ)), Groups.lagrange {i | i.val < ρ.T - 1} i * xAt i ^ (ρ.T - 1) ≠ 0 := by
  set F : Finset (Party ρ) := {i | i.val < ρ.T - 1}
  have n : #F = ρ.T - 1 := by
    have := c.sizes.2.1
    rw [← Fin.card_filter_val_lt.trans (min_eq_right (show ρ.T - 1 ≤ ρ.N by omega))]
  have q : (∏ j ∈ F, (X - C (xAt j))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have dq : (∏ j ∈ F, (X - C (xAt j))).natDegree = ρ.T - 1 := by rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp [n]
  have d : (X ^ (ρ.T - 1) - ∏ j ∈ F, (X - C (xAt j))).natDegree < #F := by
    by_cases z : X ^ (ρ.T - 1) - ∏ j ∈ F, (X - C (xAt j)) = 0
    · rw [z, natDegree_zero]; omega
    · rw [n, natDegree_lt_iff_degree_lt z]
      exact (degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree q.ne_zero, dq]) (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, q.leadingCoeff])).trans_eq (degree_X_pow _)
  have := Groups.interpolate c.sizes.2.2.1 _ d
  simp only [eval_sub, eval_pow, eval_X, eval_prod, eval_C, zero_pow (show ρ.T - 1 ≠ 0 by omega), zero_sub] at this
  rw [sum_congr rfl fun i hi => by rw [prod_eq_zero hi (sub_self _), sub_zero]] at this
  rw [this]
  exact neg_ne_zero.2 (prod_ne_zero_iff.2 fun j _ => neg_ne_zero.2 (Groups.xAt_ne c.sizes.2.2.1 j))
theorem testsMet : TestsMet := by
  intro ρ h L c heavy
  have k := Groups.keys_class h
  have n (r) := numbers _ (lineAt_mem h c r)
  have T : 2 ≤ ρ.T := (n 0).2.2.2.2
  have long {S : Finset (Party ρ)} {r i} (s : #S = (lineAt ρ r).T') (m : i ∈ S) :
      ((lineAt ρ r).keyCheck (((witness ρ).heldBy i).rest S i)).isSome ∧ (lineAt ρ r).Long (((witness ρ).heldBy i).rest S i) := by
    rw [rest_witness k m, s]
    exact ⟨spike_passes (n r).1 (n r).2.1 (n r).2.2.1, by
      simp only [Line.Long, spike, Pi.single_apply, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true]; exact (n r).2.2.2.1⟩
  refine ⟨_, sound_of h c (mul_inv_cancel₀ (chance_pos (witness_mem k T) ⟨fun S r s _ i m => (long s m).1, fun S r s _ i m => (long s m).2, fun j => ⟨fun i => ⟨0, ?_⟩, 0, ?_⟩⟩).ne')⟩
  · exact pow_ne_zero _ (Groups.xAt_ne k.sizes.2.2.1 i)
  · have D : (ρ.D : ZMod 1048573) ≠ 0 := ((ZMod.isUnit_iff_coprime ..).2 (Groups.scale_prime k)).ne_zero
    simp only [Groups.modp_share, witness_secret, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    simpa [modp, D, witness] using first_ne k T

end Glaze.Game.Joined.Check
