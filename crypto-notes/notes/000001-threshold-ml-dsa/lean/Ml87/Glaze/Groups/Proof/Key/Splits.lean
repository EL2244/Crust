import Ml87.Glaze.Groups.Proof.Key.Windows
import Ml87.Glaze.Groups.Proof.Key.Numbers
import Mathlib.LinearAlgebra.Lagrange
/-! # Rests, shares and the key split into the hidden part and known vectors -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Classical Finset Polynomial Common
variable {ρ : Row} {U : PieceSet ρ} {S : Finset (Party ρ)} {i : Party ρ} (d : Deal ρ)

/-! ## What a party holds -/
theorem heldBy_heldBy (i : Party ρ) : (d.heldBy i).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy]; congr 1 <;> funext x <;> split_ifs <;> rfl
theorem rest_held (S : Finset (Party ρ)) (i : Party ρ) : (d.heldBy i).rest S i = d.rest S i := by
  refine congrArg (divided · _ _) (sum_congr rfl fun x hx => ?_)
  simp only [Deal.heldBy, if_pos (mem_filter.1 hx).2]
theorem share_held (S : Finset (Party ρ)) (i : Party ρ) : (d.heldBy i).share S i = d.share S i := by
  simp only [Deal.share, Deal.heldBy, if_true]

/-! ## Rests -/
/-- The sets outside `U` that hold `i`, by size and count of signers. -/
theorem card_kind (hi : i ∈ S \ U.1) {z j : ℕ} (j1 : 1 ≤ j) (jz : j ≤ z) :
    #{Z : Finset (Party ρ) | (i ∈ Z ∧ Z ⊆ U.1ᶜ) ∧ #Z = z ∧ #(Z ∩ S) = j} = (#(S \ U.1) - 1).choose (j - 1) * (#(U.1ᶜ \ S)).choose (z - j) := by
  obtain ⟨iS, iU⟩ := mem_sdiff.1 hi
  rw [← card_erase_of_mem hi, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun Z => ((Z ∩ S).erase i, Z \ S)) (fun y => insert i (y.1 ∪ y.2)) (fun Z hZ => ?_) (fun y hy => ?_) (fun Z hZ => ?_) fun y hy => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    obtain ⟨⟨a, b⟩, c, e⟩ := hZ
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨erase_subset_erase _ fun k hk => mem_sdiff.2 ⟨(mem_inter.1 hk).2, mem_compl.1 (b (mem_inter.1 hk).1)⟩, ?_⟩, sdiff_subset_sdiff b subset_rfl, ?_⟩
    · rw [card_erase_of_mem (mem_inter.2 ⟨a, iS⟩), e]
    · have := card_sdiff_add_card_inter Z S; omega
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hy
    obtain ⟨⟨a, b⟩, c, e⟩ := hy
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S ∧ k ∉ U.1 := by simpa using a hk
    have r (k) (hk : k ∈ y.2) : k ∉ U.1 ∧ k ∉ S := by simpa using c hk
    have cut : insert i (y.1 ∪ y.2) ∩ S = insert i y.1 := by ext k; simp only [mem_inter, mem_insert, mem_union]; grind
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, cut]
    refine ⟨⟨mem_insert_self .., fun k hk => ?_⟩, ?_, ?_⟩
    · simp only [mem_insert, mem_union, mem_compl] at hk ⊢; grind
    · rw [card_insert_of_notMem (by simp only [mem_union]; grind), card_union_of_disjoint (disjoint_left.2 fun k a b => (r k b).2 (p k a).2.1)]; omega
    · rw [card_insert_of_notMem fun h => (p i h).1 rfl]; omega
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    ext k; simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff]; grind
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hy
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S ∧ k ∉ U.1 := by simpa using hy.1.1 hk
    have r (k) (hk : k ∈ y.2) : k ∉ U.1 ∧ k ∉ S := by simpa using hy.2.1 hk
    refine Prod.ext (ext fun k => ?_) (ext fun k => ?_) <;> simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff] <;> grind
theorem signers_mem (c : ρ.Class) (hS : ρ.T ≤ #S) : #(S \ U.1) ∈ Icc (#S - ρ.T + 1) ρ.m := by
  have a := le_card_sdiff U.1 S
  have b : #(S \ U.1) ≤ #U.1ᶜ := card_le_card fun k hk => mem_compl.2 (mem_sdiff.1 hk).2
  rw [card_outside ⟨c.sizes.1, c.sizes.2.1⟩] at b
  have := U.2; have := c.sizes.1
  exact mem_Icc.2 ⟨by omega, b⟩
/-- The weights on the inner copies of a rest sum to one over the count of signers outside `U`. -/
theorem sum_weights (c : ρ.Class) (hS : ρ.T ≤ #S) (bal : ρ.Balanced #S) (hi : i ∈ S \ U.1) :
    (#(S \ U.1) : ℤ) * ∑ x : Copy ρ with i ∈ x.window, (if Disjoint x.set U.1 then ρ.weight #S #x.set #(x.set ∩ S) else 0) = ρ.whole := by
  have out := card_outside ⟨c.sizes.1, c.sizes.2.1⟩ U
  have idle : #(U.1ᶜ \ S) = ρ.m - #(S \ U.1) := by
    have := card_sdiff_add_card_inter U.1ᶜ S
    rw [show U.1ᶜ ∩ S = S \ U.1 by ext k; simp [and_comm]] at this; omega
  rw [← bal _ (signers_mem c hS), sum_held c i fun Z => if Disjoint Z U.1 then ρ.weight #S #Z #(Z ∩ S) else 0]
  congr 1
  simp only [smul_ite, smul_zero, ← sum_filter, filter_filter, ← subset_compl_iff_disjoint_right]
  rw [filter_congr (q := fun Z => i ∈ Z ∧ Z ⊆ U.1ᶜ) fun Z _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, out ▸ card_le_card h.2⟩, h.2⟩⟩, sum_sigma',
    ← sum_fiberwise_of_maps_to (t := (Icc 1 ρ.m).sigma (Icc 1 ·)) (g := fun Z => (⟨#Z, #(Z ∩ S)⟩ : Σ _ : ℕ, ℕ)) fun Z hZ => by
      obtain ⟨a, b⟩ := (mem_filter.1 hZ).2
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨card_pos.2 ⟨i, a⟩, out ▸ card_le_card b⟩, card_pos.2 ⟨i, mem_inter.2 ⟨a, (mem_sdiff.1 hi).1⟩⟩, card_le_card inter_subset_left⟩]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨j1, jz⟩ := mem_Icc.1 (mem_sigma.1 hy).2
  rw [sum_congr rfl (g := fun _ => ρ.fold y.1 • ρ.weight #S y.1 y.2) fun Z hZ => by rw [← (mem_filter.1 hZ).2], sum_const, filter_filter]
  simp only [Sigma.ext_iff, heq_eq_eq, card_kind hi j1 jz, idle, nsmul_eq_mul]
  push_cast; ring
theorem folds_pos (c : ρ.Class) : 0 < ρ.folds := Nat.pos_of_ne_zero fun e => by
  obtain ⟨z, -, hz⟩ := Finset.lcm_eq_zero_iff.1 e
  have := c.sizes.2.2.2.1
  unfold Row.fold at hz; split at hz
  exacts [one_ne_zero hz, (Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega))).ne' hz]
theorem divided_add (x y : Pair) (a : ℤ) {b : ℤ} (hb : b ≠ 0) : divided (x + b • y) a b = y + divided x a b := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [divided, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    rw [add_right_comm, Int.add_mul_ediv_left _ _ hb, add_comm]
theorem rest_split (c : ρ.Class) (hS : ρ.T ≤ #S) (bal : ρ.Balanced #S) (hi : i ∈ S \ U.1) :
    d.rest S i = (ρ.D / #(S \ U.1)) • d.hidden U + (seen U d).rest S i := by
  have w := sum_weights c hS bal hi
  obtain ⟨lo, hi'⟩ := mem_Icc.1 (signers_mem (U := U) c hS)
  obtain ⟨e, he⟩ : #(S \ U.1) ∣ ρ.D := Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨le_add_self.trans lo, hi'⟩)
  have t0 : (#(S \ U.1) : ℤ) ≠ 0 := by exact_mod_cast (by omega : #(S \ U.1) ≠ 0)
  have k0 : (2 ^ 29 * ρ.folds : ℤ) ≠ 0 := by have := folds_pos c; positivity
  rw [Row.whole, he] at w
  replace w := mul_left_cancel₀ t0 (w.trans (show _ = _ * (2 ^ 24 * e * ρ.folds : ℤ) by push_cast; ring))
  rw [he, Nat.mul_div_cancel_left _ (by omega), Deal.rest, Deal.rest, ← divided_add _ _ _ k0, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul,
    show (2 ^ 29 * ρ.folds * e : ℤ) = 2 ^ 24 * e * ρ.folds * 32 by ring, ← w, sum_mul, sum_smul, ← sum_add_distrib]
  refine congrArg (divided · _ _) (sum_congr rfl fun x _ => ?_)
  rw [seen]; dsimp only
  split_ifs
  · rw [smul_sub, mul_smul, ← Nat.cast_smul_eq_nsmul ℤ 32, Nat.cast_ofNat, sub_add_cancel]
  · rw [zero_mul, zero_smul, add_zero]

/-! ## Shares -/
instance : Fact (Nat.Prime 1048573) := ⟨by norm_num⟩
theorem xAt_ne (h : ρ.N ≤ 25) (i : Party ρ) : xAt i ≠ 0 := fun e => by
  have := (ZMod.natCast_eq_zero_iff (i.val + 1) 1048573).1 (by push_cast; exact e)
  have := Nat.le_of_dvd (Nat.succ_pos _) this; have := i.2; omega
theorem xAt_inj (h : ρ.N ≤ 25) : Function.Injective (xAt (ρ := ρ)) := fun i j e => by
  have := (ZMod.natCast_eq_natCast_iff' i.val j.val 1048573).1 (add_right_cancel e)
  have := i.2; have := j.2
  exact Fin.ext (by omega)
/-- The Lagrange weight at 0. -/
def lagrange (S : Finset (Party ρ)) (i : Party ρ) : ZMod 1048573 := ∏ j ∈ S.erase i, xAt j * (xAt j - xAt i)⁻¹
theorem interpolate (h : ρ.N ≤ 25) (p : (ZMod 1048573)[X]) (hp : p.natDegree < #S) : ∑ i ∈ S, lagrange S i * p.eval (xAt i) = p.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate (xAt_inj h).injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 hp)), Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_sub, eval_X]
  refine sum_congr rfl fun i _ => (mul_comm ..).trans (congrArg _ (prod_congr rfl fun j _ => ?_))
  rw [zero_sub, ← neg_sub (xAt j), inv_neg, neg_mul_neg, mul_comm]
theorem modp_share (S : Finset (Party ρ)) (i : Party ρ) : modp (d.share S i).1 = (ρ.D * lagrange S i) • d.point i :=
  funext fun k => ZMod.coe_valMinAbs (n := 1048573) (ρ.D * lagrange S i * d.point i k)
/-- The polynomial that is 1 at 0 and zero on `U`, at the point of `i`. -/
def away (U : PieceSet ρ) (i : Party ρ) : ZMod 1048573 := ∏ u ∈ U.1, (xAt u - xAt i) * (xAt u)⁻¹
theorem away_zero (hi : i ∈ U.1) : away U i = 0 := prod_eq_zero hi (by rw [sub_self, zero_mul])
theorem sum_away (c : ρ.Class) (hS : ρ.T ≤ #S) : ∑ i ∈ S \ U.1, lagrange S i * away U i = 1 := by
  have := interpolate (S := S) c.sizes.2.2.1 (∏ u ∈ U.1, (C (xAt u) - X) * C (xAt u)⁻¹) (((natDegree_prod_le ..).trans
    (sum_le_card_nsmul _ _ 1 fun u _ => by compute_degree)).trans_lt (by have := U.2; have := c.sizes.1; simp only [smul_eq_mul]; omega))
  simp only [eval_prod, eval_mul, eval_sub, eval_C, eval_X, sub_zero] at this
  rw [prod_eq_one fun u _ => mul_inv_cancel₀ (xAt_ne c.sizes.2.2.1 u)] at this
  rw [← this]
  exact sum_subset sdiff_subset fun i a b => by rw [away_zero (by simpa [a] using b), mul_zero]
theorem shares_split (c : ρ.Class) (hS : ρ.T ≤ #S) :
    ∑ i ∈ S \ U.1, modp (d.share S i).1 = ρ.D • modp (d.hidden U).1 + ∑ i ∈ S \ U.1, modp ((seen U d).share S i).1 := by
  have e (i) : (seen U d).point i = d.point i - away U i • modp (d.hidden U).1 := rfl
  simp only [modp_share, e, smul_sub, sum_sub_distrib, smul_smul, mul_assoc, ← sum_smul, ← mul_sum, sum_away c hS, mul_one, Nat.cast_smul_eq_nsmul, add_sub_cancel]
/-- In a deal that can occur, the points lie on a polynomial of degree under `T` with the value `s₁` at 0. -/
theorem Dealt.points {d : Deal ρ} (h : Dealt d) : ∃ c : Fin (ρ.T - 1) → Response, ∀ i, d.point i = modp d.secret.1 + ∑ e, xAt i ^ (e.val + 1) • c e := by
  obtain ⟨n, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨ψ, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨c, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨c, fun _ => rfl⟩
theorem shares_sum (c : ρ.Class) (hS : ρ.T ≤ #S) (h : Dealt d) : ∑ i ∈ S, modp (d.share S i).1 = ρ.D • modp d.secret.1 := by
  obtain ⟨f, hf⟩ := h.points
  funext k
  have := interpolate (S := S) c.sizes.2.2.1 (C (modp d.secret.1 k) + ∑ e, C (f e k) * X ^ (e.val + 1)) (Nat.lt_of_le_of_lt (natDegree_add_le_of_degree_le
    (by simp) (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_X_pow_le ..).trans (Nat.succ_le_of_lt e.2))) (by have := c.sizes.1; omega))
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, add_zero] at this
  rw [Pi.smul_apply, ← this, nsmul_eq_mul, mul_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [modp_share, hf, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_assoc, mul_comm (f _ k)]

/-! ## The key -/
theorem part_seen (i : Party ρ) : (seen U d).part i = if i ∈ U.1 then d.part i else 0 := by
  have own : (Copy.own i).set = {i} := rfl
  simp only [Deal.part, seen, own, disjoint_singleton_left]
  split_ifs with h
  · rfl
  · have b : (32 * ρ.m : ℤ) ≠ 0 := by have : 0 < ρ.m := Nat.succ_pos _; positivity
    have := divided_add (d.copy (.own i) + d.noise i) (-d.part i) (16 * ρ.m) b
    rw [← Deal.part, neg_add_cancel] at this
    rw [← this, ← Deal.part, ← Nat.cast_smul_eq_nsmul ℤ (32 * ρ.m)]
    congr 1; push_cast; module
theorem secret_split : d.secret = d.hidden U + (seen U d).secret := by
  simp only [Deal.secret, Deal.hidden, part_seen, ← sum_filter]
  rw [add_comm, sum_filter_add_sum_filter_not]
theorem held_seen (hi : i ∈ U.1) : (seen U d).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy, seen]
  congr 1 <;> funext x <;> refine ite_congr rfl (fun a => ?_) fun _ => rfl
  · exact if_neg fun b => disjoint_left.1 b (window_subset x a) hi
  · exact if_pos (a ▸ hi)
  · exact (congrArg (d.point x - · • _) (away_zero (a ▸ hi))).trans (by simp)
theorem scale_prime (c : ρ.Class) : ρ.D.Coprime 1048573 :=
  (by decide +kernel : ∀ m ≤ 9, ((Icc 1 m).lcm id).Coprime 1048573) _ c.sizes.2.2.2.2.2

theorem splits : Splits := fun ρ c U S d hS =>
  ⟨fun bal i hi => by rw [rest_held, rest_held, rest_split d c hS bal hi], shares_split d c hS, secret_split d, fun _ => held_seen d,
    fun h => by simp only [share_held, shares_sum d c hS h], scale_prime c⟩

end Glaze.Game.Joined.Groups
