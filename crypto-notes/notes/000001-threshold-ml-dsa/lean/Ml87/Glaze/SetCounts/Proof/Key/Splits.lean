import Ml87.Glaze.SetCounts.Proof.Key.Windows
import Mathlib.LinearAlgebra.Lagrange
-- A copy of `Glaze.SetCounts.Proof.Key.Splits` at the constants of ML-DSA-87.
/-! # Rests, shares and the key split into the hidden part and known vectors -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Classical Finset Polynomial Common Key
variable {n r : ℕ} [Fact r.Prime] {κ : Key n} {U S : Finset κ.Party} {i : κ.Party} (d : Deal κ r)

theorem rest_held (γ) (S : Finset κ.Party) (i : κ.Party) : (d.heldBy i).rest γ S i = d.rest γ S i := by
  funext k
  refine congrArg (fun x : ℚ => ⌊κ.D * x + 1 / 2⌋) (sum_congr rfl fun x hx => ?_)
  simp only [Deal.heldBy, if_pos (mem_filter.1 hx).2]
theorem share_held (S : Finset κ.Party) (i : κ.Party) : (d.heldBy i).share S i = d.share S i := by
  simp only [Deal.share, Deal.heldBy, if_true]

/-! ## Rests -/
/-- The sets outside `U` that hold `i`, by size and count of signers. -/
theorem card_kind (hi : i ∈ S \ U) {z j : ℕ} (j1 : 1 ≤ j) (jz : j ≤ z) :
    #{Z : Finset κ.Party | (i ∈ Z ∧ Z ⊆ Uᶜ) ∧ #Z = z ∧ #(Z ∩ S) = j} = (#(S \ U) - 1).choose (j - 1) * (#(Uᶜ \ S)).choose (z - j) := by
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
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S ∧ k ∉ U := by simpa using a hk
    have r (k) (hk : k ∈ y.2) : k ∉ U ∧ k ∉ S := by simpa using c hk
    have cut : insert i (y.1 ∪ y.2) ∩ S = insert i y.1 := by ext k; simp only [mem_inter, mem_insert, mem_union]; grind
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, cut]
    refine ⟨⟨mem_insert_self .., fun k hk => ?_⟩, ?_, ?_⟩
    · simp only [mem_insert, mem_union, mem_compl] at hk ⊢; grind
    · rw [card_insert_of_notMem (by simp only [mem_union]; grind), card_union_of_disjoint (disjoint_left.2 fun k a b => (r k b).2 (p k a).2.1)]; omega
    · rw [card_insert_of_notMem fun h => (p i h).1 rfl]; omega
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    ext k; simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff]; grind
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hy
    have p (k) (hk : k ∈ y.1) : k ≠ i ∧ k ∈ S ∧ k ∉ U := by simpa using hy.1.1 hk
    have r (k) (hk : k ∈ y.2) : k ∉ U ∧ k ∉ S := by simpa using hy.2.1 hk
    refine Prod.ext (ext fun k => ?_) (ext fun k => ?_) <;> simp only [mem_insert, mem_union, mem_erase, mem_inter, mem_sdiff] <;> grind
theorem signers_mem (c : Fine κ U) (hS : κ.T ≤ #S) : #(S \ U) ∈ Icc (#S - κ.T + 1) κ.m := by
  have a := le_card_sdiff U S
  have b : #(S \ U) ≤ #Uᶜ := card_le_card fun k hk => mem_compl.2 (mem_sdiff.1 hk).2
  rw [c.outside] at b
  have := c.card; have := c.range.1
  exact mem_Icc.2 ⟨by omega, b⟩
/-- The sum of the weights on the inner copies of a rest. -/
theorem sum_weights (c : Fine κ U) (γ : ℕ → ℕ → ℚ) (hi : i ∈ S \ U) :
    ∑ x : κ.Copy with i ∈ x.window, (if Disjoint x.set U then γ #x.set #(x.set ∩ S) else 0) =
      ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (#(S \ U) - 1).choose (j - 1) * (κ.m - #(S \ U)).choose (z - j) : ℕ) * γ z j := by
  have idle : #(Uᶜ \ S) = κ.m - #(S \ U) := by
    have := card_sdiff_add_card_inter Uᶜ S
    rw [show Uᶜ ∩ S = S \ U by ext k; simp [and_comm], c.outside] at this; omega
  rw [sum_held c.range i fun Z => if Disjoint Z U then γ #Z #(Z ∩ S) else 0]
  simp only [smul_ite, smul_zero, ← sum_filter, filter_filter, ← subset_compl_iff_disjoint_right]
  rw [sum_sigma', ← sum_fiberwise_of_maps_to (t := (Icc 1 κ.top).sigma (Icc 1 ·)) (g := fun Z => (⟨#Z, #(Z ∩ S)⟩ : Σ _ : ℕ, ℕ)) fun Z hZ => by
      obtain ⟨⟨a, b⟩, -⟩ := (mem_filter.1 hZ).2
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨card_pos.2 ⟨i, a⟩, b⟩, card_pos.2 ⟨i, mem_inter.2 ⟨a, (mem_sdiff.1 hi).1⟩⟩, card_le_card inter_subset_left⟩]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨j1, jz⟩ := mem_Icc.1 (mem_sigma.1 hy).2
  have zt := (mem_Icc.1 (mem_sigma.1 hy).1).2
  rw [sum_congr rfl (g := fun _ => κ.fold y.1 • γ y.1 y.2) fun Z hZ => by rw [← (mem_filter.1 hZ).2], sum_const, filter_filter,
    filter_congr (q := fun Z => (i ∈ Z ∧ Z ⊆ Uᶜ) ∧ #Z = y.1 ∧ #(Z ∩ S) = y.2) fun Z _ => by
      simp only [Sigma.ext_iff, heq_eq_eq]; exact ⟨fun h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨⟨h.1.1, h.2.1 ▸ zt⟩, h.1.2⟩, h.2⟩⟩]
  simp only [card_kind hi j1 jz, idle, nsmul_eq_mul]
  push_cast; ring
/-- If `D` times this sum is the integer `e`, the rounding commutes with the shift by `e s*`. -/
theorem rest_split (γ : ℕ → ℕ → ℚ) {e : ℤ} (w : κ.D * ∑ x : κ.Copy with i ∈ x.window, (if Disjoint x.set U then γ #x.set #(x.set ∩ S) else 0) = e) :
    d.rest γ S i = e • d.hidden U + (known U d).rest γ S i := by
  funext k
  simp only [Deal.rest, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Int.floor_intCast_add]
  refine congrArg _ ?_
  push_cast
  rw [← w, mul_assoc, ← add_assoc, ← mul_add, sum_mul, ← sum_add_distrib]
  refine congrArg (κ.D * · + (1 / 2 : ℚ)) (sum_congr rfl fun x _ => ?_)
  rw [known]; dsimp only
  split_ifs
  · rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
  · rw [zero_mul, zero_add]
theorem D_pos (κ : Key n) : 0 < κ.D := Nat.pos_of_ne_zero fun e => by
  obtain ⟨z, hz, e⟩ := Finset.lcm_eq_zero_iff.1 e
  exact absurd e (Nat.pos_iff_ne_zero.1 (mem_Icc.1 hz).1)
theorem scaled_eq (κ : Key n) (t : ℕ) : (κ.scaled t : ℚ) = κ.D * κ.share t := by
  have : (κ.D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (D_pos κ).ne'
  rw [Glaze.Game.Joined.Counted.Class.share, mul_div_cancel₀ _ this]; rfl
theorem rests : Rests := fun n κ r _ U c _ hU S d => by
  have f : Fine κ U := ⟨c, hU⟩
  refine ⟨scaled_eq κ _, fun W bal hS i hi => ?_, fun γ hS one i hi => ?_, fun hS big => ?_⟩
  · have := signers_mem f hS.ge
    rw [hS, Nat.sub_self] at this
    rw [rest_held, rest_held]
    exact rest_split d _ (by rw [sum_weights f _ hi, bal _ this, scaled_eq])
  · have m := signers_mem f hS
    obtain ⟨lo, hi'⟩ := mem_Icc.1 m
    have dv : #(S \ U) ∣ κ.D := Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨le_add_self.trans lo, hi'⟩)
    refine ⟨dv, ?_⟩
    rw [rest_held, rest_held, ← Nat.cast_smul_eq_nsmul ℤ]
    refine rest_split d _ ?_
    rw [sum_weights f _ hi, one _ m, Int.cast_natCast, Nat.cast_div dv (Nat.cast_ne_zero.2 (by omega)), mul_one_div]
  · have := c.1; have := c.2.1
    rw [Nat.card_Icc, Glaze.Game.Joined.Counted.Class.m]; omega

/-! ## Shares -/
theorem xAt_ne (h : κ.N < r) (i : κ.Party) : xAt r i ≠ 0 := fun e => by
  have := (ZMod.natCast_eq_zero_iff (i.val + 1) r).1 (by push_cast; exact e)
  have := Nat.le_of_dvd (Nat.succ_pos _) this; have := i.2; omega
omit [Fact r.Prime] in
theorem xAt_inj (h : κ.N < r) : Function.Injective (xAt (κ := κ) r) := fun i j e => by
  have := (ZMod.natCast_eq_natCast_iff' i.val j.val r).1 (add_right_cancel e)
  rw [Nat.mod_eq_of_lt (i.2.trans h), Nat.mod_eq_of_lt (j.2.trans h)] at this
  exact Fin.ext this
/-- The Lagrange weight at 0. -/
def lagrange (r : ℕ) [Fact r.Prime] (S : Finset κ.Party) (i : κ.Party) : ZMod r := ∏ j ∈ S.erase i, xAt r j * (xAt r j - xAt r i)⁻¹
theorem interpolate (h : κ.N < r) (p : (ZMod r)[X]) (hp : p.natDegree < #S) : ∑ i ∈ S, lagrange r S i * p.eval (xAt r i) = p.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate (xAt_inj h).injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 hp)), Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_sub, eval_X]
  refine sum_congr rfl fun i _ => (mul_comm ..).trans (congrArg _ (prod_congr rfl fun j _ => ?_))
  rw [zero_sub, ← neg_sub (xAt r j), inv_neg, neg_mul_neg, mul_comm]
theorem share_eq (S : Finset κ.Party) (i : κ.Party) : d.share S i = lagrange r S i • d.point i := rfl
/-- The polynomial that is 1 at 0 and zero on `U`, at the point of `i`. -/
def away (r : ℕ) [Fact r.Prime] (U : Finset κ.Party) (i : κ.Party) : ZMod r := ∏ u ∈ U, (xAt r u - xAt r i) * (xAt r u)⁻¹
theorem away_zero (hi : i ∈ U) : away r U i = 0 := prod_eq_zero hi (by rw [sub_self, zero_mul])
theorem sum_away (c : Fine κ U) (h : κ.N < r) (hS : κ.T ≤ #S) : ∑ i ∈ S \ U, lagrange r S i * away r U i = 1 := by
  have := interpolate (S := S) h (∏ u ∈ U, (C (xAt r u) - X) * C (xAt r u)⁻¹) (((natDegree_prod_le ..).trans
    (sum_le_card_nsmul _ _ 1 fun u _ => by compute_degree)).trans_lt (by have := c.card; have := c.range.1; simp only [smul_eq_mul]; omega))
  simp only [eval_prod, eval_mul, eval_sub, eval_C, eval_X, sub_zero] at this
  rw [prod_eq_one fun u _ => mul_inv_cancel₀ (xAt_ne h u)] at this
  rw [← this]
  exact sum_subset sdiff_subset fun i a b => by rw [away_zero (by simpa [a] using b), mul_zero]
theorem shares_split (c : Fine κ U) (h : κ.N < r) (hS : κ.T ≤ #S) :
    ∑ i ∈ S \ U, d.share S i = front r (d.hidden U) + ∑ i ∈ S \ U, (known U d).share S i := by
  have e (i) : (known U d).point i = d.point i - away r U i • front r (d.hidden U) := rfl
  simp only [share_eq, e, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, sum_away c h hS, one_smul, add_sub_cancel]
theorem shares_sum (c : Fine κ U) (h : κ.N < r) (hS : κ.T ≤ #S) (hd : d ∈ (deal κ r).support) : ∑ i ∈ S, d.share S i = front r d.secret := by
  obtain ⟨x, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  obtain ⟨ψ, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  obtain ⟨f, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  have hf : ∀ i, d.point i = front r d.secret + ∑ e, xAt r i ^ (e.val + 1) • f e := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hd; exact fun _ => rfl
  funext k
  have := interpolate (S := S) h (C (front r d.secret k) + ∑ e, C (f e k) * X ^ (e.val + 1)) (Nat.lt_of_le_of_lt (natDegree_add_le_of_degree_le
    (by simp) (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_X_pow_le ..).trans (Nat.succ_le_of_lt e.2))) (by have := c.range.1; omega))
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, add_zero] at this
  rw [← this, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [share_eq, hf, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_comm (f _ k)]

/-! ## The key -/
theorem m_pos (κ : Key n) : 0 < κ.m := Nat.succ_pos _
theorem part_known (i : κ.Party) : (known U d).part i = if i ∈ U then d.part i else 0 := by
  have own : (Copy.own i).set = {i} := rfl
  funext k
  simp only [Deal.part, known, own, disjoint_singleton_left]
  split_ifs with h
  · rfl
  · have b : (32 * κ.m : ℤ) ≠ 0 := by have := m_pos κ; positivity
    have := Int.add_mul_ediv_left (d.copy (.own i) k + d.noise i k + 16 * κ.m) (-d.part i k) b
    rw [← Deal.part, add_neg_cancel] at this
    rw [Pi.zero_apply, ← this]
    congr 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul]; push_cast; ring
theorem secret_split : d.secret = d.hidden U + (known U d).secret := by
  simp only [Deal.secret, Deal.hidden, part_known, ← sum_filter]
  rw [add_comm, sum_filter_add_sum_filter_not]
theorem held_known (hi : i ∈ U) : (known U d).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy, known]
  congr 1 <;> funext x <;> refine ite_congr rfl (fun a => ?_) fun _ => rfl
  · exact if_neg fun b => disjoint_left.1 b (window_subset x a) hi
  · exact if_pos (a ▸ hi)
  · exact (congrArg (d.point x - · • _) (away_zero (a ▸ hi))).trans (by simp)
theorem shares : Shares := fun _ _ _ _ _ c h hU _ d hS =>
  ⟨shares_split d ⟨c, hU⟩ h hS, secret_split d, fun _ => held_known d, fun hd => by simp only [share_held, shares_sum d ⟨c, hU⟩ h hS hd]⟩

end SetCounts.Keys
