import Aggregate.Circuit.Proof.Chi.Ring
import Aggregate.Outer.Proof.Constraints.Aff
open Aggregate.Circuit Aggregate.Iop.Front

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  (S : Sys K E E4)

def place (ly : Layout) (b : ℕ) : ℕ := if b < 6 then ly.lu + b else if b < 6 + ly.lu then b - 6 else b

theorem place_injective (ly : Layout) : Function.Injective (place ly) := by
  intro a b h
  unfold place at h
  split_ifs at h <;> omega

theorem place_lt {ly : Layout} (h : ly.lu + 6 ≤ ly.mu) {b : ℕ} : place ly b < ly.mu ↔ b < ly.mu := by
  unfold place
  split_ifs <;> omega

omit [Field E] in
theorem logicalPt_eq (ly : Layout) (p : ℕ → E) : logicalPt ly p = fun b => p (place ly b) := by
  funext b
  unfold logicalPt place
  split_ifs <;> rfl

theorem testBit_phys (ly : Layout) (y b : ℕ) : (ly.phys y).testBit (place ly b) = y.testBit b := by
  have e : ly.phys y = 2 ^ ly.lu * (2 ^ 6 * (y / 2 ^ 6 / 2 ^ ly.lu) + y % 2 ^ 6) + y / 2 ^ 6 % 2 ^ ly.lu := by
    unfold Layout.phys; ring_nf
  rw [e, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  unfold place
  by_cases h1 : b < 6
  · simp [h1]
  · by_cases h2 : b < 6 + ly.lu
    · simp only [h1, h2, if_true, if_false, show b - 6 < ly.lu by omega, decide_true, Bool.true_and]
      congr 1; omega
    · simp only [h1, h2, if_false, show ¬ b < ly.lu by omega, show ¬ b - ly.lu < 6 by omega]
      congr 1; omega

theorem logical_bits (ly : Layout) (y : ℕ) :
    logicalPt ly (bitsOf (ly.phys y) : ℕ → E) = bitsOf y := by
  funext b
  simp only [logicalPt_eq, bitsOf, testBit_phys]

theorem phys_injective (ly : Layout) : Function.Injective ly.phys := fun x y h =>
  Nat.eq_of_testBit_eq fun b => by rw [← testBit_phys ly x, h, testBit_phys]

theorem phys_lt {ly : Layout} (h : ly.lu + 6 ≤ ly.mu) {y : ℕ} (hy : y < 2 ^ ly.mu) :
    ly.phys y < 2 ^ ly.mu := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  have e : place ly i = i := by unfold place; split_ifs <;> omega
  rw [← e, testBit_phys]
  exact testBit_low (hy.trans_le (Nat.pow_le_pow_right (by norm_num) hi))

theorem sum_phys {V : Type} [AddCommMonoid V] {ly : Layout} (h : ly.lu + 6 ≤ ly.mu) (F : ℕ → V) :
    ∑ y ∈ range (2 ^ ly.mu), F y = ∑ y ∈ range (2 ^ ly.mu), F (ly.phys y) := by
  have e : (range (2 ^ ly.mu)).image ly.phys = range (2 ^ ly.mu) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (phys_lt h (Finset.mem_range.1 hy))
    · rw [Finset.card_image_of_injective _ (phys_injective ly)]
  conv_lhs => rw [← e]
  exact Finset.sum_image fun x _ y _ hxy => phys_injective ly hxy

theorem AffOn.logical {ly : Layout} (h : ly.lu + 6 ≤ ly.mu) {f : (ℕ → E) → E}
    (hf : AffOn (Set.Iio ly.mu) f) : AffOn (Set.Iio ly.mu) (fun p => f (logicalPt ly p)) := by
  simp only [logicalPt_eq]
  refine (hf.comp (place_injective ly)).mono ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (place_lt h).2 hb

def Lay : Prop :=
  True ∧ S.ly.mu ≤ S.MU ∧ S.ly.m ≤ S.M ∧ S.ly.sl ≤ S.ly.mu ∧
    2 ^ S.ly.sl ≤ S.ly.top ∧ S.ly.lu + 6 ≤ S.ly.mu ∧ 2 ^ S.ly.sl ∣ S.ly.top ∧
    S.stmt.length ≤ 2 ^ S.ly.sl ∧ S.ty < 2 ^ S.lty ∧ S.gm % 64 ≤ 56 ∧ powG (S.ly.m + 7) ≤ 56

theorem lay_of_ok {S : Sys K E E4} (h : S.Ok) : Lay S := ⟨trivial, h.2⟩

theorem lam_add (ρ : E) (a b : E4) : S.lam ρ (a + b) = S.lam ρ a + S.lam ρ b := by
  simp only [Sys.lam, map_add]; ring

theorem lam_zero (ρ : E) : S.lam ρ 0 = 0 := by simp [Sys.lam]

theorem lam_mul (ρ : E) (a : E4) (c : E) : S.lam ρ (a * algebraMap E E4 c) = c * S.lam ρ a := by
  rw [mul_comm, ← Algebra.smul_def]
  simp only [Sys.lam, map_smul, smul_eq_mul]; ring

theorem lam_sum {ι : Type} (ρ : E) (I : Finset ι) (F : ι → E4) :
    S.lam ρ (∑ i ∈ I, F i) = ∑ i ∈ I, S.lam ρ (F i) := by
  simp only [Sys.lam, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem exists_lam_ne (hS : S.Ok) {e : E4} (he : e ≠ 0) : ∃ ρ, S.lam ρ e ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : S.p₀ e = 0 := by simpa [Sys.lam] using h 0
  have h1 : S.p₁ e = 0 := by simpa [Sys.lam, h0] using h 1
  exact he (hS.1 e h0 h1)

variable [CharP E 2]

theorem tabLam_stackPt (hS : Lay S) (ρ : E) (y rx rs : ℕ → E) :
    S.tabLam ρ (S.stackPt y rx rs) = ∑ j : Fin 4, eqv 2 rs j * ∑ x ∈ range (2 ^ S.ly.m),
      eqv S.ly.m rx x * ∑ u ∈ range (2 ^ S.ly.mu), eqv S.ly.mu y u * S.lam ρ (S.Ms S.ty j x u) := by
  obtain ⟨-, hmu, hm, -, -, -, -, -, hty, -⟩ := hS
  have e1 : drop (S.MU + S.M + 2) (S.stackPt y rx rs) = bitsOf S.ty := by
    funext b
    simp only [drop, Sys.stackPt]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
  have e2 : ∀ j, eqv 2 (drop (S.MU + S.M) (S.stackPt y rx rs)) j = eqv 2 rs j := by
    refine eqv_congr fun b hb => ?_
    simp only [drop, Sys.stackPt]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  have e3 : ∀ F : ℕ → E, ∑ x ∈ range (2 ^ S.M), eqv S.M (drop S.MU (S.stackPt y rx rs)) x * F x =
      ∑ x ∈ range (2 ^ S.ly.m), eqv S.ly.m rx x * F x := by
    refine sum_eqv_pad hm (fun b hb => ?_) fun b hb hb' => ?_
    · simp only [drop, Sys.stackPt]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · simp only [drop, Sys.stackPt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e4 : ∀ F : ℕ → E, ∑ u ∈ range (2 ^ S.MU), eqv S.MU (S.stackPt y rx rs) u * F u =
      ∑ u ∈ range (2 ^ S.ly.mu), eqv S.ly.mu y u * F u := by
    refine sum_eqv_pad hmu (fun b hb => ?_) fun b hb hb' => ?_
    · simp only [Sys.stackPt]; rw [if_pos hb]
    · simp only [Sys.stackPt]; rw [if_neg (by omega), if_pos hb']
  rw [← sum_eqv_bits hty fun t => ∑ j : Fin 4, eqv 2 rs j * ∑ x ∈ range (2 ^ S.ly.m),
      eqv S.ly.m rx x * ∑ u ∈ range (2 ^ S.ly.mu), eqv S.ly.mu y u * S.lam ρ (S.Ms t j x u)]
  unfold Sys.tabLam
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e1, e2, ← e3, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

omit [CharP E 2] in
theorem aff_switchWeight (δ rp : ℕ → E) : AffOn (Set.Iio S.ly.mu) (S.switchWeight δ rp) :=
  AffOn.sum _ fun _ _ => (AffOn.eqPt_right _ _).const_mul _

theorem aff_tabLam (hS : Lay S) (ρ : E) (rx rs : ℕ → E) :
    AffOn (Set.Iio S.ly.mu) (fun y => S.tabLam ρ (S.stackPt y rx rs)) := by
  simp only [tabLam_stackPt S hS]
  exact AffOn.sum _ fun _ _ => (AffOn.sum _ fun _ _ =>
    (AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _).const_mul _).const_mul _

omit [CharP E 2] in
theorem aff_stWeight (hS : Lay S) (ts : ℕ → E) : AffOn (Set.Iio S.ly.mu) (S.stWeight ts) := by
  have hsl := hS.2.2.2.1
  refine ((AffOn.eqPt_right S.ly.sl ts).mul ((AffOn.eqv _ _).drop S.ly.sl) ?_).mono ?_
  · exact Set.disjoint_left.2 fun b hb hb' => absurd hb (not_lt.2 hb'.1)
  · rintro b (hb | hb)
    · exact lt_of_lt_of_le hb hsl
    · have := hb.2; simp only [Set.mem_Iio]; omega

theorem aff_om0 (hS : Lay S) (δ rp rx rs : ℕ → E) (rh : E) (ts : ℕ → E) (m₁ m₂ : E) :
    AffOn (Set.Iio S.ly.mu) (S.om0 δ rp rx rs rh ts m₁ m₂) :=
  ((aff_switchWeight S δ rp).add
    (((aff_tabLam S hS rh rx rs).logical hS.2.2.2.2.2.1).const_mul m₁)).add
    (((aff_stWeight S hS ts).logical hS.2.2.2.2.2.1).const_mul m₂)

variable [Algebra K E]

noncomputable def slice (W : ℕ → K) (rp : ℕ → E) (z : Fin 64) : E :=
  ∑ y ∈ range (2 ^ S.ly.mu), eqv S.ly.mu rp y * if bit S.β (W y) z = 1 then 1 else 0

omit [CharP E 2] in
theorem word_eq (w : K) : algebraMap K E w =
    ∑ z : Fin 64, algebraMap K E (S.β z) * if bit S.β w z = 1 then 1 else 0 := by
  conv_lhs => rw [← S.β.sum_repr w, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h (S.β.repr w z) with h | h <;> simp [bit, h]

omit [Algebra K E] in
theorem eqv_frob (n : ℕ) (p : ℕ → E) (y i : ℕ) :
    eqv n p y ^ 2 ^ i = eqv n (fun b => p b ^ 2 ^ i) y := by
  unfold eqv
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · rw [RingSwitch.frob_add, one_pow]

theorem switch_true (W : ℕ → K) (δ rp : ℕ → E) :
    S.switchClaim δ (slice S W rp) = S.valueOf W (S.switchWeight δ rp) := by
  unfold Sys.switchClaim Sys.valueOf Sys.switchWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := range (2 ^ S.ly.mu))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [slice, RingSwitch.frob_sum, Finset.mul_sum, mul_pow, eqv_frob, eqPt_bits]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [word_eq S (W y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [mul_comm]

theorem switch_gap (W : ℕ → K) (δ rp : ℕ → E) (s : Fin 64 → E) :
    S.switchClaim δ s + S.valueOf W (S.switchWeight δ rp) =
      S.switchClaim δ (fun z => s z + slice S W rp z) := by
  rw [← switch_true]
  simp only [Sys.switchClaim, RingSwitch.frob_add, mul_add, Finset.sum_add_distrib]

omit [CharP E 2] in
theorem aff_switchClaim (s : Fin 64 → E) : AffOn (Set.Iio 6) (fun δ => S.switchClaim δ s) :=
  AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _

theorem exists_switchClaim_ne {D : Fin 64 → E} (hD : D ≠ 0) : ∃ δ, S.switchClaim δ D ≠ 0 := by
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have hli : LinearIndependent (ZMod 2) (fun z => algebraMap K E (S.β z)) :=
    S.β.linearIndependent.map' ((algebraMap K E).toAddMonoidHom.toZModLinearMap 2)
      (LinearMap.ker_eq_bot.2 (algebraMap K E).injective)
  obtain ⟨i, hi⟩ := RingSwitch.exists_twisted_sum_ne_zero _ hli D hD
  refine ⟨bitsOf i, ?_⟩
  have := sum_eqv_bits (E := E) (n := 6) (x := i) i.2
    fun i => ∑ z : Fin 64, algebraMap K E (S.β z) * D z ^ 2 ^ i
  unfold Sys.switchClaim
  rwa [show range 64 = range (2 ^ 6) from rfl, this]

omit [Algebra K E] in
theorem gap_ne_of_not_slices {W : ℕ → K} {rp : ℕ → E} {s : Fin 64 → E}
    (h : ¬ Slices S.β S.ly.mu W rp s) : (fun z => s z + slice S W rp z) ≠ 0 := fun h0 =>
  h fun z => CharTwo.add_eq_zero.1 (congrFun h0 z)

def stGap (W : ℕ → K) (i : ℕ) : E :=
  algebraMap K E (S.stmt.getD i 0) + algebraMap K E (W (S.ly.phys (S.ly.top - 2 ^ S.ly.sl + i)))

theorem st_gap (hS : Lay S) (W : ℕ → K) (ts : ℕ → E) :
    S.stClaim ts + S.valueOf W (fun p => S.stWeight ts (logicalPt S.ly p)) =
      ∑ i ∈ range (2 ^ S.ly.sl), eqv S.ly.sl ts i * stGap S W i := by
  obtain ⟨-, -, -, hsl, htop, hlu, hdvd, hlen, -⟩ := hS
  simp only [stGap, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_subset (Finset.range_subset_range.2 hlen) fun i _ hi => ?_
    rw [List.getD_eq_default _ _ (by simpa using hi)]; simp
  · set blk := (S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl with hblk
    have hb1 : 2 ^ S.ly.sl * blk = S.ly.top - 2 ^ S.ly.sl := by
      rw [hblk, Nat.shiftRight_eq_div_pow]
      exact Nat.mul_div_cancel' (Nat.dvd_sub hdvd dvd_rfl)
    have hpow : 2 ^ S.ly.mu = 2 ^ S.ly.sl * 2 ^ (S.ly.mu - S.ly.sl) := by
      rw [← pow_add]; congr 1; omega
    have hb2 : blk < 2 ^ (S.ly.mu - S.ly.sl) := by
      have h1 : S.ly.top ≤ 2 ^ S.ly.mu := Nat.sub_le _ _
      have h2 : 0 < 2 ^ S.ly.sl := by positivity
      refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ S.ly.sl) ?_
      rw [hb1, ← hpow]; omega
    unfold Sys.valueOf
    rw [sum_phys hlu]
    simp only [logical_bits, Sys.stWeight, eqPt_bits]
    rw [hpow, sum_mul_range, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : ∀ h, eqv S.ly.sl ts (2 ^ S.ly.sl * h + i) = eqv S.ly.sl ts i := fun h =>
      Finset.prod_congr rfl fun b hb => by
        rw [Nat.testBit_two_pow_mul_add _ hi, if_pos (Finset.mem_range.1 hb)]
    have e2 : ∀ h, drop S.ly.sl (bitsOf (2 ^ S.ly.sl * h + i) : ℕ → E) = bitsOf h := fun h => by
      funext b
      simp only [drop, bitsOf]
      rw [Nat.testBit_two_pow_mul_add _ hi, if_neg (show ¬ S.ly.sl + b < S.ly.sl by omega),
        Nat.add_sub_cancel_left]
    simp only [e1, e2, ← hblk]
    rw [Finset.sum_eq_single blk]
    · rw [eqv_bits hb2 hb2, if_pos rfl, hb1, mul_one]
    · intro h hh hne
      rw [eqv_bits (Finset.mem_range.1 hh) hb2, if_neg hne]; ring
    · intro h; exact absurd (Finset.mem_range.2 hb2) h

variable [Algebra K E4] [IsScalarTower K E E4]

theorem tabLam_value (hS : Lay S) (W : ℕ → K) (rh : E) (rx rs : ℕ → E) :
    S.valueOf W (fun p => S.tabLam rh (S.stackPt (logicalPt S.ly p) rx rs)) =
      ∑ j : Fin 4, eqv 2 rs j * S.lam rh (S.ext W j rx) := by
  unfold Sys.valueOf
  rw [sum_phys hS.2.2.2.2.2.1]
  simp only [logical_bits, tabLam_stackPt S hS]
  rw [Finset.sum_congr rfl fun y hy => by
    simp only [sum_eqv_bits (Finset.mem_range.1 hy)]; rfl]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Sys.ext, lam_sum, lam_mul, Sys.MW, IsScalarTower.algebraMap_apply K E E4,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem row_gap (hS : Lay S) (W : ℕ → K) (rx rs : ℕ → E) (rh : E) (v : E4 × E4 × E4) :
    S.rowClaim rs rh v + S.valueOf W (fun p => S.tabLam rh (S.stackPt (logicalPt S.ly p) rx rs)) =
      ∑ j : Fin 4, eqv 2 rs j * S.lam rh (S.gaps W rx v j) := by
  rw [tabLam_value S hS]
  simp only [Sys.rowClaim, Sys.gaps, Fin.sum_univ_four, lam_add]
  simp [lam_zero]
  ring

end Front

open Aggregate.Iop.Front

theorem front_extends : ExtendsStmt := fun _ _ _ _ _ _ _ _ _ S δ rp rx rs rh ts m₁ m₂ p hS =>
  (aff_om0 S (lay_of_ok hS) δ rp rx rs rh ts m₁ m₂).extends p

theorem front_switch : SwitchStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ S W rp s
  refine ⟨fun h δ => ?_, fun h => ?_⟩
  · rw [show s = Iop.Front.slice S W rp from funext h, switch_true]
  · have := chance_zero (aff_switchClaim S (fun z => s z + Iop.Front.slice S W rp z))
      (exists_switchClaim_ne S (gap_ne_of_not_slices S h))
    simp only [← switch_gap, CharTwo.add_eq_zero] at this
    exact_mod_cast this

end Aggregate.Iop
