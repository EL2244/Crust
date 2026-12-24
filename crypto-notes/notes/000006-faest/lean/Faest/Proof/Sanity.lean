import Faest.Spec.Sanity
import Faest.Main
import Faest.Proof.LevelsIdle
/-! The theorems of `Faest/Spec/Sanity.lean`. -/
namespace Faest
open Prog hiding pure bind
open Ctx Enum

theorem cipherIsAES : CipherIsAES := fun _ _ _ => rfl

theorem atMost_asks (C : Ctx) (x) (p : WQ → Bool) (n m) : (C.asks x n).AtMost p m ↔ (p x → n ≤ m) := by
  have ⟨r⟩ : Nonempty (C.WSig.R x) := by cases x <;> exact ⟨default⟩
  induction n generalizing m with
  | zero => exact ⟨fun _ _ => Nat.zero_le _, fun _ => trivial⟩
  | succ n ih =>
    show (if p x then _ else _) ↔ _
    split
    · next h => exact ⟨fun g _ => by have := (ih _).1 (g.2 r) h; omega,
        fun g => ⟨by have := g h; omega, fun _ => (ih _).2 fun _ => by have := g h; omega⟩⟩
    · next h => exact ⟨fun _ g => absurd g h, fun _ _ => (ih _).2 fun g => absurd g h⟩

theorem queriesCounted : QueriesCounted := fun C q qs n => by
  simp only [WBounded, atMost_asks]
  refine ⟨fun msg => ⟨fun h => (h ⟨0, 0⟩).2 rfl, fun h _ => ⟨fun _ => nofun, fun _ => h⟩⟩,
    fun x => ⟨fun h => (h ⟨0, 0⟩).1 _ (decide_eq_true rfl), fun h _ => ⟨fun t e => ?_, nofun⟩⟩⟩
  exact of_decide_eq_true e ▸ h

theorem hypotheses : Hypotheses := fun s b =>
  ⟨_, regenTables_ok s b, ((queriesCounted ..).1 _).2 (Nat.le_refl _), (statNumbers s s.regenTables b).2.2.2.2.1⟩

/-! ## The lazily sampled permutation -/

theorem perm_same (x : Block) : prpIdeal (both x x (· == ·)) = 1 := by
  simp only [prpIdeal, both, prob_eq, simulate_query, simulate_pure, expect_bind, expect_pure]
  rw [expect_congr_on (g := fun _ => 1) (all_lazyPerm_fresh rfl (by decide)), expect_const]
  intro r hr
  rw [hr.2, lazyPerm_hit (y := r.1) (by simp)]
  simp [ind_true]

theorem perm_two {x x' : Block} (h : x ≠ x') (v w : Block) :
    prpIdeal (both x x' fun a b => a == v && b == w) =
      if v = w then (0 : Rat) else 1 / 2 ^ 128 * (1 / (2 ^ 128 - 1)) := by
  simp only [prpIdeal, both, prob_eq, simulate_query, simulate_pure, expect_bind, expect_pure]
  rw [expect_lazyPerm_fresh rfl (by simp) (by decide),
    lsum_congr (g := fun y => ind (y = v) * (ind (v ≠ w) / (2 ^ 128 - 1)))]
  · rw [lsum_mul_right, lsum_ind_eq_of_nodup (nodup_unusedG ..), ind_true (mem_unusedG.2 (by simp))]
    by_cases e : v = w <;> simp [ind, e] <;> grind
  · intro y _
    rw [expect_lazyPerm_fresh (by simp [List.lookup, beq_false_of_ne h.symm]) (by simp) (by simp)]
    simp only [Bool.and_eq_true, beq_iff_eq, ind_and, lsum_mul_left, lsum_ind_eq_of_nodup (nodup_unusedG ..),
      mem_unusedG]
    by_cases e : y = v <;> simp [ind, e, eq_comm] <;> grind

namespace Ctx
variable {C : Ctx} {η : Rat}

/-! ## Adversaries that do not call the challenger -/

theorem advMU_zero {B : Prog C.MuSig Bool} (h : B.AtMost C.isNew 0) (hη : 0 ≤ η) : C.advMU η B = 0 := by
  have e : B.lift (C.muOracle true) = B.lift (C.muOracle false) := by
    induction B with
    | pure a => rfl
    | unif n k ih => simp only [lift_unif]; congr 1; funext i; exact ih i (h i)
    | query q k ih =>
      cases q with
      | ro q => simp only [lift_query]; congr 1; funext r; exact ih r (h r)
      | new mu sets => exact absurd h.1 (by decide)
  have := Rat.mul_nonneg hη (probROM_range (B.lift (C.muOracle false))).1
  rw [advMU, e]; grind

theorem advPRP_zero {B : Prog PrpSig Bool} (h : B.AtMost (fun _ => true) 0) (hη : 0 ≤ η) : C.advPRP η B = 0 := by
  have e (k : C.Key) : (B.lift (S := PrpSig) fun x => .pure (C.E k x)) =
      (B.simulate (S := PrpSig) lazyPerm []).bind fun r => .pure r.1 := by
    induction B with
    | pure a => rfl
    | unif n g ih => simp only [lift_unif, simulate_unif, unif_bind]; congr 1; funext i; exact ih i (h i)
    | query q g ih => exact absurd h.1 (by decide)
  have : C.prpReal B = prpIdeal B := by
    simp only [prpReal, prpIdeal, e, prob_eq, expect_bind, expect_bits, avg_const]
  have := Rat.mul_nonneg hη (show 0 ≤ prpIdeal B from Levels.prob_nn _)
  rw [advPRP]; grind

/-! ## Hybrids -/

theorem advTree_le_mu (hP : ParamsOK C.P) (hη : 0 ≤ η) (B) :
    C.advTree ((1 + η) ^ C.nh - 1) B ≤ (1 + η) ^ C.nh * sumTo C.nh fun l => C.advMU η (C.muAdv B l) := by
  have := tree_le_mu hP B hη
  have := Rat.mul_nonneg (Rat.pow_nonneg (n := C.nh) (show 0 ≤ 1 + η by grind))
    (sumTo_nonneg (f := fun l => C.advMU η (C.muAdv B l)) (fun _ => by unfold advMU; grind) C.nh)
  unfold advTree; grind

theorem advMU_le_prp (hP : ParamsOK C.P) (hη : 0 ≤ η) {B qs} (hB : C.MuBounded B qs C.muBlocks)
    (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) :
    C.advMU ((1 + η) ^ (C.P.tau * qs) * C.renyi qs - 1) B ≤
      (1 + η) ^ (C.P.tau * qs) * C.renyi qs * sumTo (C.P.tau * qs) fun J => C.advPRP η (C.prpAdv B J) := by
  have h := mu_le_prp hB hη (muBlocks_lt hP) hq
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n := C.P.tau * qs) (show 0 ≤ 1 + η by grind))
    (Rat.le_trans (by decide) (one_le_renyi hq hP)))
    (sumTo_nonneg (f := fun J => C.advPRP η (C.prpAdv B J)) (fun _ => by unfold advPRP; grind) (C.P.tau * qs))
  rw [← renyi] at h
  unfold advMU; grind

/-! ## Injective PRGs -/

theorem advSPR_zero (h : C.PrgInjective (2 * C.P.lam)) (B) : C.advSPR B = 0 :=
  Rat.le_antisymm (Levels.rom_zero (Levels.all_any _ fun _ => Levels.all_any _ fun _ => by
    simp only [pure_eq, all_pure, secondPreimage, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact fun ⟨_, ⟨_, hne⟩, he⟩ => hne (h _ _ _ _ he))) (probROM_range _).1

/-- The low or the high half of the key, by the parity of the counter. -/
def halves (n : Nat) (k : BitVec n) (x : Block) : Block := k.extractLsb' (if x.getLsbD 0 then 128 else 0) 128

theorem halves_injective (hE : C.E = halves _) (hl : C.P.lam ≤ 256) {m} (hm : 256 ≤ m) : C.PrgInjective m := by
  intro iv t r r' h
  have blk (j) (hj : j < 2) : halves _ r (ivAdd iv t j) = halves _ r' (ivAdd iv t j) := bv_ext fun i hi => by
    have := congrArg (·.getLsbD (128 * j + i)) h
    simp only [prg, hE] at this
    rw [suf_getLsbD_joinBlocks _ _ (by omega), suf_getLsbD_joinBlocks _ _ (by omega)] at this
    rwa [show (128 * j + i) / 128 = j by omega, show (128 * j + i) % 128 = i by omega] at this
  have par : (ivAdd iv t 1).getLsbD 0 = !(ivAdd iv t 0).getLsbD 0 := by
    simp only [ivAdd, BitVec.getLsbD_append, show 0 < 32 by decide, ite_true]
    simp only [← BitVec.testBit_toNat, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← decide_not, decide_eq_decide]; omega
  have half (b : Bool) : r.extractLsb' (if b then 128 else 0) 128 = r'.extractLsb' (if b then 128 else 0) 128 := by
    have h0 := blk 0 (by decide); have h1 := blk 1 (by decide)
    simp only [halves, par] at h0 h1
    cases b <;> cases e : (ivAdd iv t 0).getLsbD 0 <;> simp only [e] at h0 h1 <;> assumption
  refine bv_ext fun i hi => ?_
  have := congrArg (·.getLsbD (i % 128)) (half (128 ≤ i))
  simp only [BitVec.getLsbD_extractLsb', show i % 128 < 128 by omega, decide_true, Bool.true_and] at this
  rwa [show (if decide (128 ≤ i) then 128 else 0) + i % 128 = i by split <;> simp at * <;> omega] at this

/-! ## Wide calls -/

theorem isWideTree_eq (hP : ParamsOK C.P) (mu δ) : C.isWideTree (.tree mu δ) = !C.admissible (δ.setWidth _) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, Ne, admissible_iff hP, setWidth_setWidth_chal hP,
    grindOk_setWidth hP]
  simp [isWideTree]

private def ancestors : Nat → Nat → List Nat
  | 0, b => [b]
  | f + 1, b => b :: ancestors f ((b - 1) / 2)

private theorem isAnc_of_mem {a : Nat} (f b : Nat) (h : a ∈ ancestors f b) : isAnc a b = true := by
  induction f generalizing b with
  | zero => rw [List.mem_singleton.1 h]; exact isAnc_refl _
  | succ f ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact isAnc_refl _
    · exact isAnc_trans (ih _ h) (isAnc_parent_self b)

/-- The list without repeats and without the members of the bit set `m`. -/
private def unseen : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, m => if m.testBit a then unseen l m else a :: unseen l (m ||| 2 ^ a)

private theorem unseen_spec (l m) : (unseen l m).Nodup ∧ ∀ a ∈ unseen l m, a ∈ l ∧ m.testBit a = false := by
  induction l generalizing m with
  | nil => simp [unseen]
  | cons a l ih =>
    have := ih m; have := ih (m ||| 2 ^ a)
    unfold unseen; split <;> grind

/-- The hidden nodes when the hidden leaves are spread evenly over the tree. -/
private def spread (P : Params) : List Nat :=
  unseen ((List.range P.tau).flatMap fun i => ancestors 18 (P.pos i (i * 2 ^ (P.k - 1) / P.tau))) 0

private theorem wide_of_spread (hP : ParamsOK C.P) (h : C.P.Topen + 2 * C.P.tau ≤ (spread C.P).length) :
    ∃ δ, C.isWideTree (.tree 0 δ) := by
  let δ := C.concatBlocks fun i => i * 2 ^ (C.P.k - 1) / C.P.tau
  have : (spread C.P).length ≤ ((List.range (2 * C.P.L - 1)).filter (C.hidden δ)).length :=
    (unseen_spec ..).1.length_le_of_subset fun a ha => by
      obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 ((unseen_spec ..).2 a ha).1
      have hi := List.mem_range.1 hi
      have hN : i * 2 ^ (C.P.k - 1) / C.P.tau < C.P.N i :=
        Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)))
          (Nat.pow_le_pow_right (by decide) (by unfold Params.d; split <;> omega))
      have : C.hidden δ a = true :=
        (hidden_iff δ a).2 ⟨i, hi, by rw [idx_concatBlocks_of_lt hP hi hN]; exact isAnc_of_mem _ _ ha⟩
      exact List.mem_filter.2 ⟨List.mem_range.2 (hidden_lt hP this), this⟩
  have := count_hidden hP δ
  rw [List.countP_eq_length_filter] at this
  exact ⟨δ, decide_eq_true (by omega)⟩

theorem exists_wide (s : ParamSet) (T b) : ∃ δ, (faest s T b).isWideTree (.tree 0 δ) :=
  wide_of_spread s.paramsOK (by
    show s.params.Topen + 2 * s.params.tau ≤ (spread s.params).length
    clear T; cases s <;> decide +kernel)

end Ctx

theorem gamesSanity : GamesSanity where
  oracle _ x _ v w := ⟨probROM_same x, probROM_point x v, fun h => probROM_two h.symm v w⟩
  range _ := probROM_range
  perm x _ v w := ⟨perm_same x, fun h => perm_two h v w⟩
  guess _ := advOW_guess
  idle _ _ hη := ⟨fun _ h => advTree_zero h hη, fun _ h => advMU_zero h hη, fun _ h => advPRP_zero h hη,
    fun _ h => Rat.le_antisymm (Levels.spr_idle h) (probROM_range _).1⟩
  hybrids s _ _ _ hη := ⟨advTree_le_mu s.paramsOK hη, fun _ _ => advMU_le_prp s.paramsOK hη⟩
  injective := ⟨fun _ => ⟨advInj_zero, advSPR_zero⟩, fun s T b => ⟨halves _, by
    have : s.params.lam ≤ 256 ∧ 256 ≤ s.params.ncom ∧ 256 ≤ 2 * s.params.lam := by clear T; cases s <;> decide
    exact ⟨halves_injective rfl this.1 this.2.1, halves_injective rfl this.1 this.2.2⟩⟩⟩
  wide s T b := ⟨isWideTree_eq s.paramsOK, exists_wide s T b⟩

end Faest
