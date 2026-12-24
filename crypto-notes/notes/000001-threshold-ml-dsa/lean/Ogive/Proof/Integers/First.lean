import Ogive.Proof.Integers.FirstLanes
import Common.Tools.Mean
/-! # The masses of the first part of a nonce -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Rime.Constants Rime.Lemmas.Sampler
open scoped ENNReal
namespace First

/-! ## From words to bits -/
theorem le_eq (x : Rime.B 8) : Rime.le x = finFunctionFinEquiv x := (finFunctionFinEquiv_apply_val x).symm
theorem word_lt (x : Rime.B 8) : Rime.le x < 2 ^ 64 := (le_eq x).trans_lt ((finFunctionFinEquiv x).2.trans_eq (by norm_num))
theorem testBit_high (x : Rime.B 8) {i : ℕ} (h : ¬ i < 64) : (Rime.le x).testBit i = false :=
  Nat.testBit_lt_two_pow ((word_lt x).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
/-- Bit i of word x. -/
def bitsOf {W : ℕ} (b : Fin W → Rime.B 8) (z : Fin 64 × Fin W) : Bool := (Rime.le (b z.2)).testBit z.1
theorem bitsOf_bijective (W : ℕ) : Bijective (bitsOf (W := W)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' h => funext fun x => ?_, ?_⟩
  · refine finFunctionFinEquiv.injective (Fin.ext ((le_eq _).symm.trans (Eq.trans (Nat.eq_of_testBit_eq fun t => ?_) (le_eq _))))
    by_cases ht : t < 64
    · exact congrFun h (⟨t, ht⟩, x)
    · rw [testBit_high _ ht, testBit_high _ ht]
  · exact card_bits W 8 64 W (by ring)
/-- The 64 strings of a table of bits. -/
def strings {W : ℕ} (ξ : Fin 64 × Fin W → Bool) (i x : ℕ) : Bool := if h : i < 64 ∧ x < W then ξ (⟨i, h.1⟩, ⟨x, h.2⟩) else false
theorem string_eq {W : ℕ} (b : Fin W → Rime.B 8) : Lanes.string b = strings (bitsOf b) := by
  funext i x
  unfold Lanes.string strings
  split_ifs with h1 h2 h2
  · rfl
  · exact testBit_high _ fun c => h2 ⟨c, h1⟩
  · exact absurd h2.2 h1
  · rfl

/-! ## The masses -/
variable (B : Blk)
/-- The law of First on uniform bits. -/
def lawOn (W : ℕ) : PMF (Option (Vec 5 ℤ)) := (unif (Fin 64 × Fin W → Bool)).map fun ξ => firstOn B (strings ξ)
theorem map_words (W : ℕ) : (fun b : Fin W → Rime.B 8 => firstOn B (Lanes.string b)) <$> unif _ = lawOn B W := by
  rw [lawOn, ← unif_map_bij (bitsOf_bijective W), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun b => congrArg _ (string_eq b))
theorem firstLaw_eq : firstLaw B = lawOn B (1137 + 20 * B.m.sum) := by
  rw [firstLaw, funext (draw_eq B), map_words]
  exact congrArg _ (by unfold Lanes.words; omega)
theorem lawOn_eq : lawOn B (1137 + 20 * B.m.sum) =
    (unif (Fin 64 → Fin (strBits B silent) → Bool)).map fun ω => firstOn B fun i => strs ω i ∘ wider := by
  let e (z : Fin 64 × Fin (1137 + 20 * B.m.sum)) : Fin 64 × Fin (strBits B silent) := (z.1, ⟨wider z.2, wider_lt.2 z.2.2⟩)
  have he : Injective e := fun a b h =>
    Prod.ext (congrArg (·.1) h) (Fin.ext (wider_injective (congrArg (·.2.val) h)))
  rw [lawOn, ← unif_restrict he, ← Common.unif_map_equiv (Equiv.curry _ _ _).symm, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ω => congrArg (firstOn B) (funext₂ fun i x => ?_))
  have w : wider x < strBits B silent ↔ x < 1137 + 20 * B.m.sum := wider_lt
  simp only [strings, strs, comp_apply]
  split_ifs with h1 h2 h2
  · rw [extB, dif_pos (w.2 h1.2)]; rfl
  · exact absurd h1.1 h2
  · rw [extB, dif_neg fun c => h1 ⟨h2, w.1 c⟩]
  · rfl
theorem PV_le_one (y : ℤ) : PV B y ≤ 1 := by
  rw [PV, div_le_one (by positivity), valCount]
  refine (Nat.cast_le.2 (card_le_univ _)).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [pow_add]; push_cast; ring
theorem prod_padded (z : Vec 5 ℤ) :
    ∏ k ∈ range 2816, PV (if k / 256 < 5 then B else silent) ((padded z).getD k 0) ≤ ∏ i, PV B (z i) := by
  rw [show 2816 = 1280 + 1536 from rfl, prod_range_add, prod_range]
  refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => Hop.PV_nonneg _ _)
    (prod_le_one₀ (fun _ _ => Hop.PV_nonneg _ _) fun _ _ => PV_le_one _ _)).trans_eq (prod_congr rfl fun i _ => ?_)
  rw [if_pos (by omega), padded, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
end First
open First

theorem firstLe : FirstLe := fun B => by
  rw [firstLaw_eq, lawOn_eq]
  refine ⟨(map_le_count _ _ (fun ω => (sampleVec (strs ω) B silent).2 = true) fun ω h => none_wider B _ h).trans
    (ENNReal.ofReal_le_ofReal ?_), fun z => (map_le_count _ _ (fun ω => sampleVec (strs ω) B silent = (padded z, false))
      fun ω h => sampleVec_wider B _ h).trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;> rw [Hop.card_strings] <;> push_cast
  · refine (vec_le _ _).2.trans (void_lt.le.trans (le_of_eq ?_))
    unfold void; norm_num
  · exact ((vec_le _ _).1 _).trans (prod_padded B z)
end Ogive.Ints
