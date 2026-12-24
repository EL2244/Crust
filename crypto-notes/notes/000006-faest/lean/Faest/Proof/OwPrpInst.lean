import Faest.Proof.OwPrp
import Faest.Proof.CSOwf
/-! The FAEST one-way function is AES on `x` (and `x ⊕ 1`). -/
namespace Faest
namespace OwPrp

theorem tab_length {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]

theorem foldl_ks_length (Nk : Nat) (f : List B8 → Nat → List B8)
    (hf : ∀ k i, Nk ≤ i → k.length = 4 * i → (f k i).length = 4 * (i + 1)) (n i : Nat) (hi : Nk ≤ i)
    (k : List B8) (hk : k.length = 4 * i) : ((List.range' i n).foldl f k).length = 4 * (i + n) := by
  induction n generalizing i k with
  | zero => simpa using hk
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih (i + 1) (by omega) _ (hf k i hi hk)]; omega

theorem keyExpansion_length' {Nk R : Nat} (hN : 1 ≤ Nk) (hR : Nk ≤ 4 * (R + 1)) {key : List B8}
    (hk : key.length = 4 * Nk) : (keyExpansion Nk 4 R key).length = 16 * (R + 1) := by
  unfold keyExpansion
  rw [foldl_ks_length Nk _ _ _ Nk (Nat.le_refl _) key hk]; · omega
  intro k i hi hk
  have h1 : (word k (i - 1)).length = 4 := by simp [word, hk]; omega
  have h2 : (word k (i - Nk)).length = 4 := by simp [word, hk]; omega
  simp only [List.length_append, hk, addBytes, List.length_zipWith, h2]
  split <;> split <;> simp [rotWord, h1] <;> omega

theorem encrypt_length' {Nk R : Nat} (hN : 1 ≤ Nk) (hR : Nk ≤ 4 * (R + 1)) {key : List B8}
    (hk : key.length = 4 * Nk) (inp : List B8) :
    (encrypt 4 R (keyExpansion Nk 4 R key) inp).length = 16 := by
  simp [encrypt, addBytes, subShift, shiftRows, roundKey, keyExpansion_length' hN hR hk]
  omega

theorem ofBits_toBits_ofBytes (l : List B8) : ofBits 128 (bitsL [ofBytes 128 l]) = ofBytes 128 l := by
  simp [bitsL_cons]

theorem ofBytes_append {a b : List B8} (ha : a.length = 16) :
    ofBytes 256 (a ++ b) = ofBits 256 (bitsL [ofBytes 128 a, ofBytes 128 b]) := by
  apply bv_ext; intro i hi
  simp only [ofBytes, getLsbD_bvOfFn, getLsbD_ofBits, bitsL_cons, bitsL_nil, List.append_nil, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 128
  · rw [List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by simpa using h),
      ← List.getD_eq_getElem?_getD, toBits_getD]
    have : i / 8 < a.length := by omega
    simp [h, List.getElem?_append_left this]
  · rw [List.getD_eq_getElem?_getD (l := toBits _ ++ _), List.getElem?_append_right (by simpa using h),
      ← List.getD_eq_getElem?_getD, toBits_getD]
    have h1 : a.length ≤ i / 8 := by omega
    have h2 : i / 8 - 16 = (i - 128) / 8 := by omega
    have h3 : (i - 128) % 8 = i % 8 := by omega
    have h4 : i - 128 < 128 := by omega
    simp [List.getElem?_append_right h1, ha, h2, h3, h4]

theorem bytesOf_xor_one (x : BitVec 128) :
    bytesOf (x ^^^ BitVec.ofNat 128 1) = (bytesOf x).modify 0 (· + 1) := by
  apply List.ext_getElem
  · simp [bytesOf, tab]
  · intro i h1 h2
    have hi : i < 16 := by simpa [bytesOf, tab] using h1
    simp only [bytesOf, tab, List.getElem_modify, List.getElem_map, List.getElem_range]
    split
    · next h =>
      subst h
      show GF.mk _ = GF.mk (_ ^^^ 1)
      congr 1; apply bv_ext; intro j hj
      simp [hj, BitVec.getLsbD_one]
    · next h =>
      congr 1; apply bv_ext; intro j hj
      have : ¬ (8 * i = 0) := by omega
      simp [hj, BitVec.getLsbD_one, this]

theorem bytesOf_length {n : Nat} (x : BitVec n) : (bytesOf x).length = n / 8 := by simp [bytesOf, tab]

attribute [local irreducible] ofBytes ofBits encrypt keyExpansion bytesOf bitsL

theorem eval1 (x k : BitVec 128) :
    ofBytes 128 (OWF.eval ⟨128, false⟩ (bytesOf x) (bytesOf k)) =
      ofBits 128 (bitsL [aes 128 k (x.setWidth 128 ^^^ BitVec.ofNat 128 (0 + 0))]) := by
  rw [BitVec.setWidth_eq, show BitVec.ofNat 128 (0 + 0) = 0#128 from rfl, BitVec.xor_zero, aes_eq_encrypt (.inl rfl),
    ofBits_toBits_ofBytes, OWF.eval_eq (.inl rfl) (bytesOf_length x) (bytesOf_length k)]
  simp only [Bool.false_eq_true, ↓reduceIte, show OWF.beta ⟨128, false⟩ = 1 from rfl, tab, List.range_one,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, OWF.block, OWF.expand]
  rfl

theorem eval2 {lam : Nat} (h : lam = 192 ∨ lam = 256) (x : BitVec 128) (k : BitVec lam) :
    ofBytes 256 (OWF.eval ⟨lam, false⟩ (bytesOf x) (bytesOf k)) =
      ofBits 256 (bitsL [aes lam k (x.setWidth 128 ^^^ BitVec.ofNat 128 (0 + 0)),
        aes lam k (x.setWidth 128 ^^^ BitVec.ofNat 128 (0 + 1))]) := by
  rw [BitVec.setWidth_eq, show BitVec.ofNat 128 (0 + 0) = 0#128 from rfl, BitVec.xor_zero, aes_eq_encrypt (.inr h),
    aes_eq_encrypt (.inr h),
    Nat.zero_add, bytesOf_xor_one,
    ← ofBytes_append (encrypt_length' (by omega) (by omega) (by rw [bytesOf_length]; omega) _)]
  have hb : OWF.beta ⟨lam, false⟩ = 2 := by rcases h with rfl | rfl <;> rfl
  rw [OWF.eval_eq (p := ⟨lam, false⟩) (.inr h) (bytesOf_length x) (bytesOf_length k)]
  simp only [Bool.false_eq_true, ↓reduceIte, hb, tab, show List.range 2 = [0, 1] from rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, OWF.block, OWF.expand]
  rfl

end OwPrp

attribute [local irreducible] ofBytes ofBits aes OWF.eval bytesOf bitsL in
/-- The six FAEST parameter sets use AES on one or two blocks. -/
theorem faest_owfIsE (s : ParamSet) (hs : s.params.em = false) (T : Tables s.params) (b : Bool) :
    (faest s T b).OwfIsE s.owf.beta := by
  cases s
  case f128s | f128f => exact ⟨rfl, fun x k => OwPrp.eval1 x k⟩
  case f192s | f192f => exact ⟨rfl, fun x k => OwPrp.eval2 (.inl rfl) x k⟩
  case f256s | f256f => exact ⟨rfl, fun x k => OwPrp.eval2 (.inr rfl) x k⟩
  all_goals exact absurd hs (by decide)

/-- Key-only security of FAEST from single-key PRP security of AES. -/
theorem faest_ow_le_prp (s : ParamSet) (hs : s.params.em = false) (T : Tables s.params) (b : Bool)
    (I : PK s.params → Prog Sig.empty (BitVec s.params.lam)) {η : Rat} (hη : 0 ≤ η) :
    (faest s T b).advOW I ≤ (faest s T b).owBoundPRP s.owf.beta I η :=
  Ctx.ow_le_prp (by cases s <;> decide) (by show 2 ≤ s.params.lam; cases s <;> decide)
    (faest_owfIsE s hs T b) I hη

end Faest
