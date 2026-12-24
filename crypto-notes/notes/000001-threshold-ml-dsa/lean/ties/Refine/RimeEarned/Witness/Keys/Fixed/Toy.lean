import Refine.RimeEarned.Witness.Keys.Tools
import Refine.RimeEarned.Witness.Keys.Sample
/-! # Toy functions for key generation at row 1 -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Fixed
open Classical Rust Fips204 Finset RimeCapped FixedSet
open Rime (ascii xorBytes)
open Rime.Lemmas.Sampler (blk)
open Basics (ascii_append)
set_option maxRecDepth 100000

/-- SHAKE256 repeats the last byte of its input under the head of identity keys. F is 255 in one of five blocks of a piece, so that
no lane ties, and gives one fixed value to each sample of the key check. All other values are zero, and all tests pass. -/
def toy : Fns where
  shake x := if x[12]? = some 105 then fun _ => x.getLastD 0 else fun _ => 0
  labelled _ _ _ := 0
  F _ p c _ i := if p = 7 ∧ c % 5 = 1 then 255 else if p = 19 then termBytes.getD i 0 else 0
  identity k := List.replicate 2592 (k.headD 0)
  sign _ _ _ _ := some (Z 4627)
  verify _ _ _ _ := true
  stock _ _ _ _ := true
  ek _ := Z 1568
  valid _ := true
  enc _ _ := (Z 1568, Z 32)
  dec _ _ := Z 32
  wide _ _ _ := 0
theorem sized : Sized toy :=
  ⟨fun _ => by simp only [toy, List.length_replicate, le_refl], fun _ _ _ _ _ h => by cases h; exact Z_length _,
    fun _ => Z_length _, fun _ _ => ⟨Z_length _, Z_length _⟩, fun _ _ => Z_length _⟩

theorem headed_zero (s : String) (h : 12 < (ascii s).length ∧ (ascii s)[12]? ≠ some 105) (l : List Bytes) (n : ℕ) :
    toy.headed s l n = Z n := by
  rw [RimeCapped.Fns.headed, List.append_assoc, toy]
  dsimp only
  rw [List.getElem?_append_left h.1, if_neg h.2, first_const, Z_eq]
@[simp] theorem HR_zero (P : Params) (t : String) (l : List Bytes) (n : ℕ) : toy.HR P t l n = Z n := by
  have : ∀ s ∈ ["rime/earned-65/", "rime/earned-87/"], (ascii s).length = 15 ∧ (ascii s)[12]? ≠ some 105 := by decide +kernel
  obtain ⟨a, b⟩ := this (if P.k = 6 then "rime/earned-65/" else "rime/earned-87/") (by split <;> simp)
  refine headed_zero _ ⟨?_, ?_⟩ l n
  · rw [ascii_append, List.length_append]; omega
  · rw [ascii_append, List.getElem?_append_left (by omega)]; exact b
theorem HK_zero (t : String) (h : 0 < (ascii t).length ∧ (ascii t)[0]? ≠ some 105) (l : List Bytes) (n : ℕ) : toy.HK t l n = Z n := by
  have : (ascii "rime/keygen/").length = 12 := by decide +kernel
  refine headed_zero _ ⟨?_, ?_⟩ l n
  · rw [ascii_append, List.length_append]; omega
  · rw [ascii_append, List.getElem?_append_right this.le, this]; exact h.2
@[simp] theorem HK_description (l : List Bytes) (n : ℕ) : toy.HK "description" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_run (l : List Bytes) (n : ℕ) : toy.HK "run" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_draw (l : List Bytes) (n : ℕ) : toy.HK "draw" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_entry (l : List Bytes) (n : ℕ) : toy.HK "entry" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_view (l : List Bytes) (n : ℕ) : toy.HK "view" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_round (l : List Bytes) (n : ℕ) : toy.HK "round" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_pair (l : List Bytes) (n : ℕ) : toy.HK "pair" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_tag (l : List Bytes) (n : ℕ) : toy.HK "tag" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_give (l : List Bytes) (n : ℕ) : toy.HK "give" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_group (l : List Bytes) (n : ℕ) : toy.HK "group" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_public (l : List Bytes) (n : ℕ) : toy.HK "public" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_certify (l : List Bytes) (n : ℕ) : toy.HK "certify" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_mac (l : List Bytes) (n : ℕ) : toy.HK "mac" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem HK_box (l : List Bytes) (n : ℕ) : toy.HK "box" l n = Z n := HK_zero _ (by decide +kernel) l n
@[simp] theorem H_zero (t : String) (l : List Bytes) (n : ℕ) : toy.H t l n = Z n := (first_const 0 n).trans (Z_eq n)
theorem block_zero (k : Bytes) {p : ℕ} (c : ℕ) (h : p ≠ 7 ∧ p ≠ 19) (l : Bytes) : toy.block k p c l = Z 136 := by
  rw [← Z_eq, ← first_const]; simp only [RimeCapped.Fns.block, toy, h.1, h.2, false_and, if_false]
/-- The seed and the identity key of party i. -/
def seed (i : ℕ) : Bytes := List.replicate 32 (.ofNat 256 i)
def key (i : ℕ) : Bytes := List.replicate 2592 (.ofNat 256 i)
theorem HK_identity (i : ℕ) : toy.HK "identity" [seed i] 32 = seed i := by
  have : 12 < (ascii ("rime/keygen/" ++ "identity")).length ∧ (ascii ("rime/keygen/" ++ "identity"))[12]? = some 105 := by decide +kernel
  rw [RimeCapped.Fns.HK, RimeCapped.Fns.headed, List.append_assoc, toy]
  dsimp only
  rw [List.getElem?_append_left this.1, if_pos this.2, first_const, seed]
  simp [framed, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_replicate]
theorem seed_ne : ∀ i ∈ List.range' 1 9, seed i ≠ List.replicate 32 0 := by decide +kernel
theorem identityKey_seed {i : ℕ} (h : i ∈ List.range' 1 9) : FixedSet.identityKey toy (seed i) = .ok (key i) := by
  rw [FixedSet.identityKey, HK_identity, need_pos (seed_ne i h)]
  show (need ((key i).length = 2592) _ >>= fun _ => pure (key i)) = _
  rw [need_pos (by simp only [key, List.length_replicate])]; rfl
@[simp] theorem identitySign_toy (s : Bytes) (c : String) (m r : Bytes) : FixedSet.identitySign toy s c m r = .ok (Z 4627) := rfl
@[simp] theorem signed_toy (d : FixedSet.Description) (j : ℕ) (c : String) (m s : Bytes) : d.Signed toy j c m s := rfl
@[simp] theorem keyId_toy (P : Params) (k s : Bytes) (i l : ℕ) : FixedSet.keyId toy P k s i l = Z 64 := by simp [FixedSet.keyId, block_zero]
@[simp] theorem ownKey_toy (P : Params) (r : Bytes) : FixedSet.ownKey toy P r = Z 32 := by simp [FixedSet.ownKey]
@[simp] theorem keyName_toy (a b c : Bytes) : keyName toy a b c = Z 64 := by simp [keyName]
@[simp] theorem pairKey_toy (P : Params) (a : Bytes) : FixedSet.pairKey toy P a = Z 32 := by simp [FixedSet.pairKey]
@[simp] theorem tag_toy (a : Bytes) : tag toy a = Z 64 := by simp [tag]

/-! ## The row, the piece and the samples -/
def one : Row := rows[0]'(by decide)
@[simp] theorem one_T : one.T = 9 := rfl
@[simp] theorem one_image : imageLen one = 4416 := rfl
def lit (p : ℕ) : Bool := decide (1088 ≤ p ∧ p < 2176)
theorem lanes : (∀ g < 44, Gauss.tied 44 lit (if g < 4 * 5 then blk one.X1 1 else blk one.X2 1) g = false) ∧
    (∀ g < 20, Gauss.lane 44 lit (blk one.X1 1) g (fun _ => false) = -1098) ∧
    ∀ g < 24, Gauss.lane 44 lit (blk one.X2 1) (4 * 5 + g) (fun _ => false) = -609 := by decide +kernel
theorem piece_toy (k sid U : Bytes) (r : ℕ) : ∃ x, FixedSet.piece toy one k sid U r = some x ∧
    ∀ p < 2816, x p = if p < 1280 then -1098 else -609 := by
  have key := lanes
  unfold FixedSet.piece FixedSet.Sample
  rw [show one.l = 5 from rfl, show one.k = 6 from rfl]
  extract_lets per B₁ B₂ X
  have eX (i : ℕ) (hi : i < 64) : X i = lit := funext fun p => by
    simp only [X, per, toy, lit, true_and, Nat.reduceEqDiff, if_false, hi]
    by_cases c : 1088 ≤ p ∧ p < 2176
    · rw [if_pos (by omega), decide_eq_true (by omega), decide_eq_true c]
      have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
      exact this _ (Nat.mod_lt _ (by decide))
    · rw [decide_eq_false c]
      by_cases d : p < 1088 * ((5 + 6) / 2)
      · rw [if_neg (by omega)]; simp
      · rw [decide_eq_false d]; rfl
  change (∀ g < 44, Gauss.tied _ _ (if g < 4 * 5 then B₁ else B₂) g = false) ∧ (∀ g < 20, Gauss.lane _ _ B₁ g _ = _) ∧
    ∀ g < 24, Gauss.lane _ _ B₂ _ _ = _ at key
  clear_value X B₁ B₂
  have f : Gauss.fails 5 6 X B₁ B₂ = false := List.any_eq_false.2 fun i hi => by
    rw [eX i (List.mem_range.1 hi), List.filter_eq_nil_iff.2 fun g hg => by
      rw [Bool.not_eq_true]; exact key.1 g (List.mem_range.1 hg)]
    decide
  refine ⟨_, if_neg (by rw [f]; decide), fun p hp => ?_⟩
  have e := eX (p % 256 % 64) (Nat.mod_lt _ (by norm_num))
  split
  · rw [Gauss.first, e, ← key.2.1 (4 * (p / 256) + p % 256 / 64) (by omega)]
    congr 1; funext r
    exact decide_eq_false (by omega)
  · rw [Gauss.second, e, ← key.2.2 (4 * (p / 256 - 5) + p % 256 / 64) (by omega)]
    congr 1; funext r
    exact decide_eq_false (by omega)
theorem short {x : ℕ → ℤ} (h : ∀ p < 2816, x p = if p < 1280 then -1098 else -609) : FixedSet.Short one x := by
  have a (p) (hp : p < 1280) : x p = -1098 := by rw [h p (by omega), if_pos hp]
  have b (p) (hp : p < 1536) : x (1280 + p) = -609 := by rw [h _ (by omega), if_neg (by omega)]
  rw [FixedSet.Short, show 256 * one.l = 1280 from rfl, show one.nP = 1536 from rfl]
  refine ⟨fun p hp => by rw [a p hp]; decide, fun p hp => by rw [b p hp]; decide, ?_⟩
  have s₁ : ∑ p ∈ range 1280, x p ^ 2 = ∑ _p ∈ range 1280, (-1098 : ℤ) ^ 2 := sum_congr rfl fun p hp => by rw [a p (mem_range.1 hp)]
  have s₂ : ∑ p ∈ range 1536, x (1280 + p) ^ 2 = ∑ _p ∈ range 1536, (-609 : ℤ) ^ 2 :=
    sum_congr rfl fun p hp => by rw [b p (mem_range.1 hp)]
  rw [s₁, s₂, sum_const, sum_const, card_range, card_range]
  decide +kernel
theorem no_hits {x : ℕ → ℤ} (hx : ∀ p < 2816, x p = if p < 1280 then -1098 else -609) (k l : Bytes) (a e z : ℕ) :
    hits toy one x k l a e z = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ h => ?_)
  obtain ⟨I, hI⟩ := sample_some (φ := toy) (ρ := one) rfl rfl rfl le_rfl le_rfl (fun _ _ _ => by simp [RimeCapped.Fns.block, toy])
    fun _ _ _ => (block_zero _ _ (by decide) _).trans (Z_eq _).symm
  have lo := h _ (hI k l s)
  have hi := energy_le one rfl rfl (by decide) hx I
  have : (0 : ℤ) ≤ z * one.dl := by positivity
  have top : (one.b1 * ((-1098) ^ 2 * (5 * 1228)) + one.bB * (-609) ^ 2 * (6 * 1228) : ℤ) ≤ 2 ^ 36 * one.lv := by decide +kernel
  dsimp only at lo
  linarith
end Refine.RimeEarned.Witness.Keys.Fixed
