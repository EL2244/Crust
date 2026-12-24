import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # Sums of words modulo 2^n and P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Codes
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The vector of c values that some words give, and the number of these words. -/
def ofWide : Ring → ℕ → List ℕ → Vec
  | .Z n, _, l => numbersOf n.val l
  | .L n, c, l => .two n.val (wholeL n.val c l)
  | .P, _, l => .big (l.map Nat.cast)
  | .Large, _, l => .large (l.map Nat.cast)
  | .Large6, c, l => wholeLarge c l
  | _, c, l => wholeSix c l
def wideLen : Ring → ℕ → ℕ
  | .L _, c => 256 * c
  | .Six, c | .Large6, c => 6 * c
  | _, c => c
def addMod (M : ℕ) (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + y) % M) a b
theorem addMod_get {M : ℕ} {a b : List ℕ} (h : a.length = b.length) (i : ℕ) : (addMod M a b)[i]! = (a[i]! + b[i]!) % M := by
  by_cases hi : i < a.length
  · simp [addMod, hi, h ▸ hi]
  · simp [addMod, hi, h ▸ hi]
theorem addMod_drop (M : ℕ) (a b : List ℕ) (k : ℕ) : (addMod M a b).drop k = addMod M (a.drop k) (b.drop k) := List.drop_zipWith
theorem cast_mod_P (x : ℕ) : ((x % wideP : ℕ) : Six) = x := by rw [← inSix_nat, ← inSix_nat, ZMod.natCast_mod]
theorem ofZ_add (n : Usize) (hn : n.val ≤ 64) (c : ℕ) (a b : List ℕ) :
    ofWide (.Z n) c (addMod (2 ^ 64) a b) = (ofWide (.Z n) c a).add (ofWide (.Z n) c b) := by
  simp only [ofWide, numbersOf_eq, Vec.add, map_readAt_self, addMod, List.map_zipWith, List.zipWith_map, cast_mod_pow (two_pow_L hn),
    Nat.cast_add]
theorem ofL_add (n : Usize) (hn : n.val ≤ 64) (c : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    ofWide (.L n) c (addMod (2 ^ 64) a b) = (ofWide (.L n) c a).add (ofWide (.L n) c b) := by
  simp only [ofWide, Vec.add, map_readAt_self, wholeL, zip_range]
  refine congrArg (Vec.two n.val) (List.map_congr_left fun i _ => ?_)
  rw [along, along, along, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [addMod_get h, cast_mod_pow (two_pow_L hn), Nat.cast_add, add_mul]
theorem ofP_add (c : ℕ) (a b : List ℕ) : ofWide .P c (addMod wideP a b) = (ofWide .P c a).add (ofWide .P c b) := by
  simp only [ofWide, Vec.add, addMod, List.map_zipWith, List.zipWith_map, ZMod.natCast_mod, Nat.cast_add]
theorem ofSix_add (c : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    ofWide .Six c (addMod wideP a b) = (ofWide .Six c a).add (ofWide .Six c b) := by
  simp only [ofWide, wholeSix, Vec.add, zip_range]
  refine congrArg Vec.six (List.map_congr_left fun i _ => ?_)
  rw [addMod_drop, sixFrom, sixFrom, sixFrom, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [addMod_get (by simp [h]), cast_mod_P, Nat.cast_add, add_mul]
theorem ofLarge_add (c : ℕ) (a b : List ℕ) : ofWide .Large c (addMod Large.P a b) = (ofWide .Large c a).add (ofWide .Large c b) := by
  simp only [ofWide, Vec.add, addMod, List.map_zipWith, List.zipWith_map, ZMod.natCast_mod, Nat.cast_add]
theorem cast_mod_large (x : ℕ) : ((x % Large.P : ℕ) : Large.Six) = x := by rw [← Large.inSix_nat, ← Large.inSix_nat, ZMod.natCast_mod]
theorem ofLarge6_add (c : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    ofWide .Large6 c (addMod Large.P a b) = (ofWide .Large6 c a).add (ofWide .Large6 c b) := by
  simp only [ofWide, wholeLarge, Vec.add, zip_range]
  refine congrArg Vec.large6 (List.map_congr_left fun i _ => ?_)
  rw [addMod_drop, Large.sixFrom, Large.sixFrom, Large.sixFrom, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [addMod_get (by simp [h]), cast_mod_large, Nat.cast_add, add_mul]
theorem zeros_get (n i : ℕ) : (List.replicate n 0)[i]! = 0 := by by_cases h : i < n <;> simp [h]
theorem ofWide_zeros {ring : Ring} (h : WideRing ring) (c : ℕ) : ofWide ring c (List.replicate (wideLen ring c) 0) = .zero ring c := by
  rcases h with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl
  · simp [ofWide, wideLen, numbersOf_eq, Vec.zero]
  · simp only [ofWide, wholeL, Vec.zero, zeros_get, along, Nat.cast_zero, zero_mul, Finset.sum_const_zero, List.map_const', List.length_range]
  · simp [ofWide, wideLen, Vec.zero]
  · simp only [ofWide, wholeSix, Vec.zero, List.drop_replicate, sixFrom, zeros_get, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      List.map_const', List.length_range]
  · simp [ofWide, wideLen, Vec.zero]
  · simp only [ofWide, wholeLarge, Vec.zero, List.drop_replicate, Large.sixFrom, zeros_get, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      List.map_const', List.length_range]
theorem mod_get (M : ℕ) (l : List ℕ) (i : ℕ) : (l.map (· % M))[i]! = l[i]! % M := by by_cases h : i < l.length <;> simp [h]
theorem ofZ_mod (n : Usize) (c : ℕ) (l : List ℕ) : ofWide (.Z n) c (l.map (· % 2 ^ n.val)) = ofWide (.Z n) c l := by
  simp only [ofWide, numbersOf_eq, List.map_map, Function.comp_def, cast_mod_pow (two_pow_L le_rfl)]
theorem ofL_mod (n : Usize) (c : ℕ) (l : List ℕ) : ofWide (.L n) c (l.map (· % 2 ^ n.val)) = ofWide (.L n) c l := by
  simp only [ofWide, wholeL, mod_get, along_mod (two_pow_L le_rfl)]
theorem decode_Z (n : Usize) (c b) : decode (.Z n) c b = (unpack n.val c b).map (ofWide (.Z n) c) := rfl
theorem decode_L (n : Usize) (c b) : decode (.L n) c b = (unpack n.val (256 * c) b).map (ofWide (.L n) c) := rfl
theorem decode_P' (c b) : decode .P c b = (unpackPrimes false c b).map (ofWide .P c) := decode_P c b
theorem decode_Six (c b) : decode .Six c b = (unpackPrimes true c b).map (ofWide .Six c) := rfl
theorem decode_Large' (c b) : decode .Large c b = (Large.unpackP c b).map (ofWide .Large c) := decode_Large c b
theorem decode_Large6 (c b) : decode .Large6 c b = (Large.unpackP (6 * c) b).map (ofWide .Large6 c) := rfl
theorem mods_lt (n : ℕ) (l : List ℕ) : ∀ x ∈ l.map (· % 2 ^ n), x < 2 ^ n := fun x hx => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

end Refine.SeedEngine.Batch.Proof.Codes
