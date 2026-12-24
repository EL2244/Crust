import Refine.MoulinMajorityFull.Proof.FipsEval
import Refine.MoulinMajorityFull.Proof.FipsSig
import Refine.MoulinMajorityFull.Proof.PartyWords
import Shared.Games.Signatures.BytesOne
open Shared.GamesMoulin.Strong MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Shared.Games.Strong Moulin.Proof Common

namespace Values
theorem integer_eq (d : Bytes) : integer d = Nat.ofDigits 256 (d.map Fin.val) := by
  induction d with
  | nil => rfl
  | cons b d ih => rw [List.map_cons, Nat.ofDigits_cons, ← ih]; rfl
variable {d : Bytes}
theorem ends_eq (r : ℕ) : Sig'.ends d r = lastH' (d.drop 3248) r := by
  simp only [Sig'.ends, lastH', byte', List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 3248 + (55 + r) = 3303 + r by omega]
theorem from_eq (r : ℕ) : Sig'.from d r = firstH' (d.drop 3248) r := by simp only [Sig'.from, firstH', ends_eq]
theorem places_eq (h : d.length = 3309) : Sig'.places d = (List.range 55).map (byte' (d.drop 3248)) :=
  List.ext_getElem (by simp [Sig'.places, h]) fun i _ hi => by
    have : i < (d.drop 3248).length := by simp at hi; simp; omega
    simp [Sig'.places, byte', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem stretch (f : ℕ → ℕ) {a b : ℕ} (h : b ≤ 55) : (((List.range 55).map f).take b).drop a = (List.range' a (b - a)).map f :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp
theorem mem_stretch (f : ℕ → ℕ) (a b x : ℕ) : x ∈ (List.range' a (b - a)).map f ↔ ∃ j, a ≤ j ∧ j < b ∧ f j = x := by
  simp only [List.mem_map, List.mem_range'_1]
  exact exists_congr fun j => ⟨fun h => ⟨h.1.1, by omega, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2.2⟩⟩
theorem rising_stretch (f : ℕ → ℕ) (a b : ℕ) :
    ((List.range' a (b - a)).map f).Pairwise (· < ·) ↔ ∀ j, a < j → j < b → f (j - 1) < f j := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  simp only [List.length_map, List.length_range', List.getElem_map, List.getElem_range', one_mul]
  refine ⟨fun h j h1 h2 => ?_, fun h i hi => h (a + (i + 1)) (by omega) (by omega)⟩
  have := h (j - 1 - a) (by omega)
  rwa [show a + (j - 1 - a) = j - 1 by omega, show a + (j - 1 - a + 1) = j by omega] at this
theorem own_eq (h : d.length = 3309) {r : ℕ} (e : lastH' (d.drop 3248) r ≤ 55) : Sig'.own d r =
    (List.range' (firstH' (d.drop 3248) r) (lastH' (d.drop 3248) r - firstH' (d.drop 3248) r)).map (byte' (d.drop 3248)) := by
  rw [Sig'.own, places_eq h, ends_eq, from_eq, stretch _ e]
theorem z_eq (i : Fin (5 * 256)) : (Sig'.z d i : Fq) = unpackZ ((d.drop 48).take 3200) i := by
  rw [Sig'.z, unpackZ, integer_eq, Int.cast_sub, Int.cast_natCast, show ((2 ^ 19 : ℤ) : Fq) = 524288 by norm_num]
theorem z_small : size (centred (unpackZ ((d.drop 48).take 3200))) < 524288 - 196 ↔ ∀ i < 1280, |Sig'.z d i| < 2 ^ 19 - 196 := by
  rw [size, Finset.sup_lt_iff (by decide)]
  have e (i : Fin (5 * 256)) : centred (unpackZ ((d.drop 48).take 3200)) i = Sig'.z d i := by
    rw [centred, ← z_eq]
    have := Nat.mod_lt (integer ((d.drop 48).take 3200) / 2 ^ (20 * i.val)) (by positivity : 2 ^ 20 > 0)
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl, Sig'.z]
    constructor <;> omega
  simp only [e, Finset.mem_univ, forall_prop_of_true]
  exact ⟨fun h i hi => by have := h ⟨i, hi⟩; dsimp only at this; rw [Int.abs_eq_natAbs]; omega,
    fun h i => by have := h i i.2; rw [Int.abs_eq_natAbs] at this; omega⟩
theorem formed_iff : Sig'.Formed d ↔ d.length = 3309 ∧ Tests' (d.drop 3248) true true ∧ ∀ i < 1280, |Sig'.z d i| < 2 ^ 19 - 196 := by
  refine and_congr_right fun h => ?_
  rw [← and_assoc]
  refine and_congr_left fun _ => ?_
  simp only [Tests', forall_prop_of_true, ends_eq, from_eq]
  have pad (e : lastH' (d.drop 3248) 5 ≤ 55) : (∀ b ∈ (Sig'.places d).drop (lastH' (d.drop 3248) 5), b = 0) ↔
      ∀ j, lastH' (d.drop 3248) 5 ≤ j → j < 55 → byte' (d.drop 3248) j = 0 := by
    rw [places_eq h, ← List.take_of_length_le (l := List.map _ _) (i := 55) (by simp), stretch _ le_rfl]
    simp only [mem_stretch]
    exact ⟨fun c j h1 h2 => c _ ⟨j, h1, h2, rfl⟩, fun c b ⟨j, h1, h2, e⟩ => e ▸ c j h1 h2⟩
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => ⟨(a i hi).1, (a i hi).2.1⟩, fun i hi => (rising_stretch ..).1 (own_eq h (a i hi).2.1 ▸ (a i hi).2.2),
      (pad (a 5 (by decide)).2.1).1 b⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun i hi => ⟨(a i hi).1, (a i hi).2, own_eq h (a i hi).2 ▸ (rising_stretch ..).2 (b i hi)⟩, (pad (a 5 (by decide)).2).2 c⟩
end Values
open Refine.MoulinMajorityFull.Values

theorem readSig_eq (d : Bytes) : readSig d = (sigOf d).filter fun s => size (centred s.z) < 524288 - 196 := by
  rw [readSig, sigOf, sigDecode_form, unpackH_eq']
  by_cases h : d.length = 3309
  swap
  · rw [if_neg fun c => h c.1, if_neg h]; rfl
  by_cases t : Tests' (d.drop 3248) true true
  swap
  · rw [if_neg fun c => t (formed_iff.1 c).2.1, if_pos h, if_neg t]; rfl
  rw [if_pos h, if_pos t, Option.map_some, Option.filter_some]
  simp only [decide_eq_true_eq, z_small, formed_iff, h, t, true_and]
  refine if_congr Iff.rfl (congrArg some (congr (congrArg _ (funext z_eq)) (funext fun c => ?_))) rfl
  rw [own_eq h (t.1 _ c.divNat.isLt).2, marks', decide_eq_decide, mem_stretch]
theorem verifies_iff (X : Tables) (pk : PK) (m : Bytes) (s : Sig) :
    Verifies X pk m s ↔ Fips.Accepts X.H pk (Fips.muOf X.H pk m) s := Fips.fixed_verify X pk m s
theorem words_verifies (X : Tables) (x : Approvals.Report) (m c : Bytes) : Words.verifies X x m c ↔
    ∃ s ∈ sigOf c, Fips.Accepts X.H (Words.pkOf X x) (Fips.muOf X.H (Words.pkOf X x) m) s := by
  simp only [Words.verifies, readSig_eq, verifies_iff, Option.mem_def, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact exists_congr fun s => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
end Refine.MoulinMajorityFull
