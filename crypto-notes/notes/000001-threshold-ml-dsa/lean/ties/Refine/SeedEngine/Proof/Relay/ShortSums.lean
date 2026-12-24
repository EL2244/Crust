import Refine.SeedEngine.Proof.Relay.WideSums
import Refine.SeedEngine.Proof.Short
/-! # Sums of words modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Codes
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The vector of c values that some residues modulo p give, and the number of these residues. -/
def ofShort : Ring → ℕ → List ℕ → Vec
  | .Short, _, l => .ten (l.map Nat.cast)
  | _, c, l => .p26 (pList c l)
def shortLen : Ring → ℕ → ℕ
  | .Short, c => c
  | _, c => 26 * c
theorem shortLen_le (ring : Ring) (c : ℕ) : shortLen ring c ≤ 26 * c := by unfold shortLen; split <;> omega
theorem pOf_get {l : List ℕ} {n : ℕ} (h : l.length ≤ n) : pOf l = ∑ i ∈ Finset.range n, ((l[i]! : ℕ) : P26) * genP ^ i := by
  rw [pOf_eq]
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun i _ hi => ?_
  rw [getElem!_neg l i (by simpa using hi)]; simp
theorem ofShort_add {ring : Ring} (hr : ShortRing ring) (c : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    ofShort ring c (addMod 1021 a b) = (ofShort ring c a).add (ofShort ring c b) := by
  rcases hr with rfl | rfl
  · simp only [ofShort, Vec.add, addMod, List.map_zipWith, List.zipWith_map, ZMod.natCast_mod, Nat.cast_add]
  · simp only [ofShort, pList, Vec.add, zip_range]
    refine congrArg Vec.p26 (List.map_congr_left fun i _ => ?_)
    have e : ((addMod 1021 a b).drop (26 * i)).take 26 = addMod 1021 ((a.drop (26 * i)).take 26) ((b.drop (26 * i)).take 26) := by
      rw [addMod_drop]; exact List.take_zipWith
    rw [e, pOf_get (n := 26) (by simp [addMod]), pOf_get (n := 26) (by simp), pOf_get (n := 26) (by simp), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [addMod_get (by simp [h]), cast_mod_p, Nat.cast_add, add_mul]
theorem ofShort_zeros {ring : Ring} (h : ShortRing ring) (c : ℕ) : ofShort ring c (List.replicate (shortLen ring c) 0) = .zero ring c := by
  rcases h with rfl | rfl
  · simp [ofShort, shortLen, Vec.zero]
  · simp only [ofShort, pList, Vec.zero, List.drop_replicate, List.take_replicate, pOf_eq, zeros_get, Nat.cast_zero,
      zero_mul, Finset.sum_const_zero, List.map_const', List.length_range]
theorem decode_short {ring : Ring} (h : ShortRing ring) (c b) : decode ring c b = (unpackS (shortLen ring c) b).map (ofShort ring c) := by
  rcases h with rfl | rfl
  · exact decode_Short c b
  · rfl
theorem unpackS_facts {c b l} (h : unpackS c b = some l) : l.length = c ∧ ∀ x ∈ l, x < 1021 := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨(unpack_some h1).2.1, by simpa using h2⟩
theorem redS_nats {l : List U32} : RedS l ↔ ∀ x ∈ nats l, x < 1021 := by simp [RedS, nats]

end Refine.SeedEngine.Batch.Proof.Codes
