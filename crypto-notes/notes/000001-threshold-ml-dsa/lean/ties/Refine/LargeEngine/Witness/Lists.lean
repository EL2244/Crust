import Refine.LargeEngine.Witness.Onward
import Refine.LargeEngine.Proof.Relay
/-! # Lists of zeros -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.keys (Keys)
open large_engine.points (Terms)
open large_engine.program (Plan)
open large_engine.list (Part)
open Common (Bytes)
open Proof

theorem mapM_const {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α}, (∀ a ∈ l, f a = some b) → l.mapM f = some (List.replicate l.length b)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_const fun x hx => h x (by simp [hx])]; rfl
theorem flat_zeros {α : Type} (f : α → ℕ) : ∀ l : List α, (l.flatMap fun a => zeros (f a)) = zeros (l.map f).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, flat_zeros f l]; simp [zeros]
theorem gridOf_zeros (planes count : ℕ) : gridOf .Bit 1 planes count (zeros (planes * ((count * 1 + 7) / 8))) = some (.zero planes count) := by
  have z : ∀ n, number (zeros n) = 0 := fun n => number_zeros [] n
  rw [gridOf, if_pos (by simp [zeros]), mapM_const (b := List.replicate count 0) fun c hc => ?_]
  · simp only [Grid.ofLists, Grid.zero, Option.map_eq_map, Option.map_some, List.length_replicate, List.length_range, Option.some.injEq,
      Grid.mk.injEq, true_and]
    funext c i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp [List.getElem?_replicate]
    split <;> rfl
  · have := Nat.mul_le_mul_right ((count * 1 + 7) / 8) (List.mem_range.1 hc)
    rw [Nat.succ_mul] at this
    rw [show ((zeros (planes * ((count * 1 + 7) / 8))).drop (c * ((count * 1 + 7) / 8))).take ((count * 1 + 7) / 8) = zeros ((count * 1 + 7) / 8) by
      simp only [zeros, List.drop_replicate, List.take_replicate]; congr 1; omega]
    show unpack _ _ _ = _
    rw [unpack, z, if_pos ⟨by simp [zeros], by positivity⟩]
    simp [split]
/-- A part on bits with 32 lanes, which enough holders send. -/
def Plain (t : Terms) (p : Part) : Prop := p.ring = .Bit ∧ p.count.val = 32 ∧ p.degree.val + 1 + t.f.val ≤ t.n.val
/-- Vectors of zeros. -/
def blank (n planes count : ℕ) : List Vector := List.replicate n (some (.Bit, .zero planes count))
theorem openParts_zeros {t : Terms} : ∀ l : List Part, (∀ p ∈ l, Plain t p) → openParts t l (zeros (handedBytes l)) =
    .ok (blank l.length (t.slots.val * 8) 32, fun _ => (blank l.length 8 32).flatMap Vector.bytes)
  | [], _ => rfl
  | p :: l, h => by
    obtain ⟨a, b, c⟩ := h p (by simp)
    have : openPart t p (zeros ((p.degree.val + 1) * partBytes p)) =
        .ok (some (.Bit, .zero (t.slots.val * 8) 32), fun _ => (Grid.zero 8 32).bytes .Bit 1) := by
      simp only [openPart, partBytes, a, b, coords, bitsOf]
      rw [if_neg (by omega), ← Nat.mul_assoc, gridOf_zeros]
      simp [orElse, Except.map, Grid.rows, Grid.zero, Mat.times]
    rw [openParts, show (zeros (handedBytes (p :: l))).take _ = zeros ((p.degree.val + 1) * partBytes p) by simp [zeros, handedBytes],
      show (zeros (handedBytes (p :: l))).drop _ = zeros (handedBytes l) by simp [zeros, handedBytes], this,
      openParts_zeros l fun x hx => h x (by simp [hx])]
    rfl
theorem handed_zeros {t : Terms} {l : List Part} (h : ∀ p ∈ l, Plain t p) {a : ℕ} (ha : ownBytes l ≤ a) :
    handed t.n.val l (List.replicate t.n.val (zeros a)) = zeros (handedBytes l) := by
  rw [handed, handedBytes, ← map_fst, ← flat_zeros]
  refine List.flatMap_congr fun p hp => ?_
  obtain ⟨hi, e⟩ := List.mem_zipIdx' (x := p.1) (i := p.2) hp
  have d := (h _ (List.fst_mem_of_mem_zipIdx hp)).2.2
  have b : ownBytes (l.take p.2) + partBytes p.1 ≤ a := by
    have := (((List.take_sublist (p.2 + 1) l).map partBytes).sum_le_sum fun _ _ => Nat.zero_le _).trans ha
    rw [List.take_succ_eq_append_getElem hi, ← e] at this
    simpa [ownBytes] using this
  rw [Nat.min_eq_right (by omega), List.flatMap_congr (g := fun _ => zeros (partBytes p.1)) fun j hj => by
    have := List.mem_range.1 hj
    simp [zeros, show j < t.n.val by omega]; omega, flat_zeros]
  simp
variable [W : Fact Words64]
theorem parts_plain {P : Plan} (hP : Formed P) (bits : OnBits P) (σ : places.Stage) : ∀ p ∈ partsAt P σ, Plain P.terms p := fun p hp => by
  have := hP.terms.small
  have := hP.terms.majority
  have := hP.terms.slots.1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
  have e := tests_bit hP bits T (List.mem_filter.1 hT).1
  have : (if σ = .Form then deg P.terms else P.terms.f.val) ≤ deg P.terms := by unfold deg; split <;> omega
  refine ⟨e, by rw [e]; exact Build.word_val (by simp [degreeOf, coords]), ?_⟩
  dsimp only
  rw [Build.word_val (by omega)]
  unfold deg at *; omega
theorem parts_small {P : Plan} (hP : Formed P) (bits : OnBits P) (σ : places.Stage) :
    (partsAt P σ).length ≤ 64 ∧ ownBytes (partsAt P σ) ≤ 2 ^ 20 ∧ handedBytes (partsAt P σ) ≤ 2 ^ 20 := by
  have := hP.terms.small
  have n := (Reply.parts_ok hP σ).1
  have e : ∀ p ∈ partsAt P σ, partBytes p = 32 := fun p hp => by
    obtain ⟨a, b, -⟩ := parts_plain hP bits σ p hp
    simp [partBytes, a, b, coords, bitsOf]
  refine ⟨n, (List.sum_le_card_nsmul _ 32 fun x hx => ?_).trans (by simp; omega), (List.sum_le_card_nsmul _ (2 ^ 13) fun x hx => ?_).trans (by simp; omega)⟩
  all_goals
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := (parts_plain hP bits σ p hp).2.2
    rw [e p hp]
    try omega
/-- Some reply opens a list of zeros. -/
theorem list_taken {P : Plan} (hP : Formed P) (bits : OnBits P) (σ : places.Stage) {k : Keys} (hk : k.terms = P.terms) (ν : Bytes) :
    ∃ b : Bytes, b.length = handedBytes (partsAt P σ) + 32 ∧ listTaken k ν (partsAt P σ) (blank (partsAt P σ).length 8 32) b =
      .ok (blank (partsAt P σ).length (P.terms.slots.val * 8) 32) := by
  have len : ∀ f : ℕ → Bytes, (xorAll ((others k.terms.n.val k.me.val).map fun j => listMac k ν j k.me.val (f j))).length = 32 := fun f =>
    List.foldlRecOn (motive := fun x : Bytes => x.length = 32) _ _ (by simp [zeros]) fun a ha b hb => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
      simp [xorBytes, ha, listMac, Pairs.short_length]
  have z : (zeros (handedBytes (partsAt P σ))).length = handedBytes (partsAt P σ) := by simp [zeros]
  refine ⟨zeros (handedBytes (partsAt P σ)) ++ xorAll ((others k.terms.n.val k.me.val).map fun j =>
    listMac k ν j k.me.val ((blank (partsAt P σ).length 8 32).flatMap Vector.bytes)), by rw [List.length_append, z, len], ?_⟩
  rw [listTaken, if_neg (by rw [List.length_append, z, len]; simp), List.take_left' z, List.drop_left' z,
    openParts_zeros _ (hk ▸ parts_plain hP bits σ), hk]
  exact if_pos ⟨rfl, rfl⟩

end Refine.LargeEngine.Reached
