import Refine.FrazilLarge.Statement.Keys
import Refine.LargeEngine.Proof.Lanes
/-! The values that planes hold. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.LargeEngine.Proof
variable {ρ : Ring} {Self : Type} {ty : UScalarTy} {x x' : Planes Self (UScalar ty)} {g : Grid} {a n : ℕ}

@[simp] theorem seen_planes : (seen ρ x).planes = x.planes.val := rfl
@[simp] theorem seen_count : (seen ρ x).count = x.count.val := rfl
theorem seen_val (c i : ℕ) :
    (seen ρ x).val c i = lane ρ ((x.data.val.drop (c * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val)) i := rfl
theorem seen_nonneg (c i : ℕ) : 0 ≤ (seen ρ x).val c i := Int.natCast_nonneg _
theorem seen_toNat (c i : ℕ) : (((seen ρ x).val c i).toNat : ℤ) = (seen ρ x).val c i := Int.toNat_of_nonneg (seen_nonneg c i)
/-- A value is a lane of all words. -/
theorem seen_lane (c : ℕ) {i : ℕ} (hi : i < x.count.val) :
    (seen ρ x).val c i = lane ρ x.data.val (c * (per ρ * wordsFor ρ x.count.val) + i) := by
  rw [seen_val, lane_take, if_pos (hi.trans_le (le_wordsFor ρ _)), lane_drop]; congr 3; ring
/-- Outside bits, a value is a word. -/
theorem seen_word (h : ρ ≠ .Bit) (c : ℕ) {i : ℕ} (hi : i < x.count.val) :
    (seen ρ x).val c i = (x.data.val[c * x.count.val + i]!).val := by
  rw [seen_lane c hi, lane_of_ne h, per_of_ne h, wordsFor_of_ne h, Nat.one_mul, nats_getD!]
theorem holds_seen (h : Holds ρ x g) : Holds ρ x (seen ρ x) := by
  refine h.congr h.planes h.count fun c hc i hi => ?_
  rw [seen_val, h.count, Int.cast_natCast]
  exact ((h.plane c hc).inside i hi).symm
theorem shaped_of_holds (h : Holds ρ x g) : Shaped ρ x g.planes g.count := ⟨holds_seen h, h.planes, h.count⟩
theorem shaped_of_eq (h : Holds ρ x g) (hp : g.planes = a) (hc : g.count = n) : Shaped ρ x a n := hp ▸ hc ▸ shaped_of_holds h
/-- The values are the residues of any reading. -/
theorem seen_of_holds (h : Holds ρ x g) {c i : ℕ} (hc : c < g.planes) (hi : i < g.count) : (seen ρ x).val c i = g.val c i % size ρ := by
  rw [seen_val, h.count, (h.plane c hc).lane hi, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := size_pos ρ; omega))]
theorem seen_cast (h : Holds ρ x g) {c i : ℕ} (hc : c < g.planes) (hi : i < g.count) : ((seen ρ x).val c i : ZMod (size ρ)) = g.val c i := by
  rw [seen_of_holds h hc hi, ZMod.intCast_mod]
theorem seen_shown (h : Holds ρ x g) (bits : ℕ) {c : ℕ} (hc : c < g.planes) : (seen ρ x).shown ρ bits c = g.shown ρ bits c := by
  rw [h.shown hc, (holds_seen h).shown (hc.trans_eq h.planes.symm), seen_count, h.count]
theorem seen_bytes (h : Holds ρ x g) (bits : ℕ) : (seen ρ x).bytes ρ bits = g.bytes ρ bits := by
  unfold Grid.bytes
  rw [seen_planes, h.planes]
  exact List.flatMap_congr fun c hc => by rw [seen_shown h bits (List.mem_range.1 hc)]
theorem grid_bytes_length (g : Grid) (bits : ℕ) : (g.bytes ρ bits).length = g.planes * ((g.count * bits + 7) / 8) := by
  simp [Grid.bytes, pack, List.length_flatMap]

namespace Shaped
variable (h : Shaped ρ x a n)
include h
theorem holds : Holds ρ x (seen ρ x) := h.1
theorem planes : x.planes.val = a := h.2.1
theorem count : x.count.val = n := h.2.2
theorem caps : a < 2 ^ 16 ∧ n < 2 ^ 44 := h.planes ▸ h.count ▸ h.1.caps
theorem length : x.data.val.length = a * wordsFor ρ n := h.planes ▸ h.count ▸ h.1.length
theorem length_of_ne (e : ρ ≠ .Bit) : x.data.val.length = a * n := by rw [h.length, wordsFor_of_ne e]
theorem reduced : Reduced ρ x.data.val := h.1.reduced
theorem below (e : ρ ≠ .Bit) : ∀ y ∈ x.data.val, y.val < size ρ := (reduced_iff e).1 h.reduced
theorem val_lt {c : ℕ} (hc : c < a) (i : ℕ) : (seen ρ x).val c i < size ρ :=
  Int.ofNat_lt.2 ((h.1.plane c (hc.trans_eq h.planes.symm)).reduced i)
theorem word (e : ρ ≠ .Bit) (c : ℕ) {i : ℕ} (hi : i < n) : (seen ρ x).val c i = (x.data.val[c * n + i]!).val := by
  rw [seen_word e c (h.count ▸ hi), h.count]
theorem lane (c : ℕ) {i : ℕ} (hi : i < n) : (seen ρ x).val c i = lane ρ x.data.val (c * (per ρ * wordsFor ρ n) + i) := by
  rw [seen_lane c (h.count ▸ hi), h.count]
theorem bytes_length (bits : ℕ) : ((seen ρ x).bytes ρ bits).length = a * ((n * bits + 7) / 8) := by
  rw [grid_bytes_length, seen_planes, seen_count, h.planes, h.count]
/-- Planes of one shape with the same values are equal. -/
theorem ext (k : ty = wordOf ρ) (h' : Shaped ρ x' a n) (e : ∀ c < a, ∀ i < n, (seen ρ x).val c i = (seen ρ x').val c i) : x = x' :=
  (h.1.congr_int (h'.planes.trans h.planes.symm) (h'.count.trans h.count.symm) fun c hc i hi => e c (h.planes ▸ hc) i (h.count ▸ hi)).unique k h'.1
end Shaped
/-- Planes outside bits are in shape if their words are as many as their lanes and lie under the size. -/
theorem shaped_of_words (e : ρ ≠ .Bit) (hp : x.planes.val = a) (hc : x.count.val = n) (caps : a < 2 ^ 16 ∧ n < 2 ^ 44)
    (hl : x.data.val.length = a * n) (hr : ∀ y ∈ x.data.val, y.val < size ρ) : Shaped ρ x a n := by
  subst hp hc
  refine ⟨holds_of_see rfl rfl caps (by rw [wordsFor_of_ne e]; exact hl) ((reduced_iff e).2 hr) fun c _ i hi => ?_, rfl, rfl⟩
  have hi' : i < x.count.val := by simpa [per_of_ne e, wordsFor_of_ne e] using hi
  rw [seen_count, if_pos hi', seen_lane c hi', Int.cast_natCast, see]

end Refine.FrazilLarge
