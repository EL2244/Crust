import Refine.Pingo.Statement.Seeds
import Refine.Pingo.Proof.Stream
import Refine.Pingo.Proof.Field
/-! # Limbs, lanes and batches -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

/-- A word read as a signed number. -/
def sw (x : U64) : ℤ := (x.val : ℤ).bmod (2 ^ 64)
/-- Limb a of lane l, and sum a. -/
def limbs (v : List Lanes) (l a : ℕ) : ℤ := sw ((v[a]!).val[l]!)
def sumAt (v : List I128) (a : ℕ) : ℤ := (v[a]!).val
/-- The first n words of w hold the bits of the four streams st. -/
def Bits (w : List Lanes) (st : ℕ → Masks.Stream) (n : ℕ) : Prop :=
  n ≤ w.length ∧ ∀ l < 4, ∀ i < n, ∀ b < 64, ((w[i]!).val[l]!).val.testBit b = st l (64 * i + b)
/-- The place of the first limb of entry e. -/
def slot (m : List ℕ) (e : ℕ) : ℕ := ((m.take e).map fun k => if k ≤ 15 then 1 else 2).sum
/-- The integer of entry e and the element i that limbs L hold. -/
def intAt (L : ℕ → ℤ) (m : List ℕ) (e : ℕ) : ℤ := if m[e]! ≤ 15 then L (slot m e) else L (slot m e) + 2 ^ 53 * L (slot m e + 1)
def five (L : ℕ → ℤ) (a : ℕ) : ℤ := ∑ c ∈ range 5, L (a + c) * 2 ^ (51 * c)
def elAt (L : ℕ → ℤ) (m : List ℕ) (i : ℕ) : ℤ := five L (slot m m.length + 5 * i)
/-- The words that pieces of the sizes m and n elements take. -/
def span (m : List ℕ) (n : ℕ) : ℕ := (place m m.length + 63) / 64 + 4 * n
/-- The limbs L hold the pieces of the stream st. -/
def Cuts (L : ℕ → ℤ) (st : Masks.Stream) (m : List ℕ) (n : ℕ) : Prop :=
  (∀ e < m.length, intAt L m e = Masks.read (m[e]! + 43) st (place m e)) ∧
  ∀ i < n, elAt L m i = Masks.number st (64 * span m i) 255

/-- The set, the weight and the mask of lane l of a batch. -/
def idx (b : seeds.Batch) (l : ℕ) : ℕ := (b.sets.val[l]!).val
def wt (b : seeds.Batch) (l : ℕ) : ℤ := (b.weights.val[l]!).val
def live (b : seeds.Batch) (l : ℕ) : ℤ := (b.live.val[l]!).val
def weightOf (s : seeds.Seeds) (i : ℕ) : ℤ := (s.weights.val[i]!).val
def setOf (s : seeds.Seeds) (i : ℕ) : ℕ := (s.sets.val[i]!).val
/-- The sum of g over the sets of the lanes in use. -/
def across (bs : List seeds.Batch) (g : ℕ → ℤ) : ℤ := (bs.map fun b => ∑ l ∈ range 4, -live b l * g (idx b l)).sum
/-- A lane is in use and has the weight of its set, or it is idle. -/
def Fine (s : seeds.Seeds) (b : seeds.Batch) : Prop := ∀ l < 4, idx b l < s.sets.length ∧
  ((live b l = -1 ∧ wt b l = weightOf s (idx b l)) ∨ (live b l = 0 ∧ wt b l = 0))
/-- The batches hold each set that p admits once. -/
def Batched (s : seeds.Seeds) (p : ℕ → Prop) (bs : List seeds.Batch) : Prop :=
  (∀ b ∈ bs, Fine s b) ∧ ∀ g, across bs g = ∑ i ∈ range s.sets.length with p i, g i
/-- The lengths and sizes that the passes need. -/
structure Wf (s : seeds.Seeds) : Prop where
  seeds : s.seeds.length = s.sets.length
  groups : s.groups.length = s.sets.length
  weights : s.weights.length = s.sets.length
  total : ∑ i ∈ range s.sets.length, |weightOf s i| < 2 ^ 64
  count : s.sets.length ≤ 2 ^ 16
  unscale : Canon s.unscale
/-- The stream of set i. -/
def flowOf (s : seeds.Seeds) (l : String) (x : Bytes) (i : ℕ) : Flow := seeded l (bytes (s.seeds.val[i]!).val) (s.groups.val[i]!).val x

theorem sw_abs (x : U64) : |sw x| ≤ 2 ^ 63 := by
  have h1 := Int.le_bmod (x := (x.val : ℤ)) (m := 2 ^ 64) (by norm_num)
  have h2 := Int.bmod_lt (x := (x.val : ℤ)) (m := 2 ^ 64) (by norm_num)
  unfold sw; rw [abs_le]; norm_num at h1 h2 ⊢; omega
theorem limbs_abs (v l a) : |limbs v l a| ≤ 2 ^ 63 := sw_abs _
theorem slot_succ (m : List ℕ) (e : ℕ) (h : e < m.length) : slot m (e + 1) = slot m e + if m[e]! ≤ 15 then 1 else 2 := by
  rw [slot, slot, List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos m e h, List.map_append, List.sum_append]; simp
theorem place_succ (m : List ℕ) (e : ℕ) (h : e < m.length) : place m (e + 1) = place m e + (32 + 2 * (m[e]! + 43)) := by
  rw [place, place, List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos m e h, List.map_append, List.sum_append]
  simp [Masks.width]
theorem slot_mono (m : List ℕ) {a b : ℕ} (h : a ≤ b) (hb : b ≤ m.length) : slot m a ≤ slot m b := by
  induction h with
  | refl => rfl
  | step _ ih => rw [slot_succ _ _ (by omega)]; have := ih (by omega); omega
theorem place_mono (m : List ℕ) {a b : ℕ} (h : a ≤ b) (hb : b ≤ m.length) : place m a ≤ place m b := by
  induction h with
  | refl => rfl
  | step _ ih => rw [place_succ _ _ (by omega)]; have := ih (by omega); omega
theorem slot_le (m : List ℕ) (e : ℕ) (h : e ≤ m.length) : slot m e ≤ 2 * e := by
  induction e with
  | zero => simp [slot]
  | succ e ih => rw [slot_succ _ _ (by omega)]; have := ih (by omega); split <;> omega
theorem place_le (m : List ℕ) (hm : ∀ k ∈ m, k ≤ 63) (e : ℕ) (h : e ≤ m.length) : place m e ≤ 244 * e := by
  induction e with
  | zero => simp [place]
  | succ e ih =>
    rw [place_succ _ _ (by omega), getElem!_pos m e (by omega)]
    have := ih (by omega); have := hm _ (List.getElem_mem (show e < m.length by omega)); omega
theorem across_snoc (bs : List seeds.Batch) (b g) : across (bs ++ [b]) g = across bs g + ∑ l ∈ range 4, -live b l * g (idx b l) := by
  simp [across]

end Sd
end Refine.Pingo
