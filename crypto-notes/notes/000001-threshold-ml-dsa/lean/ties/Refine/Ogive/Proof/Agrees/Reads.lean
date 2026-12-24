import Refine.Ogive.Statement.Agrees.Stage
import Refine.Ogive.Proof.Bytes
/-! # The fields of a reply to Score -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)

theorem flat_len (F : ℕ → List Bool) (len : ℕ → ℕ) (h : ∀ k, (F k).length = len k) (n : ℕ) :
    ((List.range n).flatMap F).length = ∑ i ∈ range n, len i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp [h]
theorem flat_get (F : ℕ → List Bool) (len : ℕ → ℕ) (h : ∀ k, (F k).length = len k) {n k j : ℕ} (hk : k < n) (hj : j < len k) :
    ((List.range n).flatMap F).getD (∑ i ∈ range k, len i + j) false = (F k).getD j false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · have : ∑ i ∈ range (k + 1), len i ≤ ∑ i ∈ range n, len i := sum_le_sum_of_subset (range_subset_range.2 c)
      rw [sum_range_succ] at this
      rw [List.getD_append _ _ _ _ (by rw [flat_len F len h]; omega), ih c]
    · rw [List.getD_append_right _ _ _ _ (by rw [flat_len F len h]; omega), flat_len F len h]; simp
theorem even_get (w : ℕ) (f : ℕ → ℕ) {n k j : ℕ} (hk : k < n) (hj : j < w) :
    ((List.range n).flatMap fun i => lowBits w (f i)).getD (w * k + j) false = (f k).testBit j := by
  have := flat_get (fun i => lowBits w (f i)) (fun _ => w) (fun _ => lowBits_length ..) hk hj
  rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm] at this
  rw [this]; simp [lowBits, List.getD_eq_getElem?_getD, hj]
theorem even_len (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ((List.range n).flatMap fun i => lowBits w (f i)).length = w * n := by
  rw [flat_len _ (fun _ => w) (fun _ => lowBits_length ..), sum_const, card_range, smul_eq_mul, Nat.mul_comm]
theorem field_eq {l : List Bool} {a w x : ℕ} (h : ∀ e < w, l.getD (a + e) false = x.testBit e) : field (bitString l) a w = x % 2 ^ w := by
  refine Nat.eq_of_testBit_eq fun e => ?_
  rw [field_testBit, bitAt_bitString, Nat.testBit_mod_two_pow]
  by_cases c : e < w
  · rw [h e c]
  · simp [c]

variable (φ : Fns) (ρ : Row) (a : Pool) (l : Listing) (kit : ℕ)
def veilOf (G : Link) (k : ℕ) : ℕ := number (G.H φ "veil" [l.opened, le 2 l.stage.places[k]!, le 2 (kit + k)] 1) % ρ.G
def etaOf (k v : ℕ) : ℕ :=
  (a.links[0]!).word φ "zero" l.stage.d ((ρ.G + 1) * k + v) ^^^ (a.links[1]!).word φ "zero" l.stage.d ((ρ.G + 1) * k + v)
def rowOf (k y : ℕ) : ℕ :=
  let v := ((l.stage.o[k]!).1 + (l.stage.o[k]!).2 + y + ρ.lo) % ρ.G
  let e₀ := hidden φ a.links[0]! l.stage.d a.p k; let e₁ := hidden φ a.links[1]! l.stage.d ((a.p + 2) % 3) k
  (if (l.stage.kits[k]!).bits.1.testBit v then e₀ ^^^ e₁ else 0) ^^^ (if (l.stage.kits[k]!).bits.2.testBit v then e₀ else 0) ^^^
    etaOf φ ρ a l k v ^^^ cancelling φ a.links[0]! l.stage.d k ^^^ (a.links[0]!).word φ "row" l.stage.d (ρ.G * k + y)
def padOf (k : ℕ) : ℕ := (a.links[1]!).word φ "row" l.stage.d (ρ.G * k + (l.stage.o[k]!).1) ^^^ etaOf φ ρ a l k ρ.G
/-- Entry y of place k, where entry G is the pad. -/
def entryAt (k y : ℕ) : ℕ := if y < ρ.G then rowOf φ ρ a l k y else padOf φ ρ a l k
theorem tables_eq : tables φ ρ a l kit =
    bitString (((List.range l.stage.places.length).flatMap fun k => lowBits ρ.bits (((l.stage.o[k]!).1 + veilOf φ ρ l kit a.links[0]! k) % ρ.G)) ++
      ((List.range l.stage.places.length).flatMap fun k => lowBits ρ.bits (veilOf φ ρ l kit a.links[1]! k)) ++
      (List.range l.stage.places.length).flatMap fun k => (List.range (ρ.G + 1)).flatMap fun y =>
        lowBits (l.stage.places.length - k) (entryAt φ ρ a l k y >>> k)) := by
  have e (k) : upTo ρ.G (rowOf φ ρ a l k) ++ [padOf φ ρ a l k] = (List.range (ρ.G + 1)).map (entryAt φ ρ a l k) := by
    rw [List.range_succ, List.map_append, upTo]
    congr 1
    · exact List.map_congr_left fun y hy => (if_pos (List.mem_range.1 hy)).symm
    · simp [entryAt]
  show bitString (_ ++ _ ++ (List.range _).flatMap fun k => (upTo ρ.G (rowOf φ ρ a l k) ++ [padOf φ ρ a l k]).flatMap _) = _
  simp only [e, List.flatMap_map]
  rfl
variable {k : ℕ} (hk : k < l.stage.places.length)
include hk
theorem read_opened : field (tables φ ρ a l kit) (ρ.bits * k) ρ.bits = ((l.stage.o[k]!).1 + veilOf φ ρ l kit a.links[0]! k) % ρ.G := by
  have m : ρ.bits * k + ρ.bits ≤ ρ.bits * l.stage.places.length := Nat.mul_le_mul_left ρ.bits hk
  rw [tables_eq, field_eq (x := ((l.stage.o[k]!).1 + veilOf φ ρ l kit a.links[0]! k) % ρ.G) fun e he => ?_]
  · exact Nat.mod_mod _ _
  rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [even_len]; omega), even_get _ _ hk he]
theorem read_veil : field (tables φ ρ a l kit) (ρ.bits * (l.stage.places.length + k)) ρ.bits = veilOf φ ρ l kit a.links[1]! k := by
  have m : ρ.bits * k + ρ.bits ≤ ρ.bits * l.stage.places.length := Nat.mul_le_mul_left ρ.bits hk
  rw [tables_eq, field_eq (x := veilOf φ ρ l kit a.links[1]! k) fun e he => ?_]
  · exact Nat.mod_mod _ _
  rw [Nat.mul_add, List.getD_append _ _ _ _ (by rw [List.length_append, even_len, even_len]; omega),
    List.getD_append_right _ _ _ _ (by rw [even_len]; omega), even_len, Nat.add_assoc, Nat.add_sub_cancel_left, even_get _ _ hk he]
theorem read_entry {y : ℕ} (hy : y ≤ ρ.G) : field (tables φ ρ a l kit) (2 * l.stage.places.length * ρ.bits +
      (ρ.G + 1) * (∑ j ∈ range k, (l.stage.places.length - j)) + (l.stage.places.length - k) * y) (l.stage.places.length - k) =
    (entryAt φ ρ a l k y >>> k) % 2 ^ (l.stage.places.length - k) := by
  generalize hn : l.stage.places.length = n at hk
  have m : (n - k) * y + (n - k) ≤ (n - k) * (ρ.G + 1) := Nat.mul_le_mul_left (n - k) (Nat.succ_le_succ hy)
  rw [tables_eq, hn]
  refine field_eq fun e he => ?_
  have e2 : 2 * n * ρ.bits = ρ.bits * n + ρ.bits * n := by ring
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, even_len, even_len]; omega), List.length_append, even_len, even_len,
    show 2 * n * ρ.bits + (ρ.G + 1) * (∑ j ∈ range k, (n - j)) + (n - k) * y + e - (ρ.bits * n + ρ.bits * n) =
      ∑ j ∈ range k, (n - j) * (ρ.G + 1) + ((n - k) * y + e) by rw [← sum_mul, Nat.mul_comm (ρ.G + 1)]; omega,
    flat_get _ (fun j => (n - j) * (ρ.G + 1)) (fun _ => even_len ..) hk (by omega), even_get _ _ (Nat.lt_succ_of_le hy) he]
end Refine.Ogive
