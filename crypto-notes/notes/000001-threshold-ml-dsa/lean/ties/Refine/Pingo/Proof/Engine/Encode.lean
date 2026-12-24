import Refine.Pingo.Proof.Engine.Bits
import Refine.Pingo.Proof.Engine.Tower
import Pingo.Engine.Proof.CircuitReads
/-! # Messages as bytes -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn width shown batch)
variable {Γ : Family} (R : Rig Γ) {n r : ℕ}

theorem flat_get {α β : Type} (l : List α) (f : α → List β) (m : ℕ) (h : ∀ x, (f x).length = m) (k t : ℕ) (hk : k < l.length) (ht : t < m) :
    (l.flatMap f)[k * m + t]? = (f l[k])[t]? := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    rcases k with _ | k
    · simp [List.getElem?_append_left, h, ht]
    · rw [List.flatMap_cons, List.getElem?_append_right (by rw [h]; nlinarith), h, show (k + 1) * m + t - m = k * m + t by
        rw [Nat.succ_mul]; omega, ih k (by simpa using hk)]; rfl
theorem flat_length {α β : Type} (l : List α) (f : α → List β) (m : ℕ) (h : ∀ x, (f x).length = m) : (l.flatMap f).length = l.length * m := by
  simp [List.length_flatMap, h]
theorem sentIn_nodup (r : ℕ) : (sentIn Γ r).Nodup := Engine.Proof.Wires.order_nodup.filter _
theorem width_dvd (h : ¬ r ≤ 25) : 256 ∣ width Γ n r := by unfold Rig.width; rw [if_neg h]; split <;> simp
theorem encode_length (a) : (R.encode n r a).length = (width Γ n r + 7) / 8 := by
  unfold Rig.encode
  split
  · simp
  · obtain ⟨k, hk⟩ := width_dvd (Γ := Γ) (n := n) ‹_›
    rw [flat_length _ _ 32 fun _ => put_length _ _, List.length_range, hk]; omega
/-- The bits of a message of the circuit. -/
theorem encode_bit (h : r ≤ 25) (a) (j k : ℕ) (hj : j < (sentIn Γ r).length) (hk : k < n) :
    (number (R.encode n r a)).testBit (j * n + k) = decide (a.1 (sentIn Γ r)[j] (.ofNat _ k) = 1) := by
  have w : width Γ n r = (sentIn Γ r).length * n := by rw [Rig.width, if_pos h]
  have lt : j * n + k < width Γ n r := by rw [w]; nlinarith
  rw [Rig.encode, if_pos h, testBit_putBits _ _ (fun v hv => by
    simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨_, _, _, _, rfl⟩ := hv; exact ZMod.val_lt _) _ (by omega), List.getElem!_eq_getElem?_getD,
    flat_get _ _ n (fun _ => by simp) j k hj hk]
  simp only [lt, decide_true, Bool.true_and, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
  generalize a.1 _ _ = x
  revert x; decide
theorem encode_past (a) (i : ℕ) (h : width Γ n r ≤ i) (h' : i < 8 * ((width Γ n r + 7) / 8)) : (number (R.encode n r a)).testBit i = false := by
  by_cases c : r ≤ 25
  · rw [Rig.encode, if_pos c, testBit_putBits _ _ (fun v hv => by
      simp only [List.mem_flatMap, List.mem_map] at hv
      obtain ⟨_, _, _, _, rfl⟩ := hv; exact ZMod.val_lt _) _ h']
    simp; omega
  · obtain ⟨k, hk⟩ := width_dvd (Γ := Γ) (n := n) c
    omega
theorem encode_elt (h : ¬ r ≤ 25) (a) (k t : ℕ) (hk : k < width Γ n r / 256) (ht : t < 256) :
    (number (R.encode n r a)).testBit (256 * k + t) = (number (R.τ.put (Engine.entry a.2 k))).testBit t := by
  rw [Rig.encode, if_neg h, testBit_number, testBit_number, show (256 * k + t) / 8 = k * 32 + t / 8 by omega, show (256 * k + t) % 8 = t % 8 by omega,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, flat_get _ _ 32 (fun _ => put_length _ _) k _ (by simpa using hk) (by omega)]
  simp
theorem chunk_bit (s : Bytes) (k t : ℕ) (ht : t < 256) : (number ((s.drop (32 * k)).take 32)).testBit t = (number s).testBit (256 * k + t) := by
  rw [testBit_number, testBit_number, show (256 * k + t) / 8 = 32 * k + t / 8 by omega, show (256 * k + t) % 8 = t % 8 by omega,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
theorem put_add (τ : Tower) (x : τ.E) (b : Bytes) (h : b.length = 32) : τ.put (x + τ.get b) = List.zipWith (· ^^^ ·) (τ.put x) b := by
  rw [← put_get τ (List.zipWith _ _ b) (by simp [put_length, h]), get_xor _ _ _ (by rw [put_length, h]), get_put]

end Refine.Pingo.Eng
