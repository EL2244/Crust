import Rime.Estimates.Proof.HashBytes.Base
import Rime.Estimates.Proof.HashBytes.OneSpec
open Common
noncomputable section
namespace Rime.Estimates.Encoding
open Function Shared.Games Finset
variable {G : Setting} {w : Wire G}
theorem bytes_get {n : ℕ} (d : B n) (p : ℕ) : d.bytes[p]? = if h : p < n then some (d ⟨p, h⟩) else none := by
  simp [B.bytes, List.getElem?_ofFn]
theorem digs_get (l : List Dig) (p : ℕ) :
    (digs l)[p]? = if p < 64 * l.length then some (l.getD (p / 64) 0 (.ofNat _ p)) else none := by
  induction l generalizing p with
  | nil => simp [digs]
  | cons d l ih =>
    have hl : (digs (d :: l)) = d.bytes ++ digs l := rfl
    rw [hl, List.getElem?_append, bytes_length, bytes_get]
    by_cases c : p < 64
    · have : p / 64 = 0 := by omega
      simp [c, this, Fin.ofNat, Nat.mod_eq_of_lt c, show p < 64 * (l.length + 1) by omega]
    · rw [if_neg c, ih, show p / 64 = (p - 64) / 64 + 1 by omega]
      simp only [List.length_cons]
      by_cases d' : p - 64 < 64 * l.length
      · rw [if_pos d', if_pos (by omega)]; simp [Fin.ofNat, show (p - 64) % 64 = p % 64 by omega]
      · rw [if_neg d', if_neg (by omega)]
theorem frame_length {s : String} (h : s.length ≤ 64) (p : List Bytes) :
    (frame s p).length = 64 + (p.map fun x => 8 + x.length).sum := by
  have e : (ascii s).length = s.length := by simp [ascii, String.length_toList]
  rw [frame_eq, List.length_append]
  simp only [padded, List.length_append, e, List.length_replicate]
  induction p with
  | nil => simp; omega
  | cons a p ih => simp [le64_length] at ih ⊢; omega
theorem dvd_flat {α : Type} (f : α → Bytes) (k : ℕ) (h : ∀ x, k ∣ (f x).length) (l : List α) : k ∣ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append]; exact dvd_add (h a) ih
theorem members_dvd {n : ℕ} (S : Finset (Fin n)) (d : S → Dig) : 64 ∣ (members S d).length :=
  dvd_flat _ 64 (fun j => by split_ifs <;> simp) _
theorem unbarred {L : ℕ} (h : L % 32 ≠ 0) : L ∉ barred := by
  intro m; simp only [barred, List.mem_cons, List.not_mem_nil, or_false] at m; omega
theorem longer {L : ℕ} (h : 2592 < L) : L ∉ barred := by
  intro m; simp only [barred, List.mem_cons, List.not_mem_nil, or_false] at m; omega
theorem ascii_len (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := flat_len _ 32 bytes_length l
theorem params_len (f : w.Fits) (p : Description G) : (paramsBytes w p).length = 5 + w.attemptBytes.length + p.name.length + 2592 * G.n := by
  simp only [paramsBytes, List.length_append, List.length_cons, List.length_nil,
    flat_len (fun j => w.vk (p.keys j)) 2592 (fun _ => f.vkLen _)]
  have : (parties G).length = G.n := List.length_finRange
  omega
theorem wrap_len (x : Wrap 1) : (wrapBytes x).length = 1920 := by
  rw [wrapBytes, bitPack_length, bits_one]
def strings (n : ℕ) (h : 0 < n) (a b : ℕ) : World n := ⟨∅, ⟨0, h⟩, ⟨B a, Unit, Unit, fun _ => (0, ()), fun _ _ _ _ => none, fun _ _ _ _ => false⟩,
  ⟨B b, Unit, B b, fun _ => (0, ()), fun _ => true, fun _ _ => (0, 0), fun _ _ => 0⟩, fun _ _ _ _ => 0, 0, 0, 0, 0, 0⟩
theorem bytes_injective (n : ℕ) : Injective (B.bytes (n := n)) := fun _ _ => bytes_inj.1
end Rime.Estimates.Encoding
