import Refine.MoulinUnaided.Statement.Boxes
import Rust.Std.Spec
/-! # The premise on ML-KEM can be met -/
noncomputable section
namespace Refine.MoulinUnaided.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_unaided moulin_mpc Wire

/-- The first n entries, with zeros where the list ends early. -/
def fit {α} (z : α) (n : ℕ) (l : List α) : List α := (l ++ List.replicate n z).take n
theorem fit_length {α} (z : α) (n l) : (fit z n l).length = n := by simp [fit]
theorem fit_fit {α} (z : α) {a b : ℕ} (h : a ≤ b) (l) : fit z a (fit z b l) = fit z a l := by
  rw [fit, List.take_append_of_le_length ((fit_length z b l).symm ▸ h), fit, List.take_take, min_eq_left h, fit,
    List.take_append, List.take_append, List.take_replicate, List.take_replicate, min_eq_left (by omega), min_eq_left (by omega)]
theorem bytes_fit (n l) : bytes (fit 0#u8 n l) = fit 0 n (bytes l) := by
  simp only [fit, bytes, List.map_take, List.map_append, List.map_replicate]; rfl
def vec (n : ℕ) (l : List U8) (h : n ≤ 1568 := by decide) : alloc.vec.Vec U8 :=
  .from (fit 0#u8 n l) (by have := usize_big; rw [fit_length]; omega)
theorem bytes_vec (n l h) : bytes (vec n l h).val = fit 0 n (bytes l) := by rw [← bytes_fit]; simp [vec]
/-- A scheme with no secrecy: the ciphertext begins with the secret. -/
def plainKem : Kem := ⟨fun _ => fit 0 1568 [], fun _ r => some (fit 0 1568 r, fit 0 32 r), fun _ c => some (fit 0 32 c)⟩
@[reducible] def withKem (X : moulin_core.Ext) : Ext :=
  { X with
    ext_kem_public := fun _ => ok (vec 1568 [])
    ext_encapsulate := fun _ r => ok (some (vec 1568 r.val, vec 32 r.val))
    ext_decapsulate := fun _ c => ok (some (vec 32 c.val)) }
/-- With any hash functions, some calls answer as a scheme whose decapsulation gives the encapsulated secret. -/
theorem kem_met (X₀ : moulin_core.Ext) : ∃ (X : Ext) (K : Kem), X.toMoulinMPC = X₀ ∧ @Encapsulates X K ∧
    ∀ s r, ∃ x ∈ K.enc (K.pub s) r, K.dec s x.1 = some x.2 := by
  refine ⟨withKem X₀, plainKem, rfl, @Encapsulates.mk (withKem X₀) _ (fun _ _ => (spec_ok _).2 (bytes_vec ..))
    (fun _ _ => (spec_ok _).2 (by simp only [Option.map_some, bytes_vec]; rfl))
    (fun _ _ _ => (spec_ok _).2 (congrArg some (bytes_vec ..))) ?_, fun s r => ⟨_, rfl, congrArg some ?_⟩⟩
  · rintro _ _ _ ⟨⟩; exact ⟨fit_length .., fit_length ..⟩
  · exact fit_fit 0 (by decide) r
end Refine.MoulinUnaided.Witness
