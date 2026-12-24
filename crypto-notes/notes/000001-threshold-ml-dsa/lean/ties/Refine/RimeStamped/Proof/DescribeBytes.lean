import Refine.RimeStamped.Statement.Calls
import Refine.RimeStamped.Proof.Params
import Refine.Rime87.Proof.DescribeBytes
/-! # Strings of equal parts, and what a description is as bytes -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Common Rust Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

export MaskedForm.Tie (slices slices_succ slices_length slices_nodup slices_flatMap flatten_slices)

export MaskedForm.Tie (Headed Parsed)
/-- The head names the row. -/
def Named (ρ : Row) (b : Bytes) : Prop := b[1]! = (10 : Fin 256) ∧ (b[2]!).val = ρ.t ∧ (b[3]!).val = ρ.n
theorem described (hρ : ρ ∈ served) (label : Bytes) (keys : List (B 2592)) (hl : label.length < 256) (hk : keys.length = ρ.n) :
    let b := [1, (10 : Fin 256), .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 label.length] ++ label ++ keys.flatMap B.bytes
    Headed b ∧ Named ρ b ∧ b.length = 5 + (b[4]!).val + 2592 * ρ.n ∧ slices (b.drop (5 + (b[4]!).val)) 2592 ρ.n = keys.map B.bytes := by
  obtain ⟨-, h1, h2⟩ := masked_bounds ρ hρ
  intro b
  have e4 : (b[4]!).val = label.length := Nat.mod_eq_of_lt hl
  have len : b.length = 5 + label.length + 2592 * ρ.n := by
    simp only [b, List.length_append, flatMap_bytes_length, hk]; rfl
  refine ⟨⟨by omega, rfl, ?_, by omega⟩, ⟨rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩, by omega, ?_⟩
  · show 10 % 64 < 32; decide
  · rw [e4, List.drop_left' (by simp; omega), ← hk, ← slices_flatMap keys [], List.append_nil]
theorem Describes.parts {b : Bytes} (h : Describes b) : Headed b ∧ ∃ ρ ∈ served, Named ρ b ∧ Parsed b ρ.n := by
  obtain ⟨ρ, hρ, label, keys, hl, hi, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := described hρ label (List.ofFn keys) hl (by simp)
  exact ⟨h1, ρ, hρ, h2, h3, h4 ▸ (List.nodup_ofFn.2 hi).map fun _ _ => inj_B.1⟩
theorem describes_of {b : Bytes} (hρ : ρ ∈ served) (h : Headed b) (hn : Named ρ b) (hp : Parsed b ρ.n) : Describes b := by
  obtain ⟨-, h1, h2⟩ := masked_bounds ρ hρ
  match b, h, hn, hp with
  | a0 :: a1 :: a2 :: a3 :: a4 :: tl, ⟨_, e0, _, hl⟩, ⟨e1, e2, e3⟩, ⟨hlen, hnd⟩ =>
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_cons] at e0 e1 e2 e3 hl hlen hnd
    rw [show 5 + a4.val = a4.val + 1 + 1 + 1 + 1 + 1 by omega] at hnd
    simp only [List.drop_succ_cons] at hnd
    have part (j : Fin ρ.n) : B.bytes (fix 2592 ((tl.drop a4.val).drop (2592 * j))) = ((tl.drop a4.val).drop (2592 * j)).take 2592 :=
      bytes_fix _ (by have := j.isLt; simp only [List.length_drop]; omega)
    have e : (List.ofFn fun j : Fin ρ.n => fix 2592 ((tl.drop a4.val).drop (2592 * j))).map B.bytes = slices (tl.drop a4.val) 2592 ρ.n :=
      List.ext_getElem (by simp) fun k k1 k2 => by
        simp only [List.getElem_map, List.getElem_ofFn, slices, List.getElem_range]; exact part ⟨k, by simpa using k2⟩
    have ll : (tl.take a4.val).length = a4.val := by simp; omega
    refine ⟨ρ, hρ, tl.take a4.val, fun j => fix 2592 ((tl.drop a4.val).drop (2592 * j)), by rw [ll]; exact a4.isLt,
      List.nodup_ofFn.1 (List.Nodup.of_map _ (e ▸ hnd)), ?_⟩
    rw [List.flatMap_def, e, flatten_slices, List.take_of_length_le (l := tl.drop a4.val) (by rw [List.length_drop]; omega), List.append_assoc, List.take_append_drop, ll, e0, e1,
      ← e2, ← e3]
    simp
theorem params_eq (p : Description (G φ κ)) : paramsBytes (wire φ κ) p = [1, (10 : Fin 256), .ofNat 256 ρ.t, .ofNat 256 ρ.n,
    .ofNat 256 p.name.length] ++ p.name ++ ((parties _).map p.keys).flatMap (B.bytes (n := 2592)) := by
  simp [paramsBytes, Wire.attemptBytes, List.flatMap_map]
theorem keys_map (p : Description (G φ κ)) : ((parties (G φ κ)).map p.keys).map (B.bytes (n := 2592)) =
    (parties _).map fun j => B.bytes (n := 2592) (p.keys j) := by
  generalize B.bytes (n := 2592) = f; exact List.map_map ..
theorem params_length (p : Description (G φ κ)) : (paramsBytes (wire φ κ) p).length = 5 + p.name.length + 2592 * ρ.n := by
  rw [params_eq]; simp only [List.length_append, flatMap_bytes_length, List.length_map, parties_length]; rfl
theorem params_describes (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) : Describes (paramsBytes (wire φ κ) p) :=
  ⟨ρ, hρ, p.name, p.keys, hp.1, hp.2, by rw [params_eq, parties, ← List.ofFn_eq_map]⟩
end Rime.Mldsa87.StampedTie
