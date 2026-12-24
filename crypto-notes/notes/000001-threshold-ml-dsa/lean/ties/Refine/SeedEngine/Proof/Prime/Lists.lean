import Refine.SeedEngine.Proof.Prime.Bytes
/-! # Lists of residues and of elements as bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust

theorem pBytes_resP {l : List U64} (h : RedP l) : pBytes (l.map resP) = pack 49 (nats l) := by
  rw [pBytes, List.map_map]
  exact congrArg _ (List.map_congr_left fun x hx => (IsP.val (isP_self (h x hx))).symm)
theorem sixesBytes_els {l : List (Array U64 6#usize)} (h : RedSix l) : sixesBytes (elsSix l) = pack 49 (nats (l.flatMap (·.val))) := by
  rw [sixesBytes, elsSix, List.flatMap_map, nats, List.map_flatMap]
  exact congrArg _ (List.flatMap_congr fun a ha => sixCoeffs_elSix a (h a ha))
theorem sixesBytes_one (y : Six) : sixesBytes [y] = sixBytes y := by simp [sixesBytes, sixBytes]
theorem Prime.pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem sixBytes_length (y : Six) : (sixBytes y).length = 37 := by rw [sixBytes, Prime.pack_length, (sixCoeffs_spec y).1]
theorem sixesBytes_length (l : List Six) : (sixesBytes l).length = (6 * l.length * 49 + 7) / 8 := by
  rw [sixesBytes, Prime.pack_length, List.length_flatMap, List.map_congr_left fun y _ => (sixCoeffs_spec y).1]
  simp [mul_comm]
theorem isSix_of_nats {a : Array U64 6#usize} {l : List ℕ} (e : nats a.val = l) (h : ∀ x ∈ l, x < wideP) : IsSix a (sixFrom l) :=
  ⟨redP_of_nats (e ▸ h), by rw [elSix_eq, e]⟩
theorem redP_take {l : List U64} (h : RedP l) (a b : ℕ) : RedP ((l.drop a).take b) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

end Refine.SeedEngine.Proof
