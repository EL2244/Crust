import Refine.SeedEngine.Proof.Large.Bytes
/-! # Lists of residues and of elements as bytes -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Rust

theorem pBytes_resP {l : List U64} (h : RedP l) : pBytes (l.map resP) = pack 49 (nats l) := by
  rw [pBytes, List.map_map]
  exact congrArg _ (List.map_congr_left fun x hx => (IsP.val (isP_self (h x hx))).symm)
theorem pack_length' (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem sixBytes_length (y : Six) : (sixBytes y).length = 37 := by rw [sixBytes, pack_length', (sixCoeffs_spec y).1]
theorem isSix_of_nats {a : Array U64 6#usize} {l : List ℕ} (e : nats a.val = l) (h : ∀ x ∈ l, x < P) : IsSix a (sixFrom l) :=
  ⟨redP_of_nats (e ▸ h), by rw [elSix_eq, e]⟩
theorem redP_take {l : List U64} (h : RedP l) (a b : ℕ) : RedP ((l.drop a).take b) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

end Refine.SeedEngine.Large
