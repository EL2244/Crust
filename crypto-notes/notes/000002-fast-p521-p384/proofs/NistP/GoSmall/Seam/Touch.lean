import NistP.GoSmall.Seam.Memory
/-! # Accesses -/
namespace NistP.GoSmall.Seam
open Isa

theorem Returns.any {arm e u own may a b} (h : Returns arm e u own may a b) : Returns arm e u own (fun _ => True) a b :=
  ⟨let ⟨n, l, r, _⟩ := h.1; ⟨n, l, r, fun _ _ => trivial⟩, h.2⟩

theorem within_mono {a : W} {i k n x} (h : Asm.Within (a + .ofNat 64 i) k x) (le : i + k ≤ n) : Asm.Within a n x := by
  obtain ⟨o, b, e⟩ := h
  exact ⟨i + o, by omega, by rw [e, BitVec.add_assoc, BitVec.ofNat_add]⟩

/-- From b bytes below the stack pointer on. -/
theorem within_low {sp : W} {b k n x} (hb : b ≤ room) (hr : room ≤ sp.toNat) (h : Asm.Within (sp - .ofNat 64 b) k x) (le : room - b + k ≤ n) : Asm.Within (.ofNat 64 (sp.toNat - room)) n x := by
  refine within_mono (i := room - b) (?_ : Asm.Within _ k x) le
  have : BitVec.ofNat 64 (sp.toNat - room) + .ofNat 64 (room - b) = sp - .ofNat 64 b := by
    have := sp.isLt
    refine BitVec.eq_of_toNat_eq ?_
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, room] at *; omega
  rwa [this]

end NistP.GoSmall.Seam
