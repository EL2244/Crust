import NistP.GoSmall.Seam.Entered
import NistP.GoSmall.Seam.Targets
import NistP.GoSmall.Asm.Witness
/-! # The texts are small -/
namespace NistP.GoSmall.Seam
open Isa

theorem texts_sane (arm b) : ∀ p ∈ (target arm b).texts, sane p := by
  have all' : [Asm.ifma, Asm.avx2, Asm.neon].all (fun p => Isa.Witness.realizableParts p [] [] [] && p.data.length < 2 ^ 10) = true := by kernel_decide
  have all : [Asm.ifma, Asm.avx2, Asm.neon].all sane = true := List.all_eq_true.2 fun p hp => by
    have := List.all_eq_true.1 all' p hp
    simp only [Isa.Witness.realizableParts, sane, Bool.and_eq_true] at this ⊢
    exact ⟨⟨this.1.1.1.1.1.1.1, this.2⟩, this.1.1.1.1.1.2⟩
  have x := List.all_eq_true.1 all _ (.head _)
  have y := List.all_eq_true.1 all _ (.tail _ (.head _))
  have z := List.all_eq_true.1 all _ (.tail _ (.tail _ (.head _)))
  have a : sane Asm.armv8 := by rw [sane, Asm.armv8, List.length_map]; exact z
  cases arm
  · exact List.forall_mem_cons.2 ⟨x, List.forall_mem_cons.2 ⟨y, nofun⟩⟩
  · refine List.forall_mem_cons.2 ⟨a, List.forall_mem_cons.2 ⟨?_, nofun⟩⟩
    rw [Asm.armFor]; split; exacts [a, z]

end NistP.GoSmall.Seam
