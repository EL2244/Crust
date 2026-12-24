import Proof.Top.Linking
import TCB.Public
/-! # The C code of the targets does not name the entry and exit code -/
namespace PQ.Api
open NistP.Edge PQ.Top

def Unnamed (P : Program) : Prop := ∀ F ∈ P.funcs, ∀ f ∈ enters ++ leaves, names f F.2.body = false

theorem Unnamed.of {P : Program} {known : List String} {idx : List Nat} (h : allFns P.funcs = idx.map (("" :: known).getD · ""))
    (c : avoids ("" :: known) (enters ++ leaves) = true) : Unnamed P :=
  fun _ hF _ hf => Bool.eq_false_iff.2 fun a => avoids_not c (named_known h hF a) hf

theorem avx2_unnamed : Unnamed Text.avx2 := .of avx2Names.all (by decide +kernel)
theorem avx512y_unnamed : Unnamed Text.avx512y := .of avx512yNames.all (by decide +kernel)
theorem avx512_unnamed : Unnamed Text.avx512 := .of avx512Names.all (by decide +kernel)
theorem zen_unnamed : Unnamed Text.zen := .of zenNames.all (by decide +kernel)
theorem neon_unnamed : Unnamed Text.neon := .of neonNames.all (by decide +kernel)
theorem sha3_unnamed : Unnamed Text.sha3 := .of sha3Names.all (by decide +kernel)
theorem v2_unnamed : Unnamed Text.v2 := .of v2Names.all (by decide +kernel)
theorem apple_unnamed : Unnamed Text.apple := .of appleNames.all (by decide +kernel)
c_called portableNames Port.image
theorem portable_unnamed : Unnamed Port.library := Port.library_eq ▸ .of portableNames.all (by decide +kernel)

theorem modes :
    ∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple, Port.library], Unnamed P := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨avx2_unnamed, avx512y_unnamed, avx512_unnamed, zen_unnamed, neon_unnamed, sha3_unnamed, v2_unnamed, apple_unnamed, portable_unnamed⟩

end PQ.Api
