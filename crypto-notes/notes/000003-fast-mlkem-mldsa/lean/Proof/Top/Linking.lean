import Proof.Top.Called
import Proof.Link.Text
import Gen.Asm.Files
import Proof.Text.avx2
import Proof.Text.avx512y
import Proof.Text.avx512
import Proof.Text.zen
import Proof.Text.neon
import Proof.Text.sha3
import Proof.Text.v2
import Proof.Text.apple
/-! # Names in the C and assembly files -/
namespace PQ.Top
open NistP.Edge

def plainData (P : Program) : Bool := P.data.all fun d => d.2.all fun | .val _ (.fn _) => false | _ => true

def avoids (l taken : List String) : Bool := let t := taken.map code; l.all fun f => !t.contains (code f)

theorem avoids_not {l taken f} (h : avoids l taken = true) (hf : f ∈ l) : f ∉ taken := fun k => by
  have := List.all_eq_true.1 h f hf
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
  exact this (List.mem_map.2 ⟨f, k, rfl⟩)

theorem Separate.of {P : Program} {known : List String} {idx : List Nat} (h : allFns P.funcs = idx.map (("" :: known).getD · ""))
    (c : (avoids (P.funcs.map (·.1)) (reserved ++ kinds.map (·.1)) && avoids ("" :: known) ["spoil", "verify_c"] && plainData P) = true) :
    Separate P := by
  simp only [Bool.and_eq_true] at c
  have unnamed {F f} (hF : F ∈ P.funcs) (hf : f ∈ ["spoil", "verify_c"]) : names f F.2.body = false := Bool.eq_false_iff.2 fun a =>
    avoids_not c.1.2 (named_known h hF a) hf
  refine ⟨fun F hF => ⟨avoids_not c.1.1 (List.mem_map.2 ⟨F, hF, rfl⟩), unnamed hF (by simp), unnamed hF (by simp)⟩, fun d hd n f k => ?_⟩
  exact Bool.false_ne_true (List.all_eq_true.1 (List.all_eq_true.1 c.2 d hd) _ k)

def different : List Nat → Bool
  | [] => true
  | a :: r => r.all (!Nat.beq a ·) && different r

theorem nodup_of {l : List String} (h : different (l.map code) = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a r ih =>
    simp only [List.map_cons, different, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun k => ?_, ih h.2⟩
    simpa using List.all_eq_true.1 h.1 _ (List.mem_map.2 ⟨a, k, rfl⟩)

c_called avx2Names Text.avx2
c_called avx512yNames Text.avx512y
c_called avx512Names Text.avx512
c_called zenNames Text.zen
c_called neonNames Text.neon
c_called sha3Names Text.sha3
c_called v2Names Text.v2
c_called appleNames Text.apple

theorem avx2_separate : Separate Text.avx2 := .of avx2Names.all (by decide +kernel)
theorem avx512y_separate : Separate Text.avx512y := .of avx512yNames.all (by decide +kernel)
theorem avx512_separate : Separate Text.avx512 := .of avx512Names.all (by decide +kernel)
theorem zen_separate : Separate Text.zen := .of zenNames.all (by decide +kernel)
theorem neon_separate : Separate Text.neon := .of neonNames.all (by decide +kernel)
theorem sha3_separate : Separate Text.sha3 := .of sha3Names.all (by decide +kernel)
theorem v2_separate : Separate Text.v2 := .of v2Names.all (by decide +kernel)
theorem apple_separate : Separate Text.apple := .of appleNames.all (by decide +kernel)
theorem library_distinct : Port.Distinct Port.library := Port.library_eq ▸ ⟨nodup_of (by decide +kernel), fun d hd n v k => by
  have := List.all_eq_true.1 (List.all_eq_true.1 (by decide +kernel : Port.image.data.all Port.numbers = true) d hd) _ k
  cases v <;> first | rfl | cases this⟩
theorem x86_labels : (reserved ++ x86Files.flatMap (·.labels.map (·.1))).Nodup := nodup_of (by decide +kernel)
theorem a64_labels : (reserved ++ a64Files.flatMap (·.labels.map (·.1))).Nodup := nodup_of (by decide +kernel)

theorem linking :
    (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple], Separate P) ∧
    Port.Distinct Port.library ∧
    ∀ files ∈ [x86Files, a64Files], (reserved ++ files.flatMap (·.labels.map (·.1))).Nodup := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨avx2_separate, avx512y_separate, avx512_separate, zen_separate, neon_separate, sha3_separate, v2_separate, apple_separate⟩, library_distinct, x86_labels, a64_labels⟩

end PQ.Top
