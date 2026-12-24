import Proof.Top.Linking
import TCB.Stack
/-! # The routines that the C files call -/
namespace PQ.Stack
open NistP.Edge Top

def outer (f : String) : Bool := routineName f && f.toList.take 9 != "fastpq_ml".toList

/-- Evaluated once for each architecture. -/
def labelled (files : List Isa.Core.Program) (names : List (List String)) : Bool :=
  names.all (·.all fun f => !outer f || ((files.flatMap (·.labels)).find? (Nat.beq (code f) <| code ·.1)).any (·.1 == f))

theorem labelled.of {files names known} (l : labelled files names = true) (n : known ∈ names) :
    ∀ f ∈ known, outer f = true → routineName f ∧ files.any fun p => (p.labels.lookup f).isSome := fun f mem k => by
  have l := List.all_eq_true.1 (List.all_eq_true.1 l _ n) f mem
  simp only [k, Bool.not_true, Bool.false_or, Option.any_eq_true, beq_iff_eq] at l
  obtain ⟨x, a, b⟩ := l
  obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some a)
  exact ⟨(Bool.and_eq_true_iff.1 k).1, List.any_eq_true.2 ⟨p, hp, List.lookup_isSome_iff.2 ⟨x, m, by simp [b]⟩⟩⟩

theorem calls_of {files : List Isa.Core.Program} {o : String → Bool} {P : Program} {known : List String} {idx : List Nat}
    (h : allFns P.funcs = idx.map (("" :: known).getD · ""))
    (l : ∀ f ∈ known, o f = true → routineName f ∧ files.any fun p => (p.labels.lookup f).isSome)
    (c : (idx.all (fun i => Nat.blt 0 i && Nat.ble i known.length) && known.all fun f =>
      (P.funcs.find? (Nat.beq (code f) <| code ·.1)).any (·.1 == f) || o f || f == "memcmp") = true) : CallsRoutines files P := by
  intro F hF f a
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true, Option.any_eq_true, beq_iff_eq] at c
  have : ∀ l : List (String × Func), F ∈ l → f ∈ allFns l := by
    intro l; induction l with
    | nil => nofun
    | cons x r ih => exact fun m => mem_fns _ _ ((List.mem_cons.1 m).imp (fun c : F = x => c ▸ a) ih)
  obtain ⟨i, m, e⟩ := List.mem_map.1 (h ▸ this _ hF)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := (c.1 i m).1; omega⟩
  have lt : j < known.length := (c.1 _ m).2
  have mem : f ∈ known := by rw [← e]; simp [lt]
  rcases c.2 f mem with (⟨x, a, b⟩ | k) | k
  · exact .inl (List.lookup_isSome_iff.2 ⟨x, List.mem_of_find?_eq_some a, by simp [b]⟩)
  · exact .inr (.inr (l f mem k))
  · exact .inr (.inl k)

c_called portableNames Port.image

theorem x86_labelled : labelled x86Files [avx2Names.known, avx512yNames.known, avx512Names.known, zenNames.known] = true := by decide +kernel
theorem a64_labelled : labelled a64Files [neonNames.known, sha3Names.known, v2Names.known, appleNames.known] = true := by decide +kernel

theorem avx2_calls : CallsRoutines x86Files Text.avx2 := calls_of avx2Names.all (labelled.of x86_labelled (by simp)) (by decide +kernel)
theorem avx512y_calls : CallsRoutines x86Files Text.avx512y := calls_of avx512yNames.all (labelled.of x86_labelled (by simp)) (by decide +kernel)
theorem avx512_calls : CallsRoutines x86Files Text.avx512 := calls_of avx512Names.all (labelled.of x86_labelled (by simp)) (by decide +kernel)
theorem zen_calls : CallsRoutines x86Files Text.zen := calls_of zenNames.all (labelled.of x86_labelled (by simp)) (by decide +kernel)
theorem neon_calls : CallsRoutines a64Files Text.neon := calls_of neonNames.all (labelled.of a64_labelled (by simp)) (by decide +kernel)
theorem sha3_calls : CallsRoutines a64Files Text.sha3 := calls_of sha3Names.all (labelled.of a64_labelled (by simp)) (by decide +kernel)
theorem v2_calls : CallsRoutines a64Files Text.v2 := calls_of v2Names.all (labelled.of a64_labelled (by simp)) (by decide +kernel)
theorem apple_calls : CallsRoutines a64Files Text.apple := calls_of appleNames.all (labelled.of a64_labelled (by simp)) (by decide +kernel)
theorem portable_calls : CallsRoutines [] Port.library := Port.library_eq ▸ calls_of portableNames.all (o := fun _ => false) (fun _ _ => nofun) (by decide +kernel)

theorem calls : (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen], CallsRoutines x86Files P) ∧
    (∀ P ∈ [Text.neon, Text.sha3, Text.v2, Text.apple], CallsRoutines a64Files P) ∧ CallsRoutines [] Port.library := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨avx2_calls, avx512y_calls, avx512_calls, zen_calls⟩, ⟨neon_calls, sha3_calls, v2_calls, apple_calls⟩, portable_calls⟩

end PQ.Stack
