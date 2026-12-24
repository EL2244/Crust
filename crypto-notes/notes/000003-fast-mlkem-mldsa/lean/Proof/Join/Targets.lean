import Proof.Join.Main
import Proof.Join.Framed
import Proof.Top.Linking
import Proof.Twin.KemApi
import Proof.Twin.DsaApi
import Spec.Sha3Api
import Gen.Asm.avx2
import Gen.Asm.avx512y
import Gen.Asm.avx512
import Gen.Asm.zen
import Gen.Asm.neon
import Gen.Asm.sha3
import Gen.Asm.v2
import Gen.Asm.apple
/-! # The conditions of `joined` for the interfaces and the targets -/
namespace PQ.Join
open NistP.Edge PQ.Top

/-- A buffer that is written or has at least 1024 bytes. -/
def large : Param → Bool
  | .buffer n _ _ o j _ => Nat.ble 1024 n || !(o ++ j).isEmpty
  | _ => false

def Proper (api : String → Meaning → Prop) : Prop :=
  ∀ f μ, api f μ → f.toList.take 9 ∈ ["fastpq_ml".toList, "fastpq_sh".toList] ∧ μ.sig.params.any large = true

def plain (P : Program) : Bool := P.funcs.all (direct ·.2.body) && P.data.all fun d => Nat.blt (d.2.flatMap Init.cells).length 1024

theorem Checked.of {B : Build} {api} {files : List Isa.Core.Program} (s : Separate B.text) (t : plain B.text = true) (sub : ∀ p ∈ B.asm, p ∈ files)
    (l : (reserved ++ files.flatMap (·.labels.map (·.1))).Nodup) (k : files.all small = true) (a : Proper api) : Checked B api := by
  simp only [plain, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at t
  refine ⟨s, t.1, fun p hp f hf => List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun c => ?_, fun p hp f e he p' hp' ne => ?_, fun f μ h c => ?_, fun f μ g m args h like ld fits => ?_,
    Join.framed (List.all_eq_true.2 fun p hp => List.all_eq_true.1 k p (sub p hp))⟩
  · exact (List.nodup_append.1 l).2.2 f hf e.1 (List.mem_flatMap.2 ⟨p, sub p hp, List.mem_map_of_mem he⟩) c
  · obtain ⟨_, he'⟩ := Option.ne_none_iff_exists'.1 ne
    exact Classical.byContradiction fun c => (List.nodup_flatMap.1 (List.nodup_append.1 l).2.1).2.forall (sub p' hp') (sub p hp) c
      (List.mem_map.2 ⟨_, lookup_mem he', rfl⟩) (List.mem_map.2 ⟨_, lookup_mem he, rfl⟩)
  · exact (by decide +kernel : ∀ f ∈ reserved ++ kinds.map (·.1), f.toList.take 9 ∉ ["fastpq_ml".toList, "fastpq_sh".toList]) f c (a f μ h).1
  obtain ⟨x, hx, big⟩ := List.any_eq_true.1 (a f μ h).2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨len, l, e, ok, -⟩ := fits
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  have same := like.2.2 (x, g.params[i]'(like.2.1 ▸ lt)) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hi, by simp⟩))
  rw [ite_eq_right (by unfold isFree; split <;> simp_all [large])] at same
  obtain ⟨y, hy, ar⟩ := mapM_get e i (x, args[i]'(by rw [len, like.2.1]; exact lt)) (List.getElem?_zip_eq_some.2 ⟨by rw [← show _ = x from same]; simp, by simp⟩)
  cases x <;> try cases big
  obtain ⟨q, -, rfl⟩ := areas_buffer ar
  have ok := ok _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? hy, List.mem_singleton_self _⟩)
  simp only [widen, Bool.false_eq_true, ite_false, Mem.room, Mem.ok, Bool.and_eq_true] at ok
  refine Nat.lt_of_not_le fun c => ?_
  rcases eb : m[q.blk]? with _ | b <;> rw [eb] at ok
  · cases ok.1
  have lt : q.blk < B.text.data.length := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.1 eb).1 c
  cases (ld _ _ (List.getElem?_eq_getElem lt)).symm.trans eb
  have := t.2 _ (List.getElem_mem lt)
  simp only [large, Bool.or_eq_true, Nat.ble_eq] at big
  rcases big with w | w
  · simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.size_toArray] at ok; omega
  · cases (ok.2 w).2

theorem front {a b : String} (h : 9 ≤ a.toList.length) : (a ++ b).toList.take 9 = a.toList.take 9 := by
  rw [String.toList_append, List.take_append_of_le_length h]

theorem kem_proper {K t} : Proper (Kem.api K t) := by
  rintro _ _ ⟨s, -, e, he, rfl, rfl⟩
  refine ⟨by simp only [String.append_assoc]; rw [front (by decide)]; decide, ?_⟩
  simp only [Kem.functions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kem.keygen, Kem.encaps, Kem.decaps, Kem.prepareEk, Kem.prepareDk,
    Kem.keygenPrepared, Kem.encapsPrepared, Kem.decapsPrepared, Kem.sig, Kem.fills, Param.output, large]

theorem sha3_proper {Is t} : Proper (Sha3.api Is t) := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, n, -, rfl⟩) <;> exact ⟨by rw [front (by decide)]; decide, rfl⟩

theorem dsa_proper {K t} : Proper (Dsa.api K t) := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨s, hs, e, he, rfl, rfl⟩)
  · exact ⟨by rw [front (by decide)]; decide, rfl⟩
  refine ⟨by simp only [String.append_assoc]; rw [front (by decide)]; decide, ?_⟩
  simp only [Dsa.functions, List.mem_cons, List.not_mem_nil, or_false] at he hs
  rcases hs with rfl | rfl | rfl <;> repeat first | (subst he; rfl) | (rcases he with rfl | he; rfl)

theorem x86_small : x86Files.all small = true := by decide +kernel
theorem a64_small : a64Files.all small = true := by decide +kernel

variable {api : String → Meaning → Prop} (a : Proper api)
include a
theorem avx2 : Checked ⟨false, avx2Asm, Text.avx2⟩ api :=
  .of avx2_separate (by decide +kernel) (by simp [avx2Asm, x86Files]) x86_labels x86_small a
theorem avx512y : Checked ⟨false, avx512yAsm, Text.avx512y⟩ api :=
  .of avx512y_separate (by decide +kernel) (by simp [avx512yAsm, x86Files]) x86_labels x86_small a
theorem avx512 : Checked ⟨false, avx512Asm, Text.avx512⟩ api :=
  .of avx512_separate (by decide +kernel) (by simp [avx512Asm, x86Files]) x86_labels x86_small a
theorem zen : Checked ⟨false, zenAsm, Text.zen⟩ api :=
  .of zen_separate (by decide +kernel) (by simp [zenAsm, x86Files]) x86_labels x86_small a
theorem neon : Checked ⟨true, neonAsm, Text.neon⟩ api :=
  .of neon_separate (by decide +kernel) (by simp [neonAsm, a64Files]) a64_labels a64_small a
theorem sha3 : Checked ⟨true, sha3Asm, Text.sha3⟩ api :=
  .of sha3_separate (by decide +kernel) (by simp [sha3Asm, a64Files]) a64_labels a64_small a
theorem v2 : Checked ⟨true, v2Asm, Text.v2⟩ api :=
  .of v2_separate (by decide +kernel) (by simp [v2Asm, a64Files]) a64_labels a64_small a
theorem apple : Checked ⟨true, appleAsm, Text.apple⟩ api :=
  .of apple_separate (by decide +kernel) (by simp [appleAsm, a64Files]) a64_labels a64_small a

end PQ.Join
