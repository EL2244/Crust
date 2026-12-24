import NistP.GoSmall.Words.Varm64Checked
import NistP.GoSmall.Words.Varm64
import NistP.GoSmall.Words.VectorBase
/-! # The Go text of the fields for vector code on arm64 -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Varm64
open Isa NistP.Arith NistP.GoSmall.Trace NistP.Word Isa.Word
set_option exponentiation.threshold 600
abbrev F384 := ZMod params384.p
abbrev F521 := ZMod params521.p

theorem once384_short (F : Calls) (a b c d e f g : W) :
    code.once384_c.eval F [a, b, c, d, e, f, g, 0, 0] = code.once384z_c.eval F [a, b, c, d, e, f, g, 0, 0] := by
  have := Word.sameAt_sound (Word.Inlines.nil F) (by kernel_decide :
    Word.sameAt false .nil 0 code.once384 code.once384z [] [] 7 (Word.idArgs 7 ++ [Sym.whole (.c 0), Sym.whole (.c 0)]) = true) [a, b, c, d, e, f, g]
  rw [show List.map _ _ = [a, b, c, d, e, f, g, 0, 0] by simp [Word.idArgs, Word.Arg.val, List.range_succ, Sym.catEval_whole, Atom.eval]] at this
  exact (chosen_sound (f := code.once384) (by kernel_decide) F _).symm.trans (this.trans (chosen_sound (by kernel_decide) F _))
theorem once384_2_eval (F : Calls) {a : List W} (ha : Below 9 (2 * params384.p) a) :
    Below 9 (1 * params384.p) (code.once384_c.eval F a) ∧ (val 64 (code.once384_c.eval F a) : F384) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, b, c, rfl⟩ := nine ha.1
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  rw [once384_short]
  by_stage once384_2 nine F384 once384z_c
theorem once384_3_eval (F : Calls) {a : List W} (ha : Below 9 (3 * params384.p) a) :
    Below 9 (2 * params384.p) (code.once384_c.eval F a) ∧ (val 64 (code.once384_c.eval F a) : F384) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, b, c, rfl⟩ := nine ha.1
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  rw [once384_short]
  by_stage once384_3 nine F384 once384z_c
theorem once384_4_eval (F : Calls) {a : List W} (ha : Below 9 (4 * params384.p) a) :
    Below 9 (3 * params384.p) (code.once384_c.eval F a) ∧ (val 64 (code.once384_c.eval F a) : F384) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, b, c, rfl⟩ := nine ha.1
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  rw [once384_short]
  by_stage once384_4 nine F384 once384z_c

/-- STATUS: split cuts a number below p into limbs (Trios, P-384). -/
theorem splitTrios384 : Acts text job.splitTrios384.sum (Splits trios384 params384.p 9) := by
  refine Acts.of checked job.splitTrios384.mem fun F hF x l a e hl ha => ?_
  rw [hF _ code.splitTrios384 rfl, e]
  have la := ha.1
  spell hl; spell la
  rename_i a b c
  obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  by_limbs splitTrios384 F384

/-- STATUS: split cuts a number below p into limbs (Trios, P-521). -/
theorem splitTrios521 : Acts text job.splitTrios521.sum (Splits trios521 params521.p 9) := by
  refine Acts.of checked job.splitTrios521.mem fun F hF x l a e hl ha => ?_
  rw [hF _ code.splitTrios521 rfl, e]
  have la := ha.1
  spell hl; spell la
  by_limbs splitTrios521 F521

theorem carriedTrios384_eval (F : Calls) {a : List W} {v} (la : a.length = 9) (ha : trios384.Holds params384.p 16 (a.take trios384.planes) v) :
    Below 9 (4 * params384.p) (code.carriedTrios384.eval F a) ∧ (val 64 (code.carriedTrios384.eval F a) : F384) = v := by
  spell la
  by_limbs carriedTrios384 F384
theorem carriedTrios521_eval (F : Calls) {a : List W} {v} (la : a.length = 9) (ha : trios521.Holds params521.p 16 (a.take trios521.planes) v) :
    Below 9 (1 * params521.p) (code.carriedTrios521.eval F a) ∧ (val 64 (code.carriedTrios521.eval F a) : F521) = v := by
  spell la
  by_limbs carriedTrios521 F521

/-- STATUS: merge gives the residue below p (Trios, P-384). -/
theorem mergeTrios384 : Acts text job.mergeTrios384.sum (Merges trios384 params384.p 9) := by
  refine Acts.of checked job.mergeTrios384.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F ((Sym.Trie.nil.set code.carriedTrios384.id code.carriedTrios384).set code.once384_c.id code.once384) := inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) fun y => (hF code.once384_c.id code.once384_c rfl y).trans (chosen_sound (by kernel_decide) F y).symm
  rw [hF _ code.mergeTrios384 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 9 0 9 [(code.carriedTrios384.id, 9), (code.once384_c.id, 9), (code.once384_c.id, 9), (code.once384_c.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.carriedTrios384.id code.carriedTrios384 rfl, hF code.once384_c.id code.once384_c rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.carriedTrios384.id code.carriedTrios384 rfl, hF code.once384_c.id code.once384_c rfl]
  have c := carriedTrios384_eval F la ha
  have r4 := once384_4_eval F c.1
  have r3 := once384_3_eval F r4.1
  have r2 := once384_2_eval F r3.1
  exact ⟨by simpa using r2.1, by rw [r2.2, r3.2, r4.2, c.2]⟩

/-- STATUS: merge gives the residue below p (Trios, P-521). -/
theorem mergeTrios521 : Acts text job.mergeTrios521.sum (Merges trios521 params521.p 9) := by
  refine Acts.of checked job.mergeTrios521.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F (Sym.Trie.nil.set code.carriedTrios521.id code.carriedTrios521) := inlines_set (Word.Inlines.nil F) (hF _ _ rfl)
  rw [hF _ code.mergeTrios521 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 9 0 9 [(code.carriedTrios521.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.carriedTrios521.id code.carriedTrios521 rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.carriedTrios521.id code.carriedTrios521 rfl]
  have c := carriedTrios521_eval F la ha
  exact ⟨by simpa using c.1, by rw [c.2]⟩

theorem negateTrios384_eval (F : Calls) : Turns trios384 params384.p (code.negateTrios384.eval F) := fun a v s ha => by
  have la := ha.1
  change _ = Nat.succ _ at la
  spell la
  have := s.toNat_le
  by_limbs negateTrios384 F384
theorem negateTrios521_eval (F : Calls) : Turns trios521 params521.p (code.negateTrios521.eval F) := fun a v s ha => by
  have la := ha.1
  change _ = Nat.succ _ at la
  spell la
  have := s.toNat_le
  by_limbs negateTrios521 F521

end NistP.GoSmall.Words.Varm64
