import NistP.GoSmall.Words.Vamd64Checked
import NistP.GoSmall.Words.Vamd64
import NistP.GoSmall.Words.VectorBase
/-! # The Go text of the fields for vector code on amd64 -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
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
theorem once521_2_eval (F : Calls) {a : List W} (ha : Below 9 (2 * params521.p) a) :
    Below 9 (1 * params521.p) (code.once521_c.eval F a) ∧ (val 64 (code.once521_c.eval F a) : F521) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage once521_2 nine F521 once521_c
theorem once384_3_eval (F : Calls) {a : List W} (ha : Below 9 (3 * params384.p) a) :
    Below 9 (2 * params384.p) (code.once384_c.eval F a) ∧ (val 64 (code.once384_c.eval F a) : F384) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, b, c, rfl⟩ := nine ha.1
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  rw [once384_short]
  by_stage once384_3 nine F384 once384z_c
theorem once521_3_eval (F : Calls) {a : List W} (ha : Below 9 (3 * params521.p) a) :
    Below 9 (2 * params521.p) (code.once521_c.eval F a) ∧ (val 64 (code.once521_c.eval F a) : F521) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage once521_3 nine F521 once521_c
theorem once384_4_eval (F : Calls) {a : List W} (ha : Below 9 (4 * params384.p) a) :
    Below 9 (3 * params384.p) (code.once384_c.eval F a) ∧ (val 64 (code.once384_c.eval F a) : F384) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, b, c, rfl⟩ := nine ha.1
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  rw [once384_short]
  by_stage once384_4 nine F384 once384z_c
theorem once521_4_eval (F : Calls) {a : List W} (ha : Below 9 (4 * params521.p) a) :
    Below 9 (3 * params521.p) (code.once521_c.eval F a) ∧ (val 64 (code.once521_c.eval F a) : F521) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage once521_4 nine F521 once521_c

/-- STATUS: split cuts a number below p into limbs (Planes, P-384). -/
theorem splitPlanes384 : Acts text job.splitPlanes384.sum (Splits (planes false) params384.p 11) := by
  refine Acts.of checked job.splitPlanes384.mem fun F hF x l a e hl ha => ?_
  rw [hF _ code.splitPlanes384 rfl, e]
  have la := ha.1
  spell hl; spell la
  rename_i a b c
  obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  by_limbs splitPlanes384 F384

/-- STATUS: split cuts a number below p into limbs (Planes, P-521). -/
theorem splitPlanes521 : Acts text job.splitPlanes521.sum (Splits (planes true) params521.p 11) := by
  refine Acts.of checked job.splitPlanes521.mem fun F hF x l a e hl ha => ?_
  rw [hF _ code.splitPlanes521 rfl, e]
  have la := ha.1
  spell hl; spell la
  by_limbs splitPlanes521 F521

theorem carriedPlanes384_eval (F : Calls) {a : List W} {v} (la : a.length = 11) (ha : (planes false).Holds params384.p 16 (a.take (planes false).planes) v) :
    Below 9 (2 * params384.p) (code.carriedPlanes384.eval F a) ∧ (val 64 (code.carriedPlanes384.eval F a) : F384) = v := by
  spell la
  by_limbs carriedPlanes384 F384
theorem carriedPlanes521_eval (F : Calls) {a : List W} {v} (la : a.length = 11) (ha : (planes true).Holds params521.p 16 (a.take (planes true).planes) v) :
    Below 9 (2 * params521.p) (code.carriedPlanes521.eval F a) ∧ (val 64 (code.carriedPlanes521.eval F a) : F521) = v := by
  spell la
  by_limbs carriedPlanes521 F521

/-- STATUS: merge gives the residue below p (Planes, P-384). -/
theorem mergePlanes384 : Acts text job.mergePlanes384.sum (Merges (planes false) params384.p 11) := by
  refine Acts.of checked job.mergePlanes384.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F ((Sym.Trie.nil.set code.carriedPlanes384.id code.carriedPlanes384).set code.once384_c.id code.once384) := inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) fun y => (hF code.once384_c.id code.once384_c rfl y).trans (chosen_sound (by kernel_decide) F y).symm
  rw [hF _ code.mergePlanes384 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 11 0 11 [(code.carriedPlanes384.id, 9), (code.once384_c.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.carriedPlanes384.id code.carriedPlanes384 rfl, hF code.once384_c.id code.once384_c rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.carriedPlanes384.id code.carriedPlanes384 rfl, hF code.once384_c.id code.once384_c rfl]
  have c := carriedPlanes384_eval F la ha
  have r2 := once384_2_eval F c.1
  exact ⟨by simpa using r2.1, by rw [r2.2, c.2]⟩

/-- STATUS: merge gives the residue below p (Planes, P-521). -/
theorem mergePlanes521 : Acts text job.mergePlanes521.sum (Merges (planes true) params521.p 11) := by
  refine Acts.of checked job.mergePlanes521.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F ((Sym.Trie.nil.set code.carriedPlanes521.id code.carriedPlanes521).set code.once521_c.id code.once521) := inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) fun y => (hF code.once521_c.id code.once521_c rfl y).trans (chosen_sound (by kernel_decide) F y).symm
  rw [hF _ code.mergePlanes521 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 11 0 11 [(code.carriedPlanes521.id, 9), (code.once521_c.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.carriedPlanes521.id code.carriedPlanes521 rfl, hF code.once521_c.id code.once521_c rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.carriedPlanes521.id code.carriedPlanes521 rfl, hF code.once521_c.id code.once521_c rfl]
  have c := carriedPlanes521_eval F la ha
  have r2 := once521_2_eval F c.1
  exact ⟨by simpa using r2.1, by rw [r2.2, c.2]⟩

theorem negatePlanes384_eval (F : Calls) : Turns (planes false) params384.p (code.negatePlanes384.eval F) := fun a v s ha => by
  have la := ha.1
  change _ = Nat.succ _ at la
  spell la
  have := s.toNat_le
  by_limbs negatePlanes384 F384
theorem negatePlanes521_eval (F : Calls) : Turns (planes true) params521.p (code.negatePlanes521.eval F) := fun a v s ha => by
  have la := ha.1
  change _ = Nat.succ _ at la
  spell la
  have := s.toNat_le
  by_limbs negatePlanes521 F521

theorem unpack384_eval (F : Calls) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : W) : code.unpack384.eval F [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] = [sx x0 0,sx x1 0,sx x2 0,sx x3 0,sx x4 0,sx x5 0,sx x6 0,sx x7 0,sx x0 32,sx x1 32,sx x2 32,sx x3 32,sx x4 32,sx x5 32,sx x6 32,sx x7 32,sx x0 0,sx x1 0,sx x2 0,sx x3 0] := by kernel_rfl
theorem pack384_eval (F : Calls) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : W) : code.pack384.eval F [y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15] = [pk y0 y8,pk y1 y9,pk y2 y10,pk y3 y11,pk y4 y12,pk y5 y13,pk y6 y14,pk y7 y15] := by kernel_rfl
theorem negated384 (F : Calls) (x0 x1 x2 x3 x4 x5 x6 x7 s : W) : code.negatePairs384.eval F [x0,x1,x2,x3,x4,x5,x6,x7, s] = [ng x0 s,ng x1 s,ng x2 s,ng x3 s,ng x4 s,ng x5 s,ng x6 s,ng x7 s] := by kernel_rfl
def flat384 : Vector := { bits := (List.range 16).map (24 * ·), planes := 16, range _ := .replicate 15 (0, 2 ^ 24 - 1) ++ [(0, 2 ^ 24 - 1)] }
theorem limbs384_eval (F : Calls) {a : List W} (ha : Below 9 params384.p a) : flat384.Holds params384.p 0 (code.limbs384.eval F a) (val 64 a) := by
  have la := ha.1
  spell la
  rename_i b c
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    sides val val at ha
    have := primes
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega
  unfold flat384
  by_limbs limbs384 F384
theorem packed384 (F : Calls) {a : List W} {v} (ha : flat384.Holds params384.p 0 a v) : (Trace.pairs false).Holds params384.p (Trace.pairs false).cut (code.pack384.eval F a) (1 * v) := by
  have la : a.length = 16 := ha.1
  spell la
  rw [pack384_eval]
  unfold flat384 at ha
  limbs at ha ⊢
  casesm* _ ∧ _
  subst_vars
  simp (disch := omega) only [pk_hi]
  simp (disch := omega) only [pk_lo]
  exact ⟨by omega, by push_cast <;> ring⟩
theorem carriedPairs384_eval (F : Calls) {a : List W} {v} (la : a.length = 10) (ha : (Trace.pairs false).Holds params384.p 16 (a.take (Trace.pairs false).planes) v) :
    Below 9 (4 * params384.p) (code.summed384.eval F (code.unpack384.eval F a)) ∧ (val 64 (code.summed384.eval F (code.unpack384.eval F a)) : F384) = v := by
  spell la
  rw [unpack384_eval]
  limbs at ha
  simp only [sx_hi] at ha
  simp only [sx_lo] at ha
  by_limbs summed384 F384
theorem negatePairs384_eval (F : Calls) : Turns (Trace.pairs false) params384.p (code.negatePairs384.eval F) := fun a v s ha => by
  have la : a.length = 8 := ha.1
  spell la
  simp only [List.cons_append, List.nil_append, negated384]
  cases s
  · simp only [Bool.false_eq_true, if_false, ng_zero, Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero, one_mul]; exact ha
  · limbs at ha ⊢
    casesm* _ ∧ _
    subst_vars
    simp (disch := omega) only [ng_hi]
    simp (disch := omega) only [ng_lo]
    exact ⟨by omega, by simp only [Bool.toNat_true]; push_cast; ring⟩

/-- STATUS: split cuts a number below p into limbs (Pairs, P-384). -/
theorem splitPairs384 : Acts text job.splitPairs384.sum (Splits (Trace.pairs false) params384.p 10) := by
  refine Acts.of checked job.splitPairs384.mem fun F hF x l a e hl ha => ?_
  have i : Word.Inlines F ((Sym.Trie.nil.set code.limbs384.id code.limbs384).set code.pack384.id code.pack384) := inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) (hF _ _ rfl)
  rw [hF _ code.splitPairs384 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 19 10 9 [(code.limbs384.id, 16), (code.pack384.id, 8)]) (d := 6) (by kernel_decide), e, ← List.append_nil (l ++ a),
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.limbs384.id code.limbs384 rfl, hF code.pack384.id code.pack384 rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) hl ha.1]
  simp only [List.foldl, hF code.limbs384.id code.limbs384 rfl, hF code.pack384.id code.pack384 rfl]
  simpa only [one_mul] using packed384 F (limbs384_eval F ha)

/-- STATUS: merge gives the residue below p (Pairs, P-384). -/
theorem mergePairs384 : Acts text job.mergePairs384.sum (Merges (Trace.pairs false) params384.p 10) := by
  refine Acts.of checked job.mergePairs384.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F (((Sym.Trie.nil.set code.unpack384.id code.unpack384).set code.summed384.id code.summed384).set code.once384_c.id code.once384) := inlines_set (inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) (hF _ _ rfl)) fun y => (hF code.once384_c.id code.once384_c rfl y).trans (chosen_sound (by kernel_decide) F y).symm
  rw [hF _ code.mergePairs384 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 10 0 10 [(code.unpack384.id, 20), (code.summed384.id, 9), (code.once384_c.id, 9), (code.once384_c.id, 9), (code.once384_c.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.unpack384.id code.unpack384 rfl, hF code.summed384.id code.summed384 rfl, hF code.once384_c.id code.once384_c rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.unpack384.id code.unpack384 rfl, hF code.summed384.id code.summed384 rfl, hF code.once384_c.id code.once384_c rfl]
  have c := carriedPairs384_eval F la ha
  have r4 := once384_4_eval F c.1
  have r3 := once384_3_eval F r4.1
  have r2 := once384_2_eval F r3.1
  exact ⟨by simpa using r2.1, by rw [r2.2, r3.2, r4.2, c.2]⟩

theorem unpack521_eval (F : Calls) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : W) : code.unpack521.eval F [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] = [sx x0 0,sx x1 0,sx x2 0,sx x3 0,sx x4 0,sx x5 0,sx x6 0,sx x7 0,sx x8 0,sx x9 0,sx x0 32,sx x1 32,sx x2 32,sx x3 32,sx x4 32,sx x5 32,sx x6 32,sx x7 32,sx x8 32,sx x9 32] := by kernel_rfl
theorem pack521_eval (F : Calls) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : W) : code.pack521.eval F [y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15,y16,y17,y18,y19] = [pk y0 y10,pk y1 y11,pk y2 y12,pk y3 y13,pk y4 y14,pk y5 y15,pk y6 y16,pk y7 y17,pk y8 y18,pk y9 y19] := by kernel_rfl
theorem negated521 (F : Calls) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 s : W) : code.negatePairs521.eval F [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9, s] = [ng x0 s,ng x1 s,ng x2 s,ng x3 s,ng x4 s,ng x5 s,ng x6 s,ng x7 s,ng x8 s,ng x9 s] := by kernel_rfl
def flat521 : Vector := { bits := (List.range 20).map (26 * ·), planes := 20, range _ := .replicate 19 (0, 2 ^ 26 - 1) ++ [(0, 2 ^ 27 - 1)] }
theorem limbs521_eval (F : Calls) {a : List W} (ha : Below 9 params521.p a) : flat521.Holds params521.p 0 (code.limbs521.eval F a) (val 64 a) := by
  have la := ha.1
  spell la
  unfold flat521
  by_limbs limbs521 F521
theorem packed521 (F : Calls) {a : List W} {v} (ha : flat521.Holds params521.p 0 a v) : (Trace.pairs true).Holds params521.p (Trace.pairs true).cut (code.pack521.eval F a) (2 * v) := by
  have la : a.length = 20 := ha.1
  spell la
  rw [pack521_eval]
  unfold flat521 at ha
  limbs at ha ⊢
  casesm* _ ∧ _
  subst_vars
  simp (disch := omega) only [pk_hi]
  simp (disch := omega) only [pk_lo]
  exact ⟨by omega, by push_cast <;> ring⟩
theorem carriedPairs521_eval (F : Calls) {a : List W} {v} (la : a.length = 10) (ha : (Trace.pairs true).Holds params521.p 16 (a.take (Trace.pairs true).planes) v) :
    Below 9 (4 * params521.p) (code.summed521.eval F (code.unpack521.eval F a)) ∧ 2 * (val 64 (code.summed521.eval F (code.unpack521.eval F a)) : F521) = v := by
  spell la
  rw [unpack521_eval]
  limbs at ha
  simp only [sx_hi] at ha
  simp only [sx_lo] at ha
  by_limbs summed521 F521
theorem negatePairs521_eval (F : Calls) : Turns (Trace.pairs true) params521.p (code.negatePairs521.eval F) := fun a v s ha => by
  have la : a.length = 10 := ha.1
  spell la
  simp only [List.cons_append, List.nil_append, negated521]
  cases s
  · simp only [Bool.false_eq_true, if_false, ng_zero, Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero, one_mul]; exact ha
  · limbs at ha ⊢
    casesm* _ ∧ _
    subst_vars
    simp (disch := omega) only [ng_hi]
    simp (disch := omega) only [ng_lo]
    exact ⟨by omega, by simp only [Bool.toNat_true]; push_cast; ring⟩
theorem half521_eval (F : Calls) {a : List W} (ha : Below 9 params521.p a) : Below 9 params521.p (code.half521.eval F a) ∧ 2 * (val 64 (code.half521.eval F a) : F521) = val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage half521 nine F521
theorem twice521_eval (F : Calls) {a : List W} (ha : Below 9 (1 * params521.p) a) : Below 9 (2 * params521.p) (code.twice521.eval F a) ∧ (val 64 (code.twice521.eval F a) : F521) = 2 * val 64 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine ha.1
  by_stage twice521 nine F521

/-- STATUS: split cuts half of a number below p, modulo p, into limbs (Pairs, P-521, where an element is twice its limbs). -/
theorem splitPairs521 : Acts text job.splitPairs521.sum (Splits (Trace.pairs true) params521.p 10) := by
  refine Acts.of checked job.splitPairs521.mem fun F hF x l a e hl ha => ?_
  have i : Word.Inlines F (((Sym.Trie.nil.set code.half521.id code.half521).set code.limbs521.id code.limbs521).set code.pack521.id code.pack521) := inlines_set (inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) (hF _ _ rfl)) (hF _ _ rfl)
  rw [hF _ code.splitPairs521 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 19 10 9 [(code.half521.id, 9), (code.limbs521.id, 20), (code.pack521.id, 10)]) (d := 6) (by kernel_decide), e, ← List.append_nil (l ++ a),
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.half521.id code.half521 rfl, hF code.limbs521.id code.limbs521 rfl, hF code.pack521.id code.pack521 rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) hl ha.1]
  simp only [List.foldl, hF code.half521.id code.half521 rfl, hF code.limbs521.id code.limbs521 rfl, hF code.pack521.id code.pack521 rfl]
  have h := half521_eval F ha
  exact h.2 ▸ packed521 F (limbs521_eval F h.1)

/-- STATUS: merge gives the residue below p (Pairs, P-521). -/
theorem mergePairs521 : Acts text job.mergePairs521.sum (Merges (Trace.pairs true) params521.p 10) := by
  refine Acts.of checked job.mergePairs521.mem fun F hF a v la ha => ?_
  have i : Word.Inlines F ((((Sym.Trie.nil.set code.unpack521.id code.unpack521).set code.summed521.id code.summed521).set code.once521_c.id code.once521).set code.twice521.id code.twice521) := inlines_set (inlines_set (inlines_set (inlines_set (Word.Inlines.nil F) (hF _ _ rfl)) (hF _ _ rfl)) fun y => (hF code.once521_c.id code.once521_c rfl y).trans (chosen_sound (by kernel_decide) F y).symm) (hF _ _ rfl)
  rw [hF _ code.mergePairs521 rfl, ← eval_first, Word.sameFn_sound i (g := pipe 10 0 10 [(code.unpack521.id, 20), (code.summed521.id, 9), (code.once521_c.id, 9), (code.once521_c.id, 9), (code.once521_c.id, 9), (code.twice521.id, 9), (code.once521_c.id, 9)]) (d := 6) (by kernel_decide), show a = [] ++ a ++ [] by simp,
    pipe_eval F (by decide) (by decide) (by simp only [List.forall_mem_cons, hF code.unpack521.id code.unpack521 rfl, hF code.summed521.id code.summed521 rfl, hF code.once521_c.id code.once521_c rfl, hF code.twice521.id code.twice521 rfl]; simp only [Fn.eval, List.length_map, List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true]; decide) (show [].length = 0 from rfl) la]
  simp only [List.foldl, hF code.unpack521.id code.unpack521 rfl, hF code.summed521.id code.summed521 rfl, hF code.once521_c.id code.once521_c rfl, hF code.twice521.id code.twice521 rfl]
  have c := carriedPairs521_eval F la ha
  have r4 := once521_4_eval F c.1
  have r3 := once521_3_eval F r4.1
  have r2 := once521_2_eval F r3.1
  have t := twice521_eval F r2.1
  have u := once521_2_eval F t.1
  exact ⟨by simpa using u.1, by rw [u.2, t.2, r2.2, r3.2, r4.2, c.2]⟩

end NistP.GoSmall.Words.Vamd64
