import NistP.GoSmall.Trace.Link.Timed
/-! # Plans and texts agree on the numbers of words -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.Edge NistP.Edge.Sym
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- The words that a call reads, and those that it writes or returns. -/
def reads (u : Edge.Sym.Sum) : ℕ := (u.params.map fun | .arr i r _ => if r then width (u.objs.getD i default) else 0 | _ => 1).sum
def writes (u : Edge.Sym.Sum) : ℕ := (u.params.map fun | .arr i _ w => if w then width (u.objs.getD i default) else 0 | _ => 0).sum + u.ret.toNat

def _root_.NistP.GoSmall.Trace.Link.In.words? : In → Option ℕ
  | .cells l => l.length | .words _ => some 9 | .word _ => some 1 | .table _ _ n => n | _ => none
/-- The words that a plan reads; bytes of open length are as many as the condition of the plan says. -/
def taken (P : Plan) : ℕ := (P.ins.map fun i => i.words?.getD (match P.rel with | .setBytes n => n | _ => 0)).sum

/-- The words that the texts of a relation read. -/
def _root_.NistP.GoSmall.Trace.Link.Rel.inn (F : Forms) : Rel → ℕ
  | .mul | .add | .sub => 2 * F.words | .sqr | .words => F.words | .negate => F.words + 1 | .put k => F.words + (k * (F.words - 1) + 1)
  | .scan n => n * F.words + 1 | .pick n => 2 * n * F.words + 1 | .product | .sum | .diff | .half => 18 | .setBytes n => n
  | .split n => n + 9 | .merge n => n | .entry n len => 2 * n + len + 1 | _ => 9

theorem texts_sizes {C : Curve} {F} (h : Pair C F) (r : Rel) (hr : ¬ r matches .leftmost) : ∀ j ∈ texts C.toParams F r, reads j.2.1 = r.inn F ∧ writes j.2.1 = r.out F := by
  intro j hj
  rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases r <;> simp only [texts] at hj
  all_goals first | (cases hj; done) | exact absurd rfl hr | skip
  all_goals (repeat' split at hj)
  all_goals first | (cases hj; done) | skip
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at hj
  all_goals try casesm* _ ∨ _, ∃ _, _, _ ∧ _
  all_goals subst_vars
  all_goals first | (simp [reads, writes, fn, width, Rel.inn, Rel.out, forms384, forms521]; done) | (simp_all [reads, writes, fn, width, Rel.inn, Rel.out, forms384, forms521]; done) | (simp [reads, writes, fn, width, Rel.inn, Rel.out, forms384, forms521]; omega)

/-- STATUS: the condition of a text of leftmost is the number of bytes that it reads. -/
theorem leftmost_sizes (c F) : ∀ j ∈ texts c F .leftmost, writes j.2.1 = 9 ∧ ∀ x, j.2.2 x ↔ x.length = reads j.2.1 := by
  intro j hj
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hj
  simp [reads, writes, fn, width]

/-- STATUS: the texts of `split`, `merge` and `entry` read and write as many words as their plans (plan_sizes), but that merge also writes its limbs, which the plan counts as lost. -/
theorem vectors_sizes (F : Forms) (r : Rel) (hr : ¬ r matches .weave ..) : ∀ j ∈ vectors F r, reads j.1 = r.inn F ∧ writes j.1 = r.out F + (match r with | .merge n => if F.vec.woven then 0 else n | _ => 0) := by
  intro j hj
  cases r <;> simp only [vectors] at hj
  all_goals first | (cases hj; done) | exact absurd rfl hr | skip
  all_goals obtain ⟨a, rfl⟩ := one hj
  · subst a; simp [reads, writes, fn, width, Rel.inn, Rel.out]
  · subst a; cases F.vec.woven <;> simp [reads, writes, fn, width, Rel.inn, Rel.out]
  · obtain ⟨rfl, -⟩ := a; simp [reads, writes, fn, width, Rel.inn, Rel.out]; omega

theorem sum_words (f : In → ℕ) (hf : ∀ a, f (.word a) = 1) (l : List Arg) : ((l.map In.word).map f).sum = l.length := by
  induction l <;> simp_all; omega

theorem plan_sizes {c F lanes Z k P} (e : plan c F lanes Z k = some P)
    (t : ¬ P.rel matches .unit .. | .look .. | .six .. | .three _ | .touch .. | .readDER _ | .writeDER _ | .weave .. | .leftmost) : taken P = P.rel.inn F := by
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; exact absurd rfl t) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; exact absurd rfl t) | (cases e; simp [taken, In.words?, Rel.inn, span]; try omega)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; exact absurd rfl t) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; exact absurd rfl t) | skip
    all_goals cases e
    all_goals first | (simp [taken, In.words?, Rel.inn, span]; done) | (simp [taken, In.words?, Rel.inn, span]; omega) | skip
    · rename_i g
      simp only [taken, In.words?, Rel.inn, List.map, Option.getD_some, List.sum_cons, List.sum_nil, Nat.div_mul_cancel ((Dvd.intro_left 4 rfl).trans (Nat.dvd_of_mod_eq_zero g.2.2.1)), add_zero]
    · rename_i g
      simp only [taken, In.words?, Rel.inn, List.map, Option.getD_some, List.sum_cons, List.sum_nil]
      rw [mul_comm 2 (_ / _), mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero g.2.2.1), add_zero]
    · rename_i g
      exact (sum_words _ (fun _ => rfl) _).trans g.2.2.1

/-- STATUS: in a call that passes `fine`, plan and text agree on the number of words that are read and on the number that are written or returned (leftmost: `leftmost_sizes`). -/
theorem table_sizes {C : Curve} {F lanes k P} (h : Pair C F) (f : fine C.toParams F lanes k) (e : plan C.toParams F lanes sizes k = some P) (l : ¬ P.rel matches .leftmost) :
    ∀ j ∈ texts C.toParams F P.rel, reads j.2.1 = taken P ∧ writes j.2.1 = (shape P k.count).sum := fun j hj => by
  have t : ¬ P.rel matches .unit .. | .look .. | .six .. | .three _ | .touch .. | .readDER _ | .writeDER _ | .weave .. | .leftmost := by
    revert hj l; cases P.rel <;> simp [texts]
  have s := texts_sizes h _ l j hj
  simp only [fine, sound, e, good, fits, Bool.and_eq_true] at f
  have g := f.1.2.1.1.2
  refine ⟨s.1.trans (plan_sizes e t).symm, s.2.trans ?_⟩
  split at g <;> first | (rename_i r; rw [r] at t; exact absurd rfl t) | (simp only [Bool.and_eq_true, beq_iff_eq] at g; exact g.1.1.symm)

/-- STATUS: the relations that have no line in `texts` occur with the arguments of their own theorems only: `wordUnits_ok`, `scanThree`, `touch`, `der` and those on the units of vectors. -/
theorem own_theorems {c F lanes Z k P} (e : plan c F lanes Z k = some P) : match P.rel with
    | .six u a l => u = k.name ∧ u ∈ wordUnits ∧ F.heaviest = 1 ∧ (wordTask u a l).isSome
    | .three g => k.name = "scanThree" ∧ g ∈ [1, 2, 4, 8, 16, 32, 64]
    | .touch a b n => k.name = "touch" ∧ (a, b, n) ∈ Z.touches
    | .readDER n => k.name = "readDER" ∧ n = c.bytes
    | .writeDER n => k.name = "writeDER" ∧ n = c.bytes
    | .unit u l => u ∈ F.vec.units ∧ k.name = u ++ F.vec.suffix ∧ (F.vec.task u (fun _ => 0) l).isSome
    | .look len off n l => k.name = "scan" ++ F.vec.suffix ∧ (F.vec.scan len off n l).isSome
    | _ => True := by
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; trivial) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars)
    all_goals first | trivial | (simp_all; done) | skip
    exact ⟨List.mem_of_find?_eq_some ‹Vector.unit _ _ = _›, (beq_iff_eq.1 (List.find?_some (p := fun x => x ++ F.vec.suffix == k.name) ‹Vector.unit _ _ = _›)).symm, by simp_all⟩
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; trivial) | (cases e; simp_all; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; simp_all)

end NistP.GoSmall.Trace.Link.Tie
