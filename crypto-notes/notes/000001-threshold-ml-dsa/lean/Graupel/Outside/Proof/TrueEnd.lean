import Graupel.Outside.Proof.TrueStep
/-! From vouchers to true bytes, off collisions -/
noncomputable section
namespace Graupel.Outside.Truth
open Classical Finset Function Common Common.Threshold Common.Hop Form
variable {Λ : Form} (g : (z : Oracle) → z.Ans)

abbrev In (Λ : Form) := Hashed Λ.V Λ.W.Entries
def outOf (table : Table) (q : Query) : Option (Λ.Block ⊕ Ciphertext) := eval g (Λ.blocks table q >>= fun l => Λ.output table l q.step)
def taskOf (γ : Group Λ.W.Entries) (q : Query) : In Λ := .base (.task (Λ.hash (.group γ)) q.t)
def batchOf (γ : Group Λ.W.Entries) (q : Query) : In Λ := .base (.batch (Λ.hash (taskOf γ q)) q.L q.coin)
def allOf (γ : Group Λ.W.Entries) (q : Query) : In Λ := .base (.blocks (Λ.hash (batchOf γ q))
  ((eval g (Λ.blocks (eval g (load γ.pub)) q)).map fun B => Λ.hash (.block (Λ.digests B))))
theorem eval_evaluate (γ : Group Λ.W.Entries) (q : Query) : eval g (Λ.evaluate γ q) =
    ([.group γ, taskOf γ q, batchOf γ q, allOf g γ q] ++ (outOf g (eval g (load γ.pub)) q).elim [] Λ.parts,
      (outOf g (eval g (load γ.pub)) q).bind fun y =>
        (Λ.string (Λ.hash (batchOf γ q)) (Λ.hash (allOf g γ q)) q.step y).map (y, ·)) := by
  simp only [evaluate, eval_bind, eval_pure, outOf]; rfl
theorem query_ext {q q' : Query} (e1 : q.t = q'.t) (e2 : q.L = q'.L) (e3 : q.coin = q'.coin) (e4 : q.step = q'.step) : q = q' := by
  cases q; cases q'; cases e1; cases e2; cases e3; cases e4; rfl
/-- No two inputs of the list lie apart under one hash. -/
def Free (l : List (In Λ)) : Prop := ∀ a ∈ l, ∀ b ∈ l, Λ.hash a = Λ.hash b → ¬ a.Apart b
theorem ne_of_apart {a b : In Λ} (h : a.Apart b) : a ≠ b := by
  rintro rfl
  cases a <;> exact h rfl
theorem Free.of {l : List (In Λ)} (h : ∀ a ∈ l, ∀ b ∈ l, Λ.hash a = Λ.hash b → a = b) : Free l :=
  fun a ha b hb e apart => ne_of_apart apart (h a ha b hb e)
/-- On data that kid reads alike, a blind evaluation forms the same blocks and outputs. -/
theorem loads_alike (blind : Λ.V.Blind) {p p' : Published} (same : kidPart p = kidPart p') :
    Λ.blocks (eval g (load p)) = Λ.blocks (eval g (load p')) ∧ Λ.output (eval g (load p)) = Λ.output (eval g (load p')) := by
  obtain ⟨ρ, t, seed, a, b⟩ := p
  obtain ⟨ρ', t', seed', a', b'⟩ := p'
  simp only [kidPart, Prod.mk.injEq] at same
  obtain ⟨rfl, h, rfl, rfl, rfl⟩ := same
  obtain ⟨e1, e2, e3⟩ := blind (eval g (load ⟨ρ, t', seed, a, b⟩)) t h
  have e : eval g (load ⟨ρ, t, seed, a, b⟩) = { eval g (load ⟨ρ, t', seed, a, b⟩) with t } := rfl
  rw [e]
  exact ⟨funext fun x => by simp only [Form.blocks, e1], funext fun l => funext fun s => by cases s <;> simp only [output, e2, e3]⟩
theorem outOf_alike (blind : Λ.V.Blind) {p p' : Published} (same : kidPart p = kidPart p') (q) :
    outOf g (eval g (load p)) q = outOf (Λ := Λ) g (eval g (load p')) q := by
  rw [outOf, outOf, (loads_alike g blind same).1, (loads_alike g blind same).2]
variable {g} {l : List (In Λ)} (free : Free l) {γ γ' : Group Λ.W.Entries} {q q' : Query}
include free
theorem same_batch (h : (eval g (Λ.evaluate γ q)).1 ⊆ l) (h' : (eval g (Λ.evaluate γ' q')).1 ⊆ l)
    (e : Λ.hash (batchOf γ q) = Λ.hash (batchOf γ' q')) : kidPart γ.pub = kidPart γ'.pub ∧ q.t = q'.t ∧ q.L = q'.L ∧ q.coin = q'.coin := by
  rw [eval_evaluate] at h h'
  have e1 : batchOf γ q = batchOf γ' q' := not_not.1 (free _ (h (by simp)) _ (h' (by simp)) e)
  simp only [batchOf, Hashed.base.injEq, HashInput.batch.injEq] at e1
  have e2 : taskOf γ q = taskOf γ' q' := not_not.1 (free _ (h (by simp)) _ (h' (by simp)) e1.1)
  simp only [taskOf, Hashed.base.injEq, HashInput.task.injEq] at e2
  exact ⟨not_not.1 (free (.group γ) (h (by simp)) (.group γ') (h' (by simp)) e2.1), e2.2, e1.2⟩
theorem same_all (h : (eval g (Λ.evaluate γ q)).1 ⊆ l) (h' : (eval g (Λ.evaluate γ' q')).1 ⊆ l)
    (e : Λ.hash (allOf g γ q) = Λ.hash (allOf g γ' q')) : kidPart γ.pub = kidPart γ'.pub ∧ q.t = q'.t ∧ q.L = q'.L ∧ q.coin = q'.coin := by
  have e1 : allOf g γ q = allOf g γ' q' := not_not.1 (free _ (h (by rw [eval_evaluate]; simp)) _ (h' (by rw [eval_evaluate]; simp)) e)
  simp only [allOf, Hashed.base.injEq, HashInput.blocks.injEq] at e1
  exact same_batch free h h' e1.1
theorem same_part {c c' : RQ} (h : .part c ∈ l) (h' : .part c' ∈ l) (e : Λ.hash (.part c) = Λ.hash (.part c')) : c = c' :=
  Hashed.part.inj (not_not.1 (free _ h _ h' e))
omit free in
theorem vouched_out {y s} (h : (eval g (Λ.evaluate γ q)).2 = some (y, s)) : outOf g (eval g (load γ.pub)) q = some y ∧
    Λ.string (Λ.hash (batchOf γ q)) (Λ.hash (allOf g γ q)) q.step y = some s ∧ Λ.parts y ⊆ (eval g (Λ.evaluate γ q)).1 := by
  rw [eval_evaluate] at h ⊢
  obtain ⟨y', e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s', e', h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨e, e', by rw [e]; exact List.subset_append_right _ _⟩
omit free in
theorem mem_parts (B : Λ.Block) : (∀ j, .part (B.1 j).1 ∈ Λ.parts (.inl B)) ∧ (∀ j, .part (B.1 j).2 ∈ Λ.parts (.inl B)) ∧
    .rest B.2.1 ∈ Λ.parts (.inl B) := by
  refine ⟨fun j => ?_, fun j => ?_, by simp [parts]⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
  · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩)
variable (blind : Λ.V.Blind) {f : (c : Call Λ.E) → c.Ans} {x : Λ.W.Entries} (hf : ∀ y, f (.hash y) = Λ.hash (Λ.outer x y)) {p : Secrets}
  (kid : p.handle = Λ.hash (.group γ)) (table : eval g (load γ.pub) = p.table) {D : Finset Member} {b : Λ.W.Book}
  (asked : ∀ s, Passed D p.id b s → ∃ γ' q' y, (eval g (Λ.evaluate γ' q')).2 = some (y, s) ∧ (eval g (Λ.evaluate γ' q')).1 ⊆ l)
  {took : List (Line Λ)} (backed : ∀ τ ∈ took, Backed f D p took b τ)
  (own : ∀ τ ∈ took, (eval g (Λ.evaluate γ τ.1)).1 ⊆ l ∧ Λ.parts (τ.2.map (·.block) id) ⊆ l)
omit free in
include hf kid in
theorem sid_eq (q : Query) : sidOf f p q.t q.L q.coin = Λ.hash (batchOf γ q) := by
  simp only [sidOf, hf, outer, batchOf, taskOf, kid]
include blind hf kid table asked backed own
theorem true_block {y} (h : (q, .inl y) ∈ took) : Λ.Matches p.id q.t (.inl y) (outOf g p.table q) := by
  obtain ⟨n, step, meets, pass⟩ := backed _ h
  obtain ⟨γ', q', y', e, sub⟩ := asked _ pass
  obtain ⟨out, str, parts⟩ := vouched_out e
  obtain ⟨mine, mine'⟩ := own _ h
  rcases q' with ⟨t', L', coin', _ | _ | _⟩ <;> rcases y' with B | ct <;> simp only [string, reduceCtorEq, Option.some.injEq] at str
  rw [sid_eq hf kid, Vouched.block.injEq] at str
  obtain ⟨same, e1, e2, e3⟩ := same_batch free sub mine str.1
  obtain rfl : q = ⟨t', L', coin', .block n⟩ := query_ext e1.symm e2.symm e3.symm step
  obtain ⟨-, rfl, d⟩ := str
  rw [outOf_alike g blind same, table] at out
  rw [out]
  have a := mem_parts B
  have a' := mem_parts y.block
  refine ⟨d.symm, fun j => ?_, fun least j => ?_, fun ahead => ?_⟩
  · exact same_part free (mine' (a'.2.1 j)) (sub (parts (a.2.1 j))) ((meets.1 j).trans (by rw [← d]; rfl))
  · exact same_part free (mine' (a'.1 j)) (sub (parts (a.1 j))) ((meets.2.1 least j).trans (by rw [← d]; rfl))
  · exact Hashed.rest.inj (not_not.1 (free _ (mine' a'.2.2) _ (sub (parts a.2.2)) ((meets.2.2 ahead).trans (by rw [← d]; rfl))))
theorem formed_eq {rid} (h : Formed f p took rid q.t q.L q.coin) : rid = Λ.hash (allOf g γ q) := by
  obtain ⟨gs, mem, rfl⟩ := h
  rw [hf, sid_eq hf kid, allOf, table]
  refine congrArg (fun l => Λ.hash (.base (.blocks _ l))) ?_
  have one (n) := true_block free blind hf kid table asked backed own (mem n)
  simp only [outOf, Form.blocks, output, eval_bind, eval_map, eval_pure, eval_each, eval_call] at one ⊢
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun n => ?_)
  have := one n
  rw [List.getElem?_ofFn, dif_pos (show (n.castLE q.t.extra.2).val < _ from n.2)] at this
  exact congrArg (fun d => Λ.hash (.block d)) this.1
theorem true_ct {ct} (h : (q, .inr ct) ∈ took) : Λ.Matches p.id q.t (.inr ct) (outOf g p.table q) := by
  obtain ⟨rid, formed, pass⟩ := backed _ h
  obtain rfl := formed_eq free blind hf kid table asked backed own formed
  obtain ⟨mine, mine'⟩ := own _ h
  have last {γ' q' ct'} (sub : (eval g (Λ.evaluate γ' q')).1 ⊆ l) (parts : Λ.parts (.inr ct') ⊆ (eval g (Λ.evaluate γ' q')).1)
      (out : outOf (Λ := Λ) g (eval g (load γ'.pub)) q' = some (.inr ct')) (e : Λ.hash (allOf g γ' q') = Λ.hash (allOf g γ q))
      (step : q'.step = q.step) (both : Λ.both ct' = Λ.both ct) : Λ.Matches p.id q.t (.inr ct) (outOf g p.table q) := by
    obtain ⟨same, e1, e2, e3⟩ := same_all free sub mine e
    obtain rfl : q' = q := query_ext e1 e2 e3 step
    rw [outOf_alike g blind same, table] at out
    rw [out]
    exact Prod.ext
      (same_part free (mine' (by simp [Form.parts])) (sub (parts (by simp [Form.parts]))) (congrArg Prod.fst both).symm)
      (same_part free (mine' (by simp [Form.parts])) (sub (parts (by simp [Form.parts]))) (congrArg Prod.snd both).symm)
  rcases pass with ⟨a, c, step, pass⟩ | ⟨a, c, v, step, pass⟩ <;> obtain ⟨γ', q', y', e, sub⟩ := asked _ pass <;>
    obtain ⟨out, str, parts⟩ := vouched_out e <;> rcases q' with ⟨t', L', coin', _ | _ | _⟩ <;> rcases y' with B | ct' <;>
    simp only [string, reduceCtorEq, Option.some.injEq, Vouched.value.injEq, Vouched.verdict.injEq] at str
  · exact last sub parts out str.1 (by rw [step, str.2.1, str.2.2.1]) str.2.2.2
  · exact last sub parts out str.1 (by rw [step, str.2.1, str.2.2.1, str.2.2.2.1]) str.2.2.2.2
theorem all_true : ∀ τ ∈ took, Λ.Matches p.id τ.1.t τ.2 (outOf g p.table τ.1)
  | (_, .inl _), h => true_block free blind hf kid table asked backed own h
  | (_, .inr _), h => true_ct free blind hf kid table asked backed own h
end Graupel.Outside.Truth
