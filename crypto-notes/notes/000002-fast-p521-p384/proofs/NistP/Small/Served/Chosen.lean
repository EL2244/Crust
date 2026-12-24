import NistP.Small.Served.Obeys
/-! # A set of routines changes some runs; the others are those of the dump without routines -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Expect
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {c i : ℕ}

omit rt in
theorem constant_chosen (c i) : (D.chosen c).constant i = D.constant i := by
  unfold Dump.constant Dump.chosen slot
  congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact List.getElem?_set_ne (by omega)
  · rfl

omit rt in
theorem run_chosen (p : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (h : i ∉ (D.chosen c).own) : (D.chosen c).runOf i = { D.runOf i with consts := (D.chosen c).constants.zipIdx.map (·.swap) } := by
  unfold Dump.runOf
  split; swap; · unfold digestRun; dsimp only
  have k : (D.chosen c).cells = D.cells := by funext x; cases x <;> rfl
  have l (l n) : (D.chosen c).places n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have m (i a b k x y z s) (e : (D.chosen c).place i = D.place i ∧ (i ∈ [0, 2, 15] → (D.chosen c).ahead = D.ahead)) :
      (D.chosen c).make i a b k x y z s = { D.make i a b k x y z s with consts := (D.chosen c).constants.zipIdx.map (·.swap) } := by
    simp only [Dump.make, *, if_ctx_congr Iff.rfl e.2 fun _ => rfl]; rfl
  have n : (D.chosen c).idle = { D.idle with consts := (D.chosen c).constants.zipIdx.map (·.swap) } := by simp only [Dump.idle, Dump.make, *]; rfl
  have b' (j) : (D.chosen c).batch j = { D.batch j with consts := (D.chosen c).constants.zipIdx.map (·.swap) } := by
    have m' (a b k x y z s) := m 99 a b k x y z s (by simp [Dump.place])
    unfold Dump.batch; simp only [k, m', show (D.chosen c).form = D.form from rfl]; split <;> rfl
  simp only [Dump.own, List.mem_append, not_or] at h
  have q : (D.chosen c).plain i = { D.plain i with consts := (D.chosen c).constants.zipIdx.map (·.swap) } := by
    simp only [Dump.plain, Dump.lift, b']
    split <;> cases a : (D.chosen c).has 2 <;> cases b : (D.chosen c).has 3 <;> cases o : (D.chosen c).has 6 <;> simp only [a, b, o, Dump.sums, Consts.sums, Bool.false_and, Bool.or_false, Bool.or_true, Bool.or_self, show (D.chosen c).method = D.method from rfl, p, Bool.and_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, if_true, if_false, show (D.chosen c).method = D.method from rfl] at h ⊢ <;>
      first | done | (exfalso; simp at h; done) | exact n | (rw [n]; rfl) | (rw [n]; done) | (rw [m _ _ _ _ _ _ _ _ (by simp [Dump.place, Dump.ahead, a, b, o, p])] <;> rfl) |
        (by_cases q : D.method = 0 <;> simp only [q, if_true, if_false] <;> first | exact n | (rw [n]; rfl) | (rw [n]; done) | (rw [m _ _ _ _ _ _ _ _ (by simp [Dump.place, Dump.ahead, a, b, o, p])] <;> rfl))
  simp only [Dump.run, q, k]
  congr 2
  split <;> first | rfl | (cases o : (D.chosen c).has 6 <;> simp [o, p] at h ⊢)

omit rt in
theorem tree_chosen {α δ} (p : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (h : i ∉ (D.chosen c).own) (S : SmallBase.Trace.Sig α δ) : treeOf (D.chosen c).consts i S = treeOf D.consts i S := by
  have e : (D.chosen c).consts = { D.consts with base := (D.chosen c).has 2, times := (D.chosen c).has 3, opens := (D.chosen c).has 6 } := by simp only [Dump.consts, constant_chosen]; rfl
  have q : D.consts.base = false ∧ D.consts.times = false ∧ D.consts.opens = false := p
  simp only [Dump.own, List.mem_append, not_or] at h
  rw [e]
  generalize D.consts = K at q
  unfold treeOf program
  split; swap; · rfl
  split <;> cases a : (D.chosen c).has 2 <;> cases b : (D.chosen c).has 3 <;> cases o : (D.chosen c).has 6 <;> simp only [a, b, o, Dump.sums, Consts.sums, Bool.false_and, Bool.or_false, Bool.or_true, Bool.or_self, show (D.chosen c).method = D.method from rfl, q, Bool.and_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
    first | (exfalso; simp at h; done) | rfl

theorem Computes.chosen (p : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (h : i ∉ (D.chosen c).own) {x y} (k : Computes C D R X i x y) : Computes C (D.chosen c) R X i x y := by
  have r := run_chosen p h
  unfold Dump.runOf at r
  have g : (D.chosen c).givenOf i = D.givenOf i := by unfold Dump.givenOf; split <;> [rw [(if_pos ‹_›).symm.trans r, if_pos ‹_›]; rfl]
  have w : (D.chosen c).wantOf i = D.wantOf i := by unfold Dump.wantOf; split <;> [rw [(if_pos ‹_›).symm.trans r, if_pos ‹_›]; rfl]
  intro ι G
  obtain ⟨a, b⟩ := k ι (g ▸ G)
  refine ⟨fun r t => w ▸ a r fun ι' s => tree_chosen p h _ ▸ t ι' s, fun j hj bad => ?_⟩
  have lt : i < 100 := by unfold refusable inRows at hj; split_ifs at hj <;> first | omega | cases hj
  have f : (D.chosen c).refusing i = D.refusing i := by unfold Dump.refusing; rw [(if_pos lt).symm.trans r, if_pos lt]
  exact f ▸ b j hj (by simpa only [Spoilt, Bad, Bad8, constant_chosen, show (D.chosen c).form = D.form from rfl] using bad)

/-- STATUS: a run that the set leaves alone, and that does not ask for the word CHOICE, serves as without routines. -/
theorem Serves.chosen {env p A} {call : Run → Call} (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (h : i ∉ (D.chosen c).own)
    (e : call { D.runOf i with consts := (D.chosen c).constants.zipIdx.map (·.swap) } = call (D.runOf i)) (k : Serves env p A call C D R X i) : Serves env p A call C (D.chosen c) R X i :=
  let ⟨f, a, b⟩ := k
  ⟨f, by rw [run_chosen p0 h, e]; exact a, fun x => (b x).chosen p0 h⟩

end NistP.Small
