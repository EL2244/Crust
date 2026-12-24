import GyreHelped.Links.Proof.Follow.FactsShape
/-! # Moves of the ideal game on a whole table, and two invariants of its states -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {k : ℕ}

/-- The values of the ideal game's oracles on the whole table. -/
def Ctx.ora (X : Ctx p L κ) (x : Empty ⊕ Oracle p L) : Two (fun _ => Unit) Oracle.Reply x := eval X.g (oracleOf (κ := κ) x)
theorem ideal_state (X : Ctx p L κ) (mv : Engine.Move p L) (I : Engine.State p L) :
    (X.ideal mv I).2 = (eval X.ora (answer X.H X.E X.sl X.ω mv I)).2 := by
  cases mv
  case round3 a j psi psi' =>
    simp only [Ctx.ideal, answerD, Engine.answerWith]
    generalize I.took a j = y1; generalize a.pub = y2; generalize I.msg1 a j = y3; generalize I.e2 a j = y4
    generalize holderKey X.E X.sl X.ω I j a.1.rid.run = y5
    rcases y1 with _ | y1 <;> rcases y2 with _ | ⟨_ | _, y2⟩ <;> rcases y3 with _ | y3 <;> rcases y4 with _ | y4 <;>
      rcases y5 with _ | ⟨y5, y6, y7⟩ <;> try rfl
    dsimp only
    by_cases c : I.v3 a j = none
    · rw [if_pos c, if_pos c]
      simp only [digest, pure_bind]
      split_ifs <;> simp only [eval_bind, eval_pure]
    · rw [if_neg c, if_neg c]; rfl
  all_goals exact congrArg Prod.snd (eval_via ..)
theorem ideal_next (X : Ctx p L κ) (mv : Engine.Move p L) (I : Engine.State p L) : Next X.H X.E X.sl X.ω I (X.ideal mv I).2 :=
  ⟨mv, (eval X.ora (answer X.H X.E X.sl X.ω mv I)).1, fun h => eval_leaves X.ora h (by rw [ideal_state])⟩

/-- The process that a move names. -/
def procOf : Engine.Move p L → Option PId
  | .deal n _ | .take n .. | .send n | .shown n _ | .echo n | .pass n | .lists n _ | .sealed n _ | .toss n => some n
  | _ => none
variable {Q : Type} {R : Q → Type} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
theorem answer_proc {mv : Engine.Move p L} {n} (h : procOf mv = some n) (s) {P : Engine.State p L → Prop}
    (hP : Leaves (fun y => P y.2) (Engine.procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s)) :
    Leaves (fun y => P y.2) (answer (Q := Q) (R := R) H E sl ω mv s) := by
  cases mv <;> cases h <;> exact hP
theorem answer_proc_eval (g : (x : Q ⊕ Oracle p L) → Two R Oracle.Reply x) {mv : Engine.Move p L} {n} (h : procOf mv = some n) (s) :
    (eval g (answer (Q := Q) (R := R) H E sl ω mv s)).2 =
      (eval g (Engine.procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s)).2 := by
  cases mv <;> cases h <;> rfl
/-- What a move of no process changes. -/
structure Aside (s s' : Engine.State p L) : Prop where
  born : s'.born = s.born
  said : ∀ e ∈ s'.said, e ∈ s.said ∨ ∃ lab, e.2 = .label lab
  keys : ∀ x ∈ s'.keys, x ∈ s.keys ∨ x.view = []
  batches : ∀ x ∈ s'.batches, x ∈ s.batches ∨ x.view = []
theorem Aside.of {s s' : Engine.State p L} (h1 : s'.born = s.born) (h2 : s'.said = s.said) (h3 : s'.keys = s.keys)
    (h4 : s'.batches = s.batches) : Aside s s' := ⟨h1, fun _ h => .inl (h2 ▸ h), fun _ h => .inl (h3 ▸ h), fun _ h => .inl (h4 ▸ h)⟩
theorem answer_aside {s : Engine.State p L} (hc : Engine.Core E sl ω s) {mv : Engine.Move p L} (h : procOf mv = none) :
    Leaves (fun y => Aside s y.2) (answer (Q := Q) (R := R) H E sl ω mv s) := by
  have same : Aside s s := .of rfl rfl rfl rfl
  cases mv <;> simp only [procOf, reduceCtorEq] at h <;> simp only [Engine.answerWith]
  case coin => exact leaves_map _ (leaves_all _ fun _ => same)
  case oracle => exact leaves_map _ (leaves_all _ fun _ => same)
  case start =>
    refine leaves_pure _ ?_
    split
    · split_ifs
      · exact ⟨rfl, fun _ h => .inl h, fun _ h => .inl h, fun x h => (List.mem_append.1 h).imp id fun e => by
          rw [List.mem_singleton.1 e]; rfl⟩
      · exact same
    · exact same
  case keygen =>
    refine leaves_pure _ ?_
    split_ifs
    · exact ⟨rfl, fun _ h => .inl h, fun x h => (List.mem_append.1 h).imp id fun e => by rw [List.mem_singleton.1 e]; rfl,
        fun _ h => .inl h⟩
    · exact same
  case join n ns =>
    refine leaves_pure _ ?_
    dsimp only
    split
    · rename_i x hx
      split_ifs with c
      · obtain ⟨j, -, -, -, -, h5, -⟩ := (hc.batch n x hx).own
        exact ⟨rfl, fun _ h => .inl h, fun _ h => .inl h, fun y h => (List.mem_or_eq_of_mem_set h).imp id fun e => by
          rw [e]; exact (h5 c.1).1⟩
      · exact same
    · exact same
  case handoff =>
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => ⟨rfl, fun e h => (List.mem_cons.1 h).symm.imp id fun e' => ⟨_, congrArg Prod.snd e'⟩,
              fun _ h => .inl h, fun _ h => .inl h⟩
          · exact same
        · exact same
      · exact same
    · exact same
  case nonce => refine leaves_pure _ ?_; split_ifs <;> exact .of rfl rfl rfl rfl
  case accept =>
    split
    · refine leaves_pure _ ?_; split_ifs <;> exact .of rfl rfl rfl rfl
    · exact same
  case receive => refine leaves_pure _ ?_; split_ifs <;> exact .of rfl rfl rfl rfl
  case round1 =>
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => .of rfl rfl rfl rfl
      · exact same
    · exact same
  case round2 =>
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => .of rfl rfl rfl rfl
      · exact same
    · exact same
  case round3 =>
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            .of rfl rfl rfl rfl
        · exact .of rfl rfl rfl rfl
      · exact same
    · exact same

section Step
variable {α : Type} (mk : Marks p k) (j : Fin p.M) (cv sent) (c : Plan k Fq α) (mv : Engine.Move p L) (x : Engine.Proc p k) (said : Log p)
theorem snoc_ne {β : Type} (V : List β) (i : β) : V ≠ V ++ [i] := fun h => by simpa using congrArg List.length h
/-- A new entry is an echo, or a sealed list at a send; and a sealed list is accepted only on the helper's own entry. -/
theorem stepPlan_seals : Leaves (fun y => (∀ e ∈ y.2.2, e ∈ said ∨ e = (j, mk.echo x.view) ∨
      x.halted = false ∧ ∃ m v f, mv = .send m ∧ c = .sealed v f ∧ mk.sealOf ≠ none) ∧
    ∀ ps, y.2.1.view = x.view ++ [.sealed ps] → j ∉ p.Ch → ∃ f v, mk.sealOf = some f ∧ (j, f x.view v) ∈ said)
    (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) := by
  unfold stepPlan
  split
  · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  rename_i hh
  split
  · exact ⟨fun _ h => .inl h, fun ps e => by simp at e⟩
  · exact ⟨fun _ h => .inl h, fun ps e => by simp at e⟩
  · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · dsimp only; split_ifs
    · exact ⟨fun _ h => .inl h, fun ps e => by simp at e⟩
    · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · exact ⟨fun e h => (List.mem_cons.1 h).elim (fun e => .inr (.inl e)) .inl, fun ps e => (snoc_ne _ _ e).elim⟩
  · dsimp only; split_ifs
    · exact ⟨fun _ h => .inl h, fun ps e => by simp at e⟩
    · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · dsimp only; split_ifs
    · exact ⟨fun _ h => .inl h, fun ps e => by simp at e⟩
    · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · exact leaves_map _ (leaves_all _ fun r => ⟨fun _ h => .inl h, fun ps e => by simp at e⟩)
  · dsimp only; split
    · rename_i f hs
      exact ⟨fun e h => (List.mem_cons.1 h).elim (fun _ => .inr (.inr ⟨by simpa using hh, _, _, _, rfl, rfl, by simp [hs]⟩)) .inl,
        fun ps e => (snoc_ne _ _ e).elim⟩
    · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · dsimp only; split
    · rename_i f hs
      split_ifs with h
      · exact ⟨fun _ h => .inl h, fun _ _ hj => ⟨f, _, hs, h.2 j hj⟩⟩
      · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
    · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
  · exact ⟨fun _ h => .inl h, fun ps e => (snoc_ne _ _ e).elim⟩
/-- A new coin in the view is the oracle's. -/
theorem stepPlan_coin (g : (x : Q ⊕ Oracle p L) → Two R Oracle.Reply x) (r) :
    (eval g (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said)).2.1.view = x.view ++ [.coin r] →
      ∃ t f, c = .coin t f ∧ r = g (.inr (.coin (mk.coin (Input.hashed x.view) t))) := by
  unfold stepPlan
  dsimp only
  split
  · exact fun e => (snoc_ne _ _ e).elim
  split
  case h_9 => exact fun e => ⟨_, _, rfl, by simpa [Engine.ask] using e.symm⟩
  all_goals
    simp only [eval_pure]
    repeat' split
    all_goals intro e; first | exact (snoc_ne _ _ e).elim | simp at e
end Step
end GyreHelped.Links
