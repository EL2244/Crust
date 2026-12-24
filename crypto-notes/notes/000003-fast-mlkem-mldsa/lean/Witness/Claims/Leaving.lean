import TCB.Left
import Witness.Claims.Run
/-! # An evaluator for `Run` -/
namespace PQ.Leaving
open NistP.Edge Controls

structure Result where
  e : End
  v : Array Val
  m : Mem
  l : List Event
  r : List (Array Cell)

def Result.after (x : Result) (l : List Event) (r : List (Array Cell)) : Result := { x with l := x.l ++ l, r := x.r ++ r }

/-- Continues with `k` unless the task ended with a jump. -/
def next (o : Option Result) (k : List Val → Result → Option Result) : Option Result :=
  o.bind fun x => match x.e with
    | .ok y => (k y x).map (·.after x.l x.r)
    | .error _ => some x

/-- The contents of the blocks above the first `b`. -/
def above (m : Mem) (b : Nat) : List (Array Cell) := (List.range' b (m.size - b)).map fun i => m[i]!.cells

theorem above_eq (m : Mem) (b) : above m b = freed m b :=
  List.ext_getElem (by simp [above, freed]) fun i p q => by
    have : b + i < m.size := by simp [above] at p; omega
    simp [above, freed, this]

variable (P : Program) (X : Outside) (Λ : Leak)

def go : Nat → Task → Array Val → Mem → Option Result
  | 0, _, _, _ => none
  | _ + 1, .list [], v, m => some ⟨.ok [], v, m, [], []⟩
  | n + 1, .list (a :: r), v, m => next (go n (.code a) v m) fun
    | [y], x => (go n (.list r) x.v x.m).map fun z => { z with e := z.e.map (y :: ·) }
    | _, _ => none
  | n + 1, .call f args, v, m =>
    match P.funcs.lookup f with
    | none => (X f args m).map fun r => ⟨.ok [r.1], v, r.2, Λ f args m ++ [.call f args], []⟩
    | some F => if args.length = F.params ∧ F.params ≤ F.vars then
        (go n (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m).bind fun x =>
          x.e.value.map fun r => ⟨.ok [r.outlive m.size], v, x.m.shrink m.size, x.l ++ [.call f []], above x.m m.size ++ x.r⟩
      else none
  | n + 1, .code (.seq a b), v, m => next (go n (.code a) v m) fun _ x => go n (.code b) x.v x.m
  | n + 1, .code (.ite c a b), v, m => next (go n (.code c) v m) fun
    | [y], x => y.truth.bind fun t => (go n (.code (if t then a else b)) x.v x.m).map (·.after [.turn t] [])
    | _, _ => none
  | n + 1, .code (.scope j s al body), v, m => next (go n (.code s) v m) fun
    | [.int k], x => if j < x.v.size then
        (go n (.code body) (x.v.setIfInBounds j (.ptr ⟨x.m.size, 0, k, 0⟩)) (x.m.push ⟨.replicate k .unset, true, al, none, 0⟩)).map fun z =>
          ⟨z.e.outlive x.m.size, z.v.map (·.outlive x.m.size), z.m.shrink x.m.size, z.l ++ [.word k], above z.m x.m.size ++ z.r⟩
      else none
    | _, _ => none
  | n + 1, .code (.loop body step), v, m => (go n (.code body) v m).bind fun x =>
    if x.e.isOk ∨ x.e = .error .cont then (go n (.code step) x.v x.m).bind fun y =>
      if y.e.isOk then (go n (.code (.loop body step)) y.v y.m).map (·.after (y.l ++ x.l) (y.r ++ x.r))
      else y.e.leaves.map fun e => { y.after x.l x.r with e }
    else x.e.leaves.map fun e => { x with e }
  | n + 1, .code (.call f args), v, m => next (go n (.code f) v m) fun
    | [.fn g], x => next (go n (.list (arguments args)) x.v x.m) fun xs y => if closed args = true ∧ .unset ∉ xs then go n (.call g xs) y.v y.m else none
    | _, _ => none
  | n + 1, .code c, v, m => (operands c).bind fun a => next (go n (.list a) v m) fun xs x =>
      (action c xs ⟨x.v, x.m, []⟩).map fun r => ⟨r.1.map ([·]), r.2.vars, r.2.mem, r.2.seen, []⟩

variable {P X Λ}

theorem go_op {n c a v m} (h : operands c = some a) : go P X Λ (n + 1) (.code c) v m = next (go P X Λ n (.list a) v m) fun xs x =>
    (action c xs ⟨x.v, x.m, []⟩).map fun r => ⟨r.1.map ([·]), r.2.vars, r.2.mem, r.2.seen, []⟩ := by
  cases c <;> cases h <;> rfl

theorem next_some {o k z} (h : next o k = some z) :
    (∃ j, z.e = .error j ∧ o = some z) ∨ ∃ y v m l r w, o = some ⟨.ok y, v, m, l, r⟩ ∧ k y ⟨.ok y, v, m, l, r⟩ = some w ∧ z = w.after l r := by
  obtain ⟨⟨_ | _, _, _, _, _⟩, a, b⟩ := Option.bind_eq_some_iff.1 h
  · cases b; exact .inl ⟨_, rfl, a⟩
  · obtain ⟨_, c, d⟩ := Option.map_eq_some_iff.1 b; exact .inr ⟨_, _, _, _, _, _, a, c, d.symm⟩

/-- Each rule of `Run` keeps what its parts have left. -/
theorem of_go : ∀ {n t v m z}, go P X Λ n t v m = some z → Run P X Λ t v m z.e z.v z.m z.l z.r
  | 0, _, _, _, _, h => by cases h
  | _ + 1, .list [], _, _, _, h => by cases h; exact .nil
  | n + 1, .list (a :: r), _, _, _, h => by
    rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
    · exact e ▸ .consJump (e ▸ of_go a)
    · split at b
      · obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b; exact .cons (of_go a) (of_go c)
      · cases b
  | n + 1, .call f args, _, _, _, h => by
    rw [go] at h; split at h
    · obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact .outside ‹_› a
    · split at h
      · obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b
        rw [above_eq]
        exact .inside ‹_› (And.left ‹_›) (And.right ‹_›) (of_go a) c
      · cases h
  | n + 1, .code c, _, _, _, h => by
    cases ho : operands c with
    | some a =>
      rw [go_op ho] at h
      rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
      · exact e ▸ .opJump ho (e ▸ of_go a)
      · obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b; exact .op ho (of_go a) c
    | none =>
      cases c <;> try (cases ho; done)
      case seq =>
        rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
        · exact e ▸ .jump (.inl ⟨_, rfl⟩) (e ▸ of_go a)
        · exact .seq (of_go a) (of_go b)
      case ite =>
        rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
        · exact e ▸ .jump (.inr (.inl ⟨_, _, rfl⟩)) (e ▸ of_go a)
        · split at b
          · obtain ⟨_, t, b⟩ := Option.bind_eq_some_iff.1 b
            obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b
            simpa [Result.after] using Run.ite (of_go a) t (of_go c)
          · cases b
      case scope =>
        rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
        · exact e ▸ .jump (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) (e ▸ of_go a)
        · split at b
          · split at b
            · obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b
              simpa [Result.after, above_eq] using Run.scope (of_go a) ‹_› (of_go c)
            · cases b
          · cases b
      case loop =>
        obtain ⟨⟨e1, _, _, _, _⟩, a, b⟩ := Option.bind_eq_some_iff.1 h
        split at b
        · obtain ⟨⟨e2, _, _, _, _⟩, c, d⟩ := Option.bind_eq_some_iff.1 b
          rcases e2 with j | x
          · obtain ⟨_, k, rfl⟩ := Option.map_eq_some_iff.1 d; exact .leaveNext (of_go a) ‹_› (of_go c) k
          · obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 d; exact .again (of_go a) ‹_› (of_go c) (of_go g)
        · rename_i no
          obtain ⟨_, k, rfl⟩ := Option.map_eq_some_iff.1 b
          rcases e1 with j | _
          · exact .leave (of_go a) (fun q => no (.inr (congrArg _ q))) k
          · cases k
      case call =>
        rcases next_some h with ⟨_, e, a⟩ | ⟨x, _, _, _, _, _, a, b, rfl⟩
        · exact e ▸ .jump (.inr (.inr (.inr ⟨_, rfl⟩))) (e ▸ of_go a)
        · split at b
          · rcases next_some b with ⟨_, e, c⟩ | ⟨xs, _, _, _, _, _, c, d, rfl⟩
            · exact show Run _ _ _ _ _ _ (Result.e _) _ _ _ _ from e ▸ .callJump (of_go a) (e ▸ of_go c)
            · split at d
              · simpa [Result.after] using Run.call (of_go a) (And.left ‹_›) (of_go c) (And.right ‹_›) (of_go d)
              · cases d
          · cases b
      all_goals cases h

end PQ.Leaving
