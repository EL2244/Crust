import Graupel.Turns.Crew.Proof.FollowPureBase
/-! # Graupel by turns: the value of each of Graupel's steps at a table -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} {C : Finset Party} {s : State E} {r : ℕ} {g : (x : Call E) → x.Ans} {v : ℕ → Digest} {u : Digest}

/-! ## States -/
theorem lowered_put (x y) : lowered (s.put r x) (update v r y) = (lowered s v).put r (lowRun y x) := by
  simp only [lowered, State.put]; congr 1; funext k
  by_cases e : k = r
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem lowered_kept (x) : lowered (s.put r x) (update v r (v r)) = (lowered s v).put r (lowRun (v r) x) := lowered_put ..
theorem lowered_store (rid b) : lowered (s.store rid b) v = (lowered s v).store rid b := rfl
theorem bare_put (x) : bare C (s.put r x) = (bare C s).put r (bareRun x) := by
  simp only [bare, State.put]; congr 1; funext k
  by_cases e : k = r
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem bare_store (rid b) : bare C (s.store rid b) = (bare C s).store rid (bareBatch b) := by
  simp only [bare, State.store]; congr 1; funext k
  by_cases e : k = rid
  · subst e; simp only [update_self, Option.map_some]
  · simp only [update_of_ne e]
theorem put_put (x y) : (s.put r x).put r y = s.put r y := by simp only [State.put, update_idem]
theorem store_store (rid b b') : (s.store rid b).store rid b' = s.store rid b' := by simp only [State.store, update_idem]
theorem run_put (x) : (s.put r x).run r = x := update_self ..
theorem run_put_ne {r'} (h : r' ≠ r) (x) : (s.put r x).run r' = s.run r' := update_of_ne h ..
theorem bare_alive {rid} : (bare C s).Alive rid ↔ s.Alive rid := by
  have e : (bare C s).batch rid = (s.batch rid).map bareBatch := rfl
  unfold State.Alive; rw [e]
  rcases s.batch rid with _ | _ | _ | _ <;> simp [bareBatch]
theorem halt_run : (halt s r).run r = .idle := by unfold halt; split <;> exact update_self ..
theorem halt_ne {r'} (h : r' ≠ r) : (halt s r).run r' = s.run r' := by unfold halt; split <;> exact update_of_ne h ..
theorem lowered_halt : lowered (halt s r) (update v r (v r)) = halt (lowered s v) r := by
  have e : (lowered s v).run r = lowRun (v r) (s.run r) := rfl
  unfold halt; rw [e]
  cases s.run r <;> simp only [lowRun, lowered_store, lowered_kept]
theorem bare_halt : bare C (halt s r) = halt (bare C s) r := by
  have e : (bare C s).run r = bareRun (s.run r) := rfl
  unfold halt; rw [e]
  cases s.run r <;> simp only [bareRun, bare_store, bare_put, bareBatch]

/-! ## Steps -/
variable {t : Task} {string : Seed} {tid rid view : Digest} {own : Opener} {L : ByParty Digest}
theorem step_list {c} (h : s.run r = .coinCommitted t string tid own c) : Graupel.step s r (.coinCommitments L) =
    if On (· ∈ t.signers) L ∧ L s.secrets.id = some c then pure (.coinOpener own, s.put r (.coinOpened t string tid own L))
    else pure (.dropped, halt s r) := by simp only [Graupel.step, halt, h]
/-- The blocks and the identifier of a batch. -/
def toss (tb : Table) (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) :
    Graupel.Code E (Option (List E.Block × Digest)) :=
  openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o >>= fun
  | none => pure none
  | some pieces => do
    let coin ← oracle (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
    let α ← each (t.extra + 1) fun b => oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id)
    let blocks := List.ofFn fun b => E.eval tb (α b)
    let rid ← hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b)))
    pure (some (blocks, rid))
theorem public_toss (tb t tid L o) : Only Public (toss (E := E) tb t tid L o) := by
  refine (only_openAll (fun _ _ => only_call trivial) ..).bind fun y => ?_
  cases y
  · trivial
  refine Only.bind (only_call trivial) fun _ => Only.bind (only_each fun _ => Only.bind (only_call trivial) fun _ => only_call trivial) fun _ => ?_
  exact Only.bind (only_call trivial) fun _ => Only.bind (only_mapM (fun b => only_call (x := Call.hash (.block b)) trivial) _) fun _ =>
    Only.bind (only_call trivial) fun _ => trivial
theorem step_toss {o} (h : s.run r = .coinOpened t string tid own L) : eval g (Graupel.step s r (.coinOpeners o)) =
    if ¬ (On (· ∈ t.signers) o ∧ o s.secrets.id = some own) then (.dropped, halt s r) else
    match eval g (toss s.secrets.table t tid L o) with
    | none => (.dropped, halt s r)
    | some y => if (∀ b ∈ y.1, E.passes b) ∧ s.batch y.2 = none then
        let k (a : Attempt) := y.1[a.val / 7]?.map fun b => eval g (commitW s.secrets t.signers string y.2 a b)
        (.commitments y.2 fun a => (k a).map (·.2),
          (s.put r (.bound y.2)).store y.2 (.committed t fun a => (k a).map fun v => (v.1, v.2.1)))
      else (.dropped, halt s r) := by
  simp only [Graupel.step, halt, h]
  split_ifs
  swap
  · rfl
  delta toss
  rw [eval_bind, eval_bind]
  cases eval g (openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o)
  · rfl
  simp only [eval_bind, eval_pure]
  split_ifs
  · simp only [eval_bind, eval_pure, eval_forEach]
  · rfl
theorem viewless_toss {o} : Only Viewless (Graupel.step s r (.coinOpeners o)) := by
  have hash (y) (h : Viewless (E := E) (.hash y)) : Only Viewless (Graupel.hash (E := E) y) := only_call h
  have ask (y) : Only Viewless (oracle (E := E) y) := only_call trivial
  cases h : s.run r <;> simp only [Graupel.step, h]
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine only_forEach fun _ _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | exact hash _ trivial
    | with_reducible exact ask _
    | with_reducible exact viewless_commitW ..
    | split
    | exact trivial
theorem step_bodies {x kept} (h : s.run r = .bound rid) (hb : s.batch rid = some (.committed t kept)) :
    Graupel.step s r (.bodies x) = if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧
        (kept a).elim ((x a).1 = 0) fun v => (x a).2 s.secrets.id = some v.2 then hash (.bodies rid x) >>= fun view =>
      pure (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1))) else pure (.dropped, halt s r) := by
  simp only [Graupel.step, halt, h, hb]; rfl
theorem step_bodies_no {x} (h : s.run r = .bound rid) (hb : ∀ t kept, s.batch rid ≠ some (.committed t kept)) :
    Graupel.step s r (.bodies x) = pure (.refused, s) := by
  rcases e : s.batch rid with _ | _ | _ | _ <;> first | exact (hb _ _ e).elim | simp only [Graupel.step, h, e]
/-- The opened sum of attempt a, and its challenge. -/
def pick (A : Mat) (t : Task) (rid : Digest) (μ : Bytes) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Graupel.Code E (Option (Option Pick)) :=
  openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
  | none => pure none
  | some streams => some <$> pickChallenge A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)
theorem only_picked {P : Call E → Prop} (ora : ∀ z, P (.oracle z)) (A t rid μ x o a) : Only P (pick A t rid μ x o a) := by
  refine (only_openAll (fun _ _ => only_call (ora _)) ..).bind fun y => ?_
  cases y
  · trivial
  · exact Only.map (only_pick (fun _ => ora _) ..)
variable {μ : Bytes} {x : Bodies}
theorem step_openers {kept o} (h : s.run r = .opened t rid view μ x kept) : Graupel.step s r (.openers o) =
    if ¬ s.Alive rid then pure (.refused, s) else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
      ∀ v ∈ kept a, o a s.secrets.id = some v.opener then pure (.dropped, halt s r) else
    forEach kept (fun a _ => pick s.secrets.table.A t rid μ x o a) >>= fun c =>
      if ∃ a, c a = some none then pure (.dropped, halt s r) else hash (.openers view o) >>= fun view' =>
        (fun y => (.valueShares y, s.put r (.told t rid view' fun a => (kept a).bind fun k => (c a).join.join.bind fun z => some (k, z)))) <$>
          forEach (fun a => (kept a).bind fun k => (c a).join.join.bind fun z => some (k, z)) (shareValue s.secrets t.signers view') := by
  simp only [Graupel.step, halt, h]; rfl
theorem step_values {live v'} (h : s.run r = .told t rid view live) : Graupel.step s r (.values v') =
    if ¬ s.Alive rid then pure (.refused, s) else if ¬ On (fun a => (live a).isSome) v' then pure (.dropped, halt s r) else
    hash (.values view v') >>= fun view' => (fun y => (.responseShares y, s.put r .idle)) <$>
      forEach (fun a => (live a).bind fun k => (v' a).bind fun v => some (k, v)) (shareResponse s.secrets t.signers rid view') := by
  simp only [Graupel.step, halt, h]; rfl
end Graupel.Turns.Crew.Follow
