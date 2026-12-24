import Graupel.Resets.Proof.MirrorSignClose
/-! # Graupel under copies: step W2 on both sides -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_pure go_bind go_map eval_forEach hashes hashed_first hashed_later hashed_map hashed_hash hashed_forEach put_ne)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m : Memory E} {p : Process E} {q : Thin E} {r : ℕ}

attribute [local irreducible] pickChallenge Up.steer in
/-- The tests and the pick of the real step, when the party's own opener is the listed one. -/
theorem eval_tested (j) (W : Content E) (a o v) (full : On (· ∈ W.t.signers) (W.x a).2) (own : o a j = some v) :
    eval (G.code j) (openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
      | none => pure none
      | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) =
      G.steered ⟨j, W, o, a⟩ v := by
  rw [eval_bind, G.eval_openAll j _ (.w (W.rid G.P) a) (·.2) (fun _ _ => rfl) fun k u => (full k).2 u, steered]
  simp only [own, and_true]
  split_ifs
  · exact (eval_map ..).trans (congrArg some ((G.eval_pick j _ _).trans (congrArg
      (fun v => eval G.D.low (Up.steer (fun z => Wide.table (.top z)) G.P.T.A W.μ ((W.x a).1 - v)))
      (sum_congr rfl fun k u => by simp only [if_pos u, Option.getD_some]))))
  · rfl
theorem Starts.tells {o t rid view μ x kept} (S : G.Starts s m p q r (.openers o)) (e : q.state.run r = .opened t rid view μ x kept) :
    G.Matches s m p q r (.openers o) := by
  obtain ⟨⟨W, o₀⟩, vw, msg, bd, rfl, rfl, rfl, rfl, rfl, took, sent, all⟩ := S.link.opened _ _ _ _ _ _ _ e
  replace vw : q.view r = some (W, o₀) := vw
  dsimp only at e bd took sent all
  let kept' (a : Attempt) := (kept a).map fun k => G.kept q.start.party k.string (W.rid G.P) W.t.signers a k.block
  have e' : (G.fillAt q.start q.state).run r = .opened W.t (W.rid G.P) (W.view G.P) W.μ W.x kept' := by rw [fill_run, e]; rfl
  have has (a) : (kept' a).isSome = (kept a).isSome := Option.isSome_map ..
  by_cases alive : q.state.Alive (W.rid G.P)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e, vw, Option.elim_some]; exact if_pos alive
    · simp only [step, e', fill_alive]; exact if_pos alive
  by_cases form : ∀ a, On (fun k => k ∈ W.t.signers ∧ (kept a).isSome) (o a)
  swap
  · refine S.drop (alive_has alive) ?_ ?_ S.low (.refl _)
    · simp only [thin, e, vw, Option.elim_some]; rw [if_neg (not_not.2 alive), if_pos form]; rfl
    · simp only [real, step, e', fill_alive, has]
      rw [if_neg (not_not.2 alive), if_pos fun u => form fun a => (u a).1]; rfl
  obtain ⟨-, n, bn⟩ := id bd
  have here (a k) (u : kept a = some k) : a ∈ W.I ∧ ∃ b h c, k = ⟨q.start.string, b, 0, 0⟩ ∧
      m.at' q.start.party W.toFixed a = some (⟨q.start.party, q.start.string, W.toFixed, a, b⟩, h, c) := by
    obtain ⟨i, f, fx, rfl⟩ := all a k u
    obtain ⟨b, h, b1, b2⟩ := S.low.at_of fx
    cases bn.symm.trans b1
    exact ⟨i, _, _, _, rfl, b2⟩
  let got (a : Attempt) := G.steered ⟨q.start.party, W, o, a⟩ (G.opW q.start.party q.start.string (W.rid G.P) a)
  obtain ⟨m₁, l1, l2, l3, l4⟩ := go_along (L := kept) (f := fun a _ => some <$> wide (.steer ⟨q.start.party, W, o, a⟩))
    (fun a _ => some (got a)) S.low (fun a _ t => ∀ i ∈ got a, t.steered ⟨q.start.party, W, o, a⟩ = some i)
    (fun _ _ _ _ w u i v => w.steered _ _ (u i v)) fun a k t u l w => by
      obtain ⟨i, b, h, c, -, v⟩ := here a k u
      obtain ⟨c1, c2⟩ := l.reply_steer (z := ⟨q.start.party, W, o, a⟩) (w.at' v) ⟨w.sent.isSome sent, i⟩
      obtain ⟨c3, c4⟩ := S.ask l (c := .steer ⟨q.start.party, W, o, a⟩) trivial
      rw [go_map]
      exact ⟨congrArg some c1, c3, c4, fun i v => c2 i (c1.trans v)⟩
  let res (a : Attempt) := (kept a).bind fun _ => some (got a)
  have right : go G.below (thin G.P q r (.openers o)) m = go G.below (if ∃ a, res a = some none then
        pure (.dropped, ⟨q.start, (q.state.put r .idle).store (W.rid G.P) .dropped, r :: q.used, q.batch, q.view⟩) else
        (fun y => (.valueShares y, ⟨q.start, q.state.put r (.told W.t (W.rid G.P) (W.told G.P o) fun a => do
          pure (← kept a, ← (res a).join.join)), r :: q.used, q.batch, update q.view r (some (W, o))⟩)) <$>
          along (fun a => do pure (← kept a, ← (res a).join.join)) fun a _ => wide (.tell ⟨q.start.party, W, o, a⟩)) m₁ := by
    simp only [thin, e, vw, Option.elim_some]
    rw [if_neg (not_not.2 alive), if_neg (not_not.2 form), go_bind]
    erw [l1]
    rfl
  by_cases own : ∀ a, (kept a).isSome → o a q.start.party = some (G.opW q.start.party q.start.string (W.rid G.P) a)
  swap
  · refine S.drop (alive_has alive) ?_ ?_ l2 l3
    · obtain ⟨a, u, v⟩ : ∃ a, (kept a).isSome ∧ o a q.start.party ≠ some (G.opW q.start.party q.start.string (W.rid G.P) a) := by
        simpa using own
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      have : got a = none := if_neg fun d => v d.2
      rw [right, if_pos ⟨a, by simp only [res, u, this]; rfl⟩]; rfl
    · simp only [real, step, e', fill_alive]
      rw [if_neg (not_not.2 alive), if_pos fun v => own fun a u => ?_]; · rfl
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      obtain ⟨-, b, -, -, rfl, -⟩ := here a k u
      exact (v a).2 (G.kept q.start.party q.start.string (W.rid G.P) W.t.signers a b) (by simp only [kept', u]; rfl)
  have code : step (G.fillAt q.start q.state) r (.openers o) = forEach kept' (fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) >>= fun c =>
      if ∃ a, c a = some none then pure (.dropped, ((G.fillAt q.start q.state).put r .idle).store (W.rid G.P) .dropped) else
        hash (.openers (W.view G.P) o) >>= fun view' => (fun y => (.valueShares y, (G.fillAt q.start q.state).put r
          (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (c a).join.join)))) <$>
          forEach (fun a => do pure (← kept' a, ← (c a).join.join)) (shareValue (G.sec q.start.party) W.t.signers view') := by
    simp only [step, e', fill_alive]
    rw [if_neg (not_not.2 alive)]
    refine if_neg (not_not.2 fun a => ⟨by simpa only [has] using form a, fun v u => ?_⟩)
    obtain ⟨k, w, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨-, b, -, -, rfl, -⟩ := here a k w
    exact own a (Option.isSome_of_mem w)
  have tested : eval (G.code q.start.party) (forEach kept' fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) = res := by
    rw [eval_forEach]; funext a
    cases u : kept a with
    | none => simp only [kept', res, u]; rfl
    | some k =>
      simp only [kept', res, u, Option.map_some]
      exact congrArg some (eval_tested _ W a o _ ((S.low.good.chain.asked (S.low.good.chain.sent sent)).2.2 a (here a k u).1).1
        (own a (Option.isSome_of_mem u)))
  by_cases fail : ∃ a, res a = some none
  · refine S.drop (alive_has alive) ?_ ?_ l2 l3
    · rw [right, if_pos fail]; rfl
    · rw [real, code, eval_bind, tested, if_pos fail]; rfl
  let live (a : Attempt) : Option (Kept E × Pick) := do pure (← kept a, ← (res a).join.join)
  have each (a k) (u : live a = some k) : ∃ b i, let y : Live E := ⟨⟨q.start.party, q.start.string, W.toFixed, a, b⟩, W, o, i⟩
      m₁.live ⟨q.start.party, W, o, a⟩ = some y ∧ k = (⟨q.start.string, b, 0, 0⟩, i) := by
    simp only [live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at u
    obtain ⟨k, u, i, u', rfl⟩ := u
    obtain ⟨-, b, h, c, rfl, v⟩ := here a k u
    have : got a = some (some i) := by
      simp only [res, u, Option.bind_some, Option.join_some] at u'
      exact Option.join_eq_some_iff.1 u'
    exact ⟨b, i, Memory.live_eq.2 ⟨_, i, l3.at' v, l4 a _ u _ this, rfl⟩, rfl⟩
  have fills : (fun a => do pure (← kept' a, ← (res a).join.join)) = fun a => (live a).map fun k =>
      (G.kept q.start.party k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by
    funext a; simp only [live, kept']
    cases kept a <;> cases (res a).join.join <;> rfl
  have listed {y} (u : y ∈ hashes (G.code q.start.party) (hash (.openers (W.view G.P) o) >>= fun view' =>
      (fun y => (Output.valueShares y, (G.fillAt q.start q.state).put r
        (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (res a).join.join)))) <$>
        forEach (fun a => do pure (← kept' a, ← (res a).join.join)) (shareValue (G.sec q.start.party) W.t.signers view'))) :
      y ∈ s.notes.hashed := S.hashed (by rw [code]; exact hashed_later _ (by rw [tested, if_neg fail]; exact u))
  have opens := listed (hashed_first _ (hashed_hash _))
  let val (a : Attempt) := (m₁.live ⟨q.start.party, W, o, a⟩).map G.told
  have re : G.real q r (.openers o) = (.valueShares fun a => (live a).bind fun _ => val a,
      G.fillAt q.start (q.state.put r (.told W.t (W.rid G.P) (W.told G.P o) live))) := by
    rw [real, code, eval_bind, tested, if_neg fail, fills, eval_bind, eval_map, eval_forEach, fill_put]
    refine congrArg (fun y => (Output.valueShares y, _)) (funext fun a => ?_)
    cases u : live a with
    | none => rfl
    | some k =>
      obtain ⟨b, i, y1, rfl⟩ := each a k u
      simp only [val, y1]
      exact congrArg some (G.eval_shareValue (y := ⟨⟨q.start.party, q.start.string, W.toFixed, a, b⟩, W, o, i⟩) rfl (l2.good.honest y1))
  have took' := took.widen (List.Subset.refl _) (after_past (r := r) (x := .openers o) (y := G.real q r (.openers o)))
  have told : Told (p.after r (.openers o) (G.real q r (.openers o))) r o := ⟨_, S.event re nofun, rfl, rfl, _, rfl⟩
  obtain ⟨m₂, t1, t2, t3, t4⟩ := go_along (L := live) (f := fun a _ => wide (.tell ⟨q.start.party, W, o, a⟩)) (fun a _ => val a) l2
    (fun a _ t => (t.told ⟨q.start.party, W, o, a⟩).isSome) (fun _ _ _ _ w u => w.told.isSome u) fun a k t u l w => by
      obtain ⟨b, i, y1, rfl⟩ := each a k u
      have y2 := w.live y1
      obtain ⟨c1, c2⟩ := S.ask l (c := .tell ⟨q.start.party, W, o, a⟩) fun y' u' => by
        cases y2.symm.trans u'
        exact ⟨⟨l2.view y1, opens, listed (hashed_later _ (hashed_map _ (hashed_forEach (i := a)
          (v := G.held ⟨⟨q.start.party, q.start.string, W.toFixed, a, b⟩, W, o, i⟩) (by rw [congrFun fills a, u]; rfl)
          (G.hashed_value ⟨⟨q.start.party, q.start.string, W.toFixed, a, b⟩, W, o, i⟩ _))))⟩,
          _, r, msg, S.of (bd.widen (l3.trans w)), took', told⟩
      obtain ⟨d1, d2⟩ := l.reply_tell y2 c1.calm
      exact ⟨d1.trans (by simp only [val, y1]; rfl), c1, c2, d2⟩
  refine S.ends (b := q.batch) (v := update q.view r (some (W, o))) ?_ re nofun t2 (l3.trans t3)
    (fun _ n => ⟨put_ne _ _ n, update_of_ne n ..⟩) ?_ (fun _ _ u => .inl ⟨u, rfl⟩)
    (.inl ⟨rfl, by rw [Falls.Mirror.put_self]; exact False.elim⟩)
  · rw [right, if_neg fail, go_map]; erw [t1]
  · rw [Falls.Mirror.put_self]
    refine ⟨(W, o), update_self .., msg, bd.widen (l3.trans t3), rfl, rfl, rfl, opens, took', told, fun a k u => ?_⟩
    obtain ⟨b, i, y1, rfl⟩ := each a k u
    exact ⟨_, t3.live y1, rfl, t4 a _ u⟩
end Graupel.Resets.Mirror.Scene
