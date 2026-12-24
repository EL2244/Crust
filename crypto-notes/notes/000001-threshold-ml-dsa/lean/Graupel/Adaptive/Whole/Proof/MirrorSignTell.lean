import Graupel.Adaptive.Whole.Proof.MirrorSignBase
/-! # Step W2 on both sides -/
noncomputable section
namespace Graupel.Falls.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory At Live Content Fixed Seeds)
variable {E : Evaluator} {G : World E} {m : Memory E} {i : Party} {γ : Gate.Record}

theorem steer_later {l A} (low : G.Low l A m γ) {W : Content E} {a o c f msg} (bd : m.bound i W.toFixed = some c)
    (fx : (m.tries i W.toFixed a).fixed = some f) (asked : (m.tries i W.toFixed a).asked = some (W, msg))
    (g : m.Free i ∧ (m.tries i W.toFixed a).sent ∧ (m.tries i W.toFixed a).steered = none) :
    let r := G.ask m γ (.steer i W.toFixed a o); let v := G.D.steered G.P i W a o (G.D.opW i c (W.rid G.P) a)
    r.1 = v ∧ Later i W.toFixed (· = a) m r.2.1 ∧ (r.2.1.tries i W.toFixed a).told = (m.tries i W.toFixed a).told ∧
      (r.2.1.tries i W.toFixed a).closed = (m.tries i W.toFixed a).closed ∧ ∀ p ∈ v, (r.2.1.tries i W.toFixed a).steered = some (o, p) := by
  obtain ⟨c', k, e1, e2⟩ := at_of_fixed low.good fx
  obtain rfl : c = c' := Option.some.inj (bd.symm.trans e1)
  obtain ⟨-, -, -, ⟨u, e3, e4⟩, -⟩ := low.good.chain.asked asked
  cases e2.symm.trans e3
  have w := low.good.grows (G.ask_step m γ (.steer i W.toFixed a o))
  obtain ⟨m', e5, e6⟩ := ans_steer G.D G.κ G.P m γ i a o e2 asked g e4 (r := G.D.opW i c (W.rid G.P) a) (by
    cases q : m.opener k with
    | none => rfl
    | some r => exact low.opener _ _ _ _ e2 r q)
  revert w; rw [ask, e6]
  cases G.D.steered G.P i W a o (G.D.opW i c (W.rid G.P) a) with
  | none =>
    rcases e5 with rfl | rfl
    · exact fun _ => ⟨rfl, .refl, rfl, rfl, nofun⟩
    · exact fun w => ⟨rfl, ⟨⟨⟨w, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
        rfl, rfl, nofun⟩
  | some p =>
    rcases e5 with rfl | rfl <;> exact fun w => ⟨rfl, later_put w rfl rfl rfl rfl rfl rfl rfl rfl rfl, by simp [Memory.put_tries],
      by simp [Memory.put_tries], by simp [Memory.put_tries]⟩
theorem tell_later (good : Wide.Good G.P m) {B a y} (h : m.live i B a = some y) (g : m.Free i ∧ ¬ (m.tries i B a).told) :
    let r := G.ask m γ (.tell i B a)
    r.1 = some (G.D.told G.κ G.P y) ∧ Later i B (· = a) m r.2.1 ∧ (r.2.1.tries i B a).told ∧
      (r.2.1.tries i B a).closed = (m.tries i B a).closed := by
  have w := good.grows (G.ask_step m γ (.tell i B a))
  revert w; rw [ask, ans_tell _ _ _ _ _ _ _ _ h g]
  exact fun w => ⟨rfl, later_put w rfl rfl rfl rfl rfl rfl (Book.send_marked ..) rfl rfl, by simp [Memory.put_tries], by simp [Memory.put_tries]⟩
attribute [local irreducible] pickChallenge Data.steer in
/-- The tests and the pick of the real step, when the party's own opener is the listed one. -/
theorem eval_tested (W : Content E) (a o r) (full : On (· ∈ W.t.signers) (W.x a).2) (own : o a i = some r) :
    eval (G.code i) (openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
      | none => pure none
      | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) =
      G.D.steered G.P i W a o r := by
  rw [eval_bind, G.eval_openAll i _ (.w (W.rid G.P) a) (·.2) (fun _ _ => rfl) fun k u => (full k).2 u, Data.steered]
  simp only [own, and_true]
  split_ifs
  · exact (eval_map ..).trans (congrArg some ((G.eval_pick i _ _).trans (congrArg (fun v => G.D.steer G.P W.μ ((W.x a).1 - v))
      (sum_congr rfl fun k u => by simp only [if_pos u, Option.getD_some]))))
  · rfl
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {run x₀ z}
theorem Starts.tells {o t rid view μ x kept} (S : G.Starts s h m γ i run x₀ (.openers o) z)
    (e : (h.state i).run run = .opened t rid view μ x kept) : G.Ends s h m γ i run x₀ (.openers o) z := by
  obtain ⟨W, msg, fx, c, bd, rfl, rfl, rfl, rfl, rfl, began, all⟩ := S.link.opened _ _ _ _ _ _ _ e
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : (noting h.notes i run (.openers o) z).fixed i (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill i (h.state i)).run run = .opened W.t (W.rid G.P) (W.view G.P) W.μ W.x fun a => (kept a).map fun k =>
      G.kept i k.string (W.rid G.P) W.t.signers a k.block := by simp only [fill, e, fillRun]
  by_cases alive : (h.state i).Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_pos alive, eval_pure]
  have used (a) (u : (kept a).isSome) : a ∈ W.I := by_contra fun n => by simp [(all a).1 n] at u
  have drop {m' γ'} (runs : go G.below (thin G.P (h.state i) (noting h.notes i run (.openers o) z) run (.openers o) z) (m, γ) =
        ((.dropped, ((h.state i).put run .idle).store (W.rid G.P) .dropped, noting h.notes i run (.openers o) z), m', γ'))
      (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run (.openers o) z) =
        (.dropped, ((G.fill i (h.state i)).put run .idle).store (W.rid G.P) .dropped))
      (low : G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) m' γ') (g : Later i W.toFixed (fun a => (kept a).isSome) m m')
      (closed : ∀ a, (m'.tries i W.toFixed a).closed = (m.tries i W.toFixed a).closed) :
      G.Ends s h m γ i run (.inr (.openers o)) (.openers o) z := by
    refine S.later (ρ := .idle) runs (real.trans (by rw [fill_storing, fill_putting]; rfl)) rfl low g (fun a u => e ▸ ⟨rfl, u⟩) rfl (fun d => ?_)
      nofun (.inl rfl) fun B a v u => .inl ?_
    · by_cases q : d = W.rid G.P
      exacts [.inl (q ▸ update_self ..), .inr (update_of_ne q ..)]
    · by_cases q : B = W.toFixed
      exacts [by subst q; exact closed a ▸ u, g.out _ _ (fun d => q d.1) ▸ u]
  by_cases form : ∀ a, On (fun k => k ∈ W.t.signers ∧ (kept a).isSome) (o a)
  swap
  · refine drop ?_ ?_ S.low .refl fun _ => rfl
    · simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map]
      rw [if_pos fun q => form fun a => (q a).1]; rfl
  let got (a : Attempt) := G.D.steered G.P i W a o (G.D.opW i c (W.rid G.P) a)
  let res (a : Attempt) := (kept a).map fun _ => got a
  obtain ⟨l1, l2, l3, l4, l5⟩ := go_each G.below (f := fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i W.toFixed a o)) (v := res)
    (fun k u => G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (kept a).isSome ∧ a.val < k) m u.1 ∧
      (∀ a, (u.1.tries i W.toFixed a).told = (m.tries i W.toFixed a).told ∧ (u.1.tries i W.toFixed a).closed = (m.tries i W.toFixed a).closed) ∧
      ∀ a : Attempt, (kept a).isSome → a.val < k → ∀ p ∈ got a, (u.1.tries i W.toFixed a).steered = some (o, p))
    (s := (m, γ)) ⟨S.low, .refl, fun _ => ⟨rfl, rfl⟩, nofun⟩ fun a ⟨m₁, γ₁⟩ ⟨h1, h2, h3, h4⟩ => by
      cases q : kept a with
      | none =>
        refine ⟨by simp only [res, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨f, y1, -, y2, -, y3, y4, -⟩ := (all a).2 (used a (Option.isSome_of_mem q))
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        obtain ⟨r1, r2, r3, r4, r5⟩ := steer_later (o := o) h1 (h2.bound ▸ bd) (same ▸ y1) (same ▸ y2)
          ⟨⟨h2.only.falling.trans S.free.1, h2.only.marked ▸ S.free.2⟩, same ▸ y3, same ▸ y4⟩
        rw [Option.elim_some, go_map]; erw [go_wide]
        refine ⟨by simp only [r1, res, q]; rfl, S.keeps _ G _ _ m₁ γ₁ _ S.apart h1 trivial,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' u v => ?_⟩
        · by_cases d : a' = a
          · subst d; exact ⟨r3.trans (h3 _).1, r4.trans (h3 _).2⟩
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d : a' = a
          · subst d; exact r5
          · rw [r2.out _ _ fun c => d c.2]; exact h4 a' u (lt_of_le_of_ne (Nat.le_of_lt_succ v) fun c => d (Fin.ext c))
  have l3 := l3.mono fun _ c => c.1
  have right : thin G.P (h.state i) (noting h.notes i run (.openers o) z) run (.openers o) z =
      along kept (fun a _ => some <$> wide (.steer i W.toFixed a o)) >>= fun r => if ∃ a, r a = some none then
        pure (.dropped, ((h.state i).put run .idle).store (W.rid G.P) .dropped, noting h.notes i run (.openers o) z) else
        (fun y => (.valueShares y, (h.state i).put run (.told W.t (W.rid G.P) (W.told G.P o) fun a => do pure (← kept a, ← (r a).join.join)),
          noting h.notes i run (.openers o) z)) <$> along (fun a => do pure (← kept a, ← (r a).join.join)) fun a _ => wide (.tell i W.toFixed a) := by
    simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form)]
    rfl
  have mine (a k) (q : kept a = some k) : k.string = c := by
    obtain ⟨f, -, y, -⟩ := (all a).2 (used a (Option.isSome_of_mem q)); cases q.symm.trans y; rfl
  by_cases own : ∀ a, (kept a).isSome → o a i = some (G.D.opW i c (W.rid G.P) a)
  swap
  · refine drop ?_ ?_ l2 l3 fun a => (l4 a).2
    · obtain ⟨a, u, v⟩ : ∃ a, (kept a).isSome ∧ o a i ≠ some (G.D.opW i c (W.rid G.P) a) := by simpa using own
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      rw [right, go_bind, along]; erw [l1]
      rw [if_pos ⟨a, by simp only [res, got, u, Data.steered, if_neg fun (d : _ ∧ _) => v d.2]; rfl⟩]; rfl
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
      rw [if_pos fun q => own fun a u => ?_]; · rfl
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      exact mine a k u ▸ (q a).2 (G.kept i k.string (W.rid G.P) W.t.signers a k.block) (by rw [u]; rfl)
  let kept' (a : Attempt) := (kept a).map fun k => G.kept i k.string (W.rid G.P) W.t.signers a k.block
  have code : stepWith (G.fill i (h.state i)) run (.openers o) z = forEach kept' (fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) >>= fun r =>
      if ∃ a, r a = some none then pure (.dropped, ((G.fill i (h.state i)).put run .idle).store (W.rid G.P) .dropped) else
        hash (.openers (W.view G.P) o) >>= fun view' => (fun y => (.valueShares y, (G.fill i (h.state i)).put run
          (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (r a).join.join)))) <$>
          forEach (fun a => do pure (← kept' a, ← (r a).join.join)) (shareValue (G.sec i) W.t.signers view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
    refine if_neg (not_not.2 fun a => ⟨by simpa only [Option.isSome_map] using form a, fun v u => ?_⟩)
    obtain ⟨k, q, rfl⟩ := Option.map_eq_some_iff.1 u
    exact (own a (Option.isSome_of_mem q)).trans (by rw [← mine a k q]; rfl)
  have tested : eval (G.code i) (forEach kept' fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) = res := by
    rw [eval_forEach]; funext a
    cases q : kept a with
    | none => simp only [kept', res, q]; rfl
    | some k =>
      obtain ⟨f, -, -, -, y, -⟩ := (all a).2 (used a (Option.isSome_of_mem q))
      simp only [kept', res, q, Option.map_some]
      exact congrArg some (eval_tested W a o _ y (own a (Option.isSome_of_mem q)))
  by_cases fail : ∃ a, res a = some none
  · refine drop ?_ ?_ l2 l3 fun a => (l4 a).2
    · rw [right, go_bind, along]; erw [l1]; rw [if_pos fail]; rfl
    · rw [code, eval_bind, tested, if_pos fail]; rfl
  rw [show go G.below (each 56 fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) =
    go G.below (along kept fun a _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) from rfl] at l1 l2 l3 l4 l5
  generalize hu : go G.below (along kept fun a _ => some <$> wide (.steer i W.toFixed a o)) (m, γ) = u at l1 l2 l3 l4 l5
  obtain ⟨_, m₁, γ₁⟩ := u
  obtain rfl := l1
  dsimp only at l2 l3 l4 l5
  let live (a : Attempt) : Option (Kept E × Pick) := do pure (← kept a, ← (res a).join.join)
  have each (a k) (q : live a = some k) : (kept a).isSome ∧ ∃ b p, let y : Live E := ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩
      m₁.live i W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, p) ∧ kept a = some k.1 ∧ (res a).join.join = some p ∧
      (m.tries i W.toFixed a).asked = some (W, msg) ∧ ¬ (m.tries i W.toFixed a).told := by
    simp only [live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨k, q, p, q', rfl⟩ := q
    obtain ⟨f, y1, y0, y2, -, -, -, y5⟩ := (all a).2 (used a (Option.isSome_of_mem q))
    cases q.symm.trans y0
    obtain ⟨c', k, e1, e2⟩ := at_of_fixed S.low.good y1
    obtain rfl : c = c' := Option.some.inj (bd.symm.trans e1)
    have : got a = some (some p) := by
      simp only [res, q, Option.map_some, Option.join_some] at q'
      exact Option.join_eq_some_iff.1 q'
    exact ⟨Option.isSome_of_mem q, f.1, p, Memory.live_eq.2 ⟨_, _, o, p, l3.only.grows.at' e2, (l3.asked ..).trans y2,
      l5 a (Option.isSome_of_mem q) a.2 _ this, rfl⟩, rfl, q, q', y2, y5⟩
  have listed {y} (u : y ∈ hashes (G.code i) (hash (.openers (W.view G.P) o) >>= fun view' =>
      (fun y => (Output.valueShares y, (G.fill i (h.state i)).put run
        (.told W.t (W.rid G.P) view' fun a => do pure (← kept' a, ← (res a).join.join)))) <$>
        forEach (fun a => do pure (← kept' a, ← (res a).join.join)) (shareValue (G.sec i) W.t.signers view'))) :
      y ∈ hashed' s i run (.inr (.openers o)) (.openers o) z :=
    List.mem_append_left _ (by rw [S.rel.state i, code]; exact hashed_later _ (by rw [tested, if_neg fail]; exact u))
  have sub (a) (u : (live a).isSome) : (kept a).isSome := let ⟨k, c⟩ := Option.isSome_iff_exists.1 u; (each a k c).1
  have opens := listed (hashed_first _ (hashed_hash _))
  let val (a : Attempt) := (live a).bind fun _ => (m₁.live i W.toFixed a).map (G.D.told G.κ G.P)
  obtain ⟨t1, t2, t3, t4, t5⟩ := go_each G.below (f := fun a => (live a).elim (pure none) fun _ => wide (.tell i W.toFixed a)) (v := val)
    (fun k u => G.Low (hashed' s i run (.inr (.openers o)) (.openers o) z) (attempts' h i run (.inr (.openers o))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) m₁ u.1 ∧
      (∀ a, (u.1.tries i W.toFixed a).closed = (m₁.tries i W.toFixed a).closed) ∧
      ∀ a : Attempt, (live a).isSome → a.val < k → (u.1.tries i W.toFixed a).told)
    (s := (m₁, γ₁)) ⟨l2, .refl, fun _ => rfl, nofun⟩ fun a ⟨m₂, γ₂⟩ ⟨h1, h2, h3, h4⟩ => by
      cases q : live a with
      | none =>
        refine ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨-, b, p, y1, rfl, y2, y3, y4, y5⟩ := each a k q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        obtain ⟨r1, r2, r3, r4⟩ := tell_later (γ := γ₂) h1.good y7 ⟨⟨(l3.trans (h2.mono fun a c => sub a c.1)).only.falling.trans S.free.1,
          h2.only.marked ▸ l3.only.marked ▸ S.free.2⟩, by rw [same, (l4 a).1]; exact y5⟩
        rw [Option.elim_some]; erw [go_wide]
        refine ⟨by simp only [r1, val, q, y1]; rfl, S.keeps _ G _ _ m₂ γ₂ _ S.apart h1 fun y' u => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' u v => ?_⟩
        · cases y7.symm.trans u
          exact ⟨(S.low.asked _ _ _ _ y4).1, opens, listed (hashed_later _ (hashed_map _ (hashed_forEach (i := a)
            (v := G.held ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩) (by simp only [kept', y2, y3]; rfl)
            (G.hashed_value ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ _))))⟩
        · by_cases d : a' = a
          · subst d; exact r4.trans (h3 _)
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d : a' = a
          · subst d; exact r3
          · rw [r2.out _ _ fun c => d c.2]; exact h4 a' u (lt_of_le_of_ne (Nat.le_of_lt_succ v) fun c => d (Fin.ext c))
  have both := l3.trans (t3.mono fun a c => sub a c.1)
  have fills : (fun a => do pure (← kept' a, ← (res a).join.join)) = fun a => (live a).map fun k =>
      (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by
    funext a; simp only [live, kept']
    cases kept a <;> cases (res a).join.join <;> rfl
  refine S.later (ρ := .told W.t (W.rid G.P) (W.told G.P o) live) (s' := (h.state i).put run (.told W.t (W.rid G.P) (W.told G.P o) live))
    (out := .valueShares val) ?_ ?_ rfl t2 both (fun a u => e ▸ ⟨rfl, u⟩) rfl (fun _ => .inr rfl) nofun
    (.inr ⟨_, _, _, _, rfl, fun a u => ?_, W, msg, o, fx, both.bound ▸ Option.isSome_of_mem bd, rfl, rfl, rfl, opens, began, rfl, ⟨_, rfl⟩,
      fun a k q => ?_⟩) fun B a v u => .inl ?_
  · rw [right, go_bind, hu, if_neg fail, go_map, along]
    erw [t1]
  · rw [code, eval_bind, tested, if_neg fail, fills, eval_bind, eval_map, eval_forEach, fill_putting]
    refine congrArg (fun y => (Output.valueShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨-, b, p, y1, rfl, -⟩ := each a k q
      simp only [val, q, y1]
      exact congrArg some (G.eval_shareValue ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ rfl)
  · exact e ▸ ⟨rfl, sub a u⟩
  · obtain ⟨-, b, p, y1, rfl, -, -, y4, y5⟩ := each a k q
    refine ⟨_, t3.only.grows.live y1, rfl, rfl, rfl, (both.asked ..).trans y4, t5 a (Option.isSome_of_mem q) a.2, ?_⟩
    rw [t4, (l4 a).2]
    cases d : (m.tries i W.toFixed a).closed with
    | none => rfl
    | some v => exact (y5 (S.low.good.chain.closed d).1).elim
  · by_cases q : B = W.toFixed
    exacts [by subst q; rwa [t4, (l4 a).2] at u, both.out _ _ (fun d => q d.1) ▸ u]
end Graupel.Falls.Mirror.World
