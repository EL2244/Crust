import Graupel.Moves.Proof.MirrorSignBase
/-! # Across resharing: step W2 on both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory At Live Content Fixed Seeds)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {m : Memory E L} {i : Seat L} {b : Base L} {v : Vault L kem}

theorem steer_later {l A C} (low : G.Low l A C m b) {W : Content E L} {a o c f msg} (hc : W.t.c = i.1) (bd : m.bound i.2 W.toFixed = some c)
    (fx : (m.tries i.2 W.toFixed a).fixed = some f) (asked : (m.tries i.2 W.toFixed a).asked = some (W, msg))
    (g : m.Free W.t.c i.2 ∧ (m.tries i.2 W.toFixed a).sent ∧ (m.tries i.2 W.toFixed a).steered = none) :
    let r := G.ask m b (.steer i.2 W.toFixed a o); let v := G.D.steered G.P i.2 W a o (G.D.opW W.t.c i.2 c (W.rid G.P) a)
    r.1 = v ∧ Later i W.toFixed (· = a) m r.2.1 ∧ (r.2.1.tries i.2 W.toFixed a).told = (m.tries i.2 W.toFixed a).told ∧
      (r.2.1.tries i.2 W.toFixed a).closed = (m.tries i.2 W.toFixed a).closed ∧
      ∀ p ∈ v, (r.2.1.tries i.2 W.toFixed a).steered = some (o, p) := by
  obtain ⟨c', k, e1, e2⟩ := at_of_fixed low.good fx
  obtain rfl : c = c' := Option.some.inj (bd.symm.trans e1)
  obtain ⟨-, -, -, ⟨u, e3, e4⟩, -⟩ := low.good.chain.asked asked
  cases e2.symm.trans e3
  have w := low.good.grows (G.ask_step m b (.steer i.2 W.toFixed a o))
  obtain ⟨m', e5, e6⟩ := G.ans_steer m b i.2 a o e2 asked g e4 (r := G.D.opW W.t.c i.2 c (W.rid G.P) a) (by
    cases q : m.opener k with
    | none => rfl
    | some r => exact low.opener _ _ _ _ e2 r q)
  revert w; rw [e6]
  cases G.D.steered G.P i.2 W a o (G.D.opW W.t.c i.2 c (W.rid G.P) a) with
  | none =>
    rcases e5 with rfl | rfl
    · exact fun _ => ⟨rfl, .refl, rfl, rfl, nofun⟩
    · exact fun w => ⟨rfl, ⟨Still.within ⟨w, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, rfl, rfl, nofun⟩
  | some p =>
    rcases e5 with rfl | rfl <;> exact fun w => ⟨rfl, later_put hc w rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl,
      by simp [Memory.put_tries], by simp [Memory.put_tries], by simp [Memory.put_tries]⟩
theorem tell_later (good : Wide.Good G.P m) {B : Fixed E L} {a y K} (c : B.t.c = i.1) (h : m.live i.2 B a = some y)
    (g : m.Free B.t.c i.2 ∧ ¬ (m.tries i.2 B a).told) (u : y.j ∈ y.W.t.signers)
    (p : G.D.Pads b K y.W.t.c .value ((y.onValue G.P).context G.P) y.W.t.signers y.j) : let r := G.ask m b (.tell i.2 B a)
    r.1 = some (G.D.told G.P K (b.s.share (y.B.t.c, y.j)) y) ∧ Later i B (· = a) m r.2.1 ∧ (r.2.1.tries i.2 B a).told ∧
      (r.2.1.tries i.2 B a).closed = (m.tries i.2 B a).closed := by
  have w := good.grows (G.ask_step m b (.tell i.2 B a))
  revert w; rw [G.ans_tell m b _ _ _ h g u p]
  exact fun w => ⟨rfl, later_put c w rfl rfl rfl rfl rfl rfl (m.booked_marked (Book.send_marked ..)) rfl rfl rfl, by simp [Memory.put_tries],
    by simp [Memory.put_tries]⟩
attribute [local irreducible] pickChallenge Data.steer in
/-- The tests and the pick of the real step, when the party's own opener is the listed one. -/
theorem eval_tested (W : Content E L) (a o r) (full : On (· ∈ W.t.signers) (W.x a).2) (own : o a i.2 = some r) :
    eval (G.code v i) (openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
      | none => pure none
      | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) =
      G.D.steered G.P i.2 W a o r := by
  rw [eval_bind, G.eval_openAll i _ (.w (W.rid G.P) a) (·.2) (fun _ _ => rfl) fun k u => (full k).2 u, Data.steered]
  simp only [own, and_true]
  split_ifs
  · exact (eval_map ..).trans (congrArg some ((G.eval_pick i _ _).trans (congrArg (fun v => G.D.steer G.P W.μ ((W.x a).1 - v))
      (sum_congr rfl fun k u => by simp only [if_pos u, Option.getD_some]))))
  · rfl
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {run : ℕ} {x₀ : Input' L kem} {z : Seed} {p : State E}
theorem Begins.tells {o k rid view μ x kept} (S : G.Begins Γ s t i run x₀ z (.openers o) p)
    (e : p.run run = .opened k rid view μ x kept) : G.Ends Γ s t i run x₀ z := by
  obtain ⟨W, msg, fx, c, bd, rfl, job, rfl, rfl, rfl, began, all⟩ := S.link.opened _ _ _ _ _ _ _ e
  obtain rfl : k = W.t.toTask := congrArg (·.toTask) job
  have hc : W.t.c = i.1 := (congrArg (·.c) job).symm
  have here : (W.t.c, i.2) = i := Prod.ext hc rfl
  simp only [who_i] at bd began all
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : t.h.notes.fixed (i.1, i.2) (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill (t.who i p) p).run run = .opened W.t.toTask (W.rid G.P) (W.view G.P) W.μ W.x fun a => (kept a).map fun k =>
      G.kept (t.who i p) k.string (W.rid G.P) W.t.signers a k.block := by simp only [fill, e, fillRun]
  by_cases alive : p.Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive]
    · simp only [stepWith, step, e', fill_alive, if_pos alive]
  have used (a) (u : (kept a).isSome) : a ∈ W.I := by_contra fun n => by simp [(all a).1 n] at u
  have drop {v' m' b'} (runs : go (G.host t i (.inr (.inl (.openers o)))) (thin G.P i.1 p t.h.notes run (.openers o) z) (t.h.vault, t.m, t.b) =
        ((.dropped, (p.put run .idle).store (W.rid G.P) .dropped, t.h.notes), v', m', b'))
      (real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run (.openers o) z) =
        (.dropped, ((G.fill (t.who i p) p).put run .idle).store (W.rid G.P) .dropped))
      (mid : Midway i s t run (.inr (.inl (.openers o))) z v' m' b')
      (done : Only' (G.code s.v i) (Done s.v v' i) (stepWith (G.fill (t.who i p) p) run (.openers o) z))
      (g : Later i W.toFixed (fun a => (kept a).isSome) t.m m')
      (closed : ∀ a, (m'.tries i.2 W.toFixed a).closed = (t.m.tries i.2 W.toFixed a).closed) :
      G.Ends Γ s t i run (.inr (.inl (.openers o))) z := by
    refine S.later (ρ := .idle) runs (real.trans (by rw [← fill_store, ← fill_put]; rfl)) rfl mid done g (fun a u => e ▸ ⟨rfl, u⟩) rfl
      (fun d => ?_) (.inl rfl) fun B a _ v u => .inl ?_
    · by_cases q : d = W.rid G.P
      exacts [.inl (q ▸ update_self ..), .inr (update_of_ne q ..)]
    · by_cases q : B = W.toFixed
      exacts [by subst q; exact closed a ▸ u, g.out _ _ (fun d => q d.1) ▸ u]
  by_cases form : ∀ a, On (fun k => k ∈ W.t.signers ∧ (kept a).isSome) (o a)
  swap
  · have real : stepWith (G.fill (t.who i p) p) run (.openers o) z =
        pure (.dropped, ((G.fill (t.who i p) p).put run .idle).store (W.rid G.P) .dropped) := by
      simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map]
      rw [if_pos fun q => form fun a => (q a).1]
    refine drop ?_ (by rw [real]; rfl) S.midway (by rw [real]; exact only_pure _) .refl fun _ => rfl
    simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
  let got (a : Attempt) := G.D.steered G.P i.2 W a o (G.D.opW W.t.c i.2 c (W.rid G.P) a)
  let res (a : Attempt) := (kept a).map fun _ => got a
  obtain ⟨l1, l0, l2, l3, l4, l5⟩ := go_each (G.host t i (.inr (.inl (.openers o))))
    (f := fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i.2 W.toFixed a o)) (v := res)
    (fun k u => u.1 = t.h.vault ∧ Midway i s t run (.inr (.inl (.openers o))) z u.1 u.2.1 u.2.2 ∧
      Later i W.toFixed (fun a => (kept a).isSome ∧ a.val < k) t.m u.2.1 ∧
      (∀ a, (u.2.1.tries i.2 W.toFixed a).told = (t.m.tries i.2 W.toFixed a).told ∧
        (u.2.1.tries i.2 W.toFixed a).closed = (t.m.tries i.2 W.toFixed a).closed) ∧
      ∀ a : Attempt, (kept a).isSome → a.val < k → ∀ p ∈ got a, (u.2.1.tries i.2 W.toFixed a).steered = some (o, p))
    (s := (t.h.vault, t.m, t.b)) ⟨rfl, S.midway, .refl, fun _ => ⟨rfl, rfl⟩, nofun⟩ fun a ⟨v₁, m₁, b₁⟩ ⟨h0, h1, h2, h3, h4⟩ => by
      cases q : kept a with
      | none =>
        refine ⟨by simp only [res, q]; rfl, h0, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨f, y1, -, y2, -, y3, y4, -⟩ := (all a).2 (used a (Option.isSome_of_mem q))
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        obtain ⟨r1, r2, r3, r4, r5⟩ := steer_later (o := o) h1.mid.toLow hc (h2.bound ▸ bd) (same ▸ y1) (same ▸ y2)
          ⟨hc ▸ h2.only.free S.free, same ▸ y3, same ▸ y4⟩
        rw [Option.elim_some, go_map]; erw [go_wide]
        refine ⟨by simp only [r1, res, q]; rfl, h0, S.request h1 _ trivial, (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' u v => ?_⟩
        · by_cases d : a' = a
          · subst d; exact ⟨r3.trans (h3 _).1, r4.trans (h3 _).2⟩
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d : a' = a
          · subst d; exact r5
          · rw [r2.out _ _ fun c => d c.2]; exact h4 a' u (lt_of_le_of_ne (Nat.le_of_lt_succ v) fun c => d (Fin.ext c))
  have l3 := l3.mono fun _ c => c.1
  have right : thin G.P i.1 p t.h.notes run (.openers o) z =
      along kept (fun a _ => some <$> wide (CT := kem.CT) (.steer i.2 W.toFixed a o)) >>= fun r => if ∃ a, r a = some none then
        pure (.dropped, (p.put run .idle).store (W.rid G.P) .dropped, t.h.notes) else
        (fun y => (.valueShares y, p.put run (.told W.t.toTask (W.rid G.P) (W.told G.P o) fun a => do pure (← kept a, ← (r a).join.join)),
          t.h.notes)) <$> along (fun a => do pure (← kept a, ← (r a).join.join)) fun a k =>
            pads i.2 W.t.signers .value ⟨W.told G.P o, a, G.P.F.hash (.ciphertext (E.valueAt i.2 G.P.T k.1.block a.position k.2.2))⟩ >>=
              fun _ => wide (.tell i.2 W.toFixed a) := by
    simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form)]
    rfl
  have mine (a k) (q : kept a = some k) : k.string = c := by
    obtain ⟨f, -, y, -⟩ := (all a).2 (used a (Option.isSome_of_mem q)); cases q.symm.trans y; rfl
  by_cases own : ∀ a, (kept a).isSome → o a i.2 = some (G.D.opW W.t.c i.2 c (W.rid G.P) a)
  swap
  · have real : stepWith (G.fill (t.who i p) p) run (.openers o) z =
        pure (.dropped, ((G.fill (t.who i p) p).put run .idle).store (W.rid G.P) .dropped) := by
      simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
      rw [if_pos fun q => own fun a u => ?_]
      obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
      exact hc ▸ mine a k u ▸ (q a).2 (G.kept (t.who i p) k.string (W.rid G.P) W.t.signers a k.block) (by rw [u]; rfl)
    refine drop ?_ (by rw [real]; rfl) l2 (by rw [real]; exact only_pure _) l3 fun a => (l4 a).2
    obtain ⟨a, u, v⟩ : ∃ a, (kept a).isSome ∧ o a i.2 ≠ some (G.D.opW W.t.c i.2 c (W.rid G.P) a) := by simpa using own
    obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 u
    rw [right, go_bind, along]; erw [l1]
    rw [if_pos ⟨a, by simp only [res, got, u, Data.steered, if_neg fun (d : _ ∧ _) => v d.2]; rfl⟩]; rfl
  let kept' (a : Attempt) := (kept a).map fun k => G.kept (t.who i p) k.string (W.rid G.P) W.t.signers a k.block
  have code : stepWith (G.fill (t.who i p) p) run (.openers o) z = forEach kept' (fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) >>= fun r =>
      if ∃ a, r a = some none then pure (.dropped, ((G.fill (t.who i p) p).put run .idle).store (W.rid G.P) .dropped) else
        hash (.openers (W.view G.P) o) >>= fun view' => (fun y => (.valueShares y, (G.fill (t.who i p) p).put run
          (.told W.t.toTask (W.rid G.P) view' fun a => do pure (← kept' a, ← (r a).join.join)))) <$>
          forEach (fun a => do pure (← kept' a, ← (r a).join.join)) (shareValue (G.sec (t.who i p)) W.t.signers view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive)]
    refine if_neg (not_not.2 fun a => ⟨by simpa only [Option.isSome_map] using form a, fun v u => ?_⟩)
    obtain ⟨k, q, rfl⟩ := Option.map_eq_some_iff.1 u
    exact (own a (Option.isSome_of_mem q)).trans (by rw [← mine a k q, hc]; rfl)
  have tested : eval (G.code s.v i) (forEach kept' fun a _ =>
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
  have quiet (Q) : Only' (G.code s.v i) Q (forEach kept' fun a _ =>
      openAll W.t.signers (fun j o => oracle (.wCommit (W.rid G.P) a j o)) (W.x a).2 (o a) >>= fun
        | none => pure none
        | some streams => some <$> pickChallenge G.P.T.A W.μ ((W.x a).1 - ∑ j ∈ W.t.signers, (streams j).getD 0)) :=
    only_forEach fun a _ _ => only_bind (only_openAll (fun _ _ => only_oracle _) _ _) (by
      split; exacts [only_pure _, only_map _ (only_pick _ _ _)])
  by_cases fail : ∃ a, res a = some none
  · refine drop ?_ ?_ l2 ?_ l3 fun a => (l4 a).2
    · rw [right, go_bind, along]; erw [l1]; rw [if_pos fail]; rfl
    · rw [code, eval_bind, tested, if_pos fail]; rfl
    · rw [code]; exact only_bind (quiet _) (by rw [tested, if_pos fail]; exact only_pure _)
  rw [show go (G.host t i (.inr (.inl (.openers o)))) (each 56 fun a => (kept a).elim (pure none) fun _ => some <$> wide (.steer i.2 W.toFixed a o))
    (t.h.vault, t.m, t.b) = go (G.host t i (.inr (.inl (.openers o)))) (along kept fun a _ => some <$> wide (.steer i.2 W.toFixed a o))
    (t.h.vault, t.m, t.b) from rfl] at l0 l1 l2 l3 l4 l5
  generalize hu : go (G.host t i (.inr (.inl (.openers o)))) (along kept fun a _ => some <$> wide (.steer i.2 W.toFixed a o))
    (t.h.vault, t.m, t.b) = u at l0 l1 l2 l3 l4 l5
  obtain ⟨_, v₁, m₁, b₁⟩ := u
  obtain rfl := l1
  dsimp only at l2 l3 l4 l5
  let live (a : Attempt) : Option (Kept E × Pick) := do pure (← kept a, ← (res a).join.join)
  have each (a k) (q : live a = some k) : (kept a).isSome ∧ ∃ b u, let y : Live E L := ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩
      m₁.live i.2 W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, u) ∧ kept a = some k.1 ∧ (res a).join.join = some u ∧
      (t.m.tries i.2 W.toFixed a).asked = some (W, msg) ∧ ¬ (t.m.tries i.2 W.toFixed a).told := by
    simp only [live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨k, q, u, q', rfl⟩ := q
    obtain ⟨f, y1, y0, y2, -, -, -, y5⟩ := (all a).2 (used a (Option.isSome_of_mem q))
    cases q.symm.trans y0
    obtain ⟨c', k, e1, e2⟩ := at_of_fixed S.rel.low.good y1
    obtain rfl : c = c' := Option.some.inj (bd.symm.trans e1)
    have : got a = some (some u) := by
      simp only [res, q, Option.map_some, Option.join_some] at q'
      exact Option.join_eq_some_iff.1 q'
    exact ⟨Option.isSome_of_mem q, f.1, u, Memory.live_eq.2 ⟨_, _, o, u, l3.only.grows.at' e2, (l3.asked ..).trans y2,
      l5 a (Option.isSome_of_mem q) a.2 _ this, rfl⟩, rfl, q, q', y2, y5⟩
  have listed {y} (u : y ∈ hashes (G.code s.v i) (hash (.openers (W.view G.P) o) >>= fun view' =>
      (fun y => (Output.valueShares y, (G.fill (t.who i p) p).put run
        (.told W.t.toTask (W.rid G.P) view' fun a => do pure (← kept' a, ← (res a).join.join)))) <$>
        forEach (fun a => do pure (← kept' a, ← (res a).join.join)) (shareValue (G.sec (t.who i p)) W.t.signers view'))) :
      .inl y ∈ G.hashed' s i run (.inr (.inl (.openers o))) z :=
    S.hashed (by rw [code]; exact hashed_later _ (by rw [tested, if_neg fail]; exact u))
  have sub (a) (u : (live a).isSome) : (kept a).isSome := let ⟨k, c⟩ := Option.isSome_iff_exists.1 u; (each a k c).1
  have opens := listed (hashed_first _ (hashed_hash _))
  let val (a : Attempt) := (live a).bind fun _ => (m₁.live i.2 W.toFixed a).map (G.D.told G.P (G.D.keyed s.v i) (t.b.s.share i))
  let Noted (v : Vault L kem) (a : Attempt) := ∀ y ∈ m₁.live i.2 W.toFixed a, ∀ j ∈ W.t.signers.erase i.2,
    Done s.v v i j (.pad (min i.2 j) (max i.2 j) .value ((y.onValue G.P).context G.P))
  obtain ⟨t1, t2, t3, t4, t5⟩ := go_each (G.host t i (.inr (.inl (.openers o)))) (f := fun a => (live a).elim (pure none) fun k => do
      pads i.2 W.t.signers .value ⟨W.told G.P o, a, G.P.F.hash (.ciphertext (E.valueAt i.2 G.P.T k.1.block (Attempt.position a) k.2.2))⟩
      wide (.tell i.2 W.toFixed a)) (v := val)
    (fun k u => Midway i s t run (.inr (.inl (.openers o))) z u.1 u.2.1 u.2.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) m₁ u.2.1 ∧
      (∀ a, (u.2.1.tries i.2 W.toFixed a).closed = (m₁.tries i.2 W.toFixed a).closed) ∧
      ∀ a : Attempt, (live a).isSome → a.val < k → (u.2.1.tries i.2 W.toFixed a).told ∧ Noted u.1 a)
    (s := (v₁, m₁, b₁)) ⟨l2, .refl, fun _ => rfl, nofun⟩ fun a ⟨v₂, m₂, b₂⟩ ⟨h1, h2, h3, h4⟩ => by
      cases q : live a with
      | none =>
        refine ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3, fun a' u v => h4 a' u ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ v) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨-, b, u, y1, rfl, y2, y3, y4, y5⟩ := each a k q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        have free := h2.only.free (l3.only.free S.free)
        obtain ⟨v₃, q₃, r0, h5, s3, p3, d3, -⟩ := S.noting h1 free.1 (k := .value) (P := W.t.signers)
          (c := (Live.onValue G.P ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩).context G.P) nofun fun j d => by
            rw [code]
            refine called_later _ ?_
            rw [tested, if_neg fail]
            exact called_later _ (called_map _ (called_forEach.2 ⟨a, G.held (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩,
              by simp only [kept', y2, y3]; rfl, called_later _ (called_later _ (called_map _ (called_pad.2 ⟨j, d, rfl⟩)))⟩))
        obtain ⟨r1, r2, r3, r4⟩ := tell_later (b := { b₂ with pads := q₃ }) (K := G.D.keyed s.v i) h1.mid.good hc y7
          ⟨hc ▸ free, by rw [same, (l4 a).1]; exact y5⟩ (S.rel.low.good.slots.signer bd).1 (hc ▸ p3)
        rw [Option.elim_some, go_bind]; erw [r0, go_wide]
        refine ⟨r1.trans (by simp only [val, q, y1, here, show b₂.s = t.b.s from h1.base.2]; rfl), S.request h5 _ fun y' d => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans
            (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩), fun a' => ?_, fun a' d n => ?_⟩
        · cases y7.symm.trans d
          exact ⟨(S.low'.asked _ _ _ _ y4).1, opens, listed (hashed_later _ (hashed_map _ (hashed_forEach (i := a)
            (v := G.held (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩) (by simp only [kept', y2, y3]; rfl)
            (G.hashed_value (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ _ _))))⟩
        · by_cases d : a' = a
          · subst d; exact r4.trans (h3 _)
          · rw [r2.out _ _ fun c => d c.2]; exact h3 a'
        · by_cases d' : a' = a
          · subst d'; exact ⟨r3, fun _ f => by cases y1.symm.trans f; exact d3⟩
          · rw [r2.out _ _ fun c => d' c.2]
            exact (h4 a' d (lt_of_le_of_ne (Nat.le_of_lt_succ n) fun c => d' (Fin.ext c))).imp_right fun f y g j g' => (f y g j g').mono s3
  have both := l3.trans (t3.mono fun a c => sub a c.1)
  have fills : (fun a => do pure (← kept' a, ← (res a).join.join)) = fun a => (live a).map fun k =>
      (G.kept (t.who i p) k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by
    funext a; simp only [live, kept']
    cases kept a <;> cases (res a).join.join <;> rfl
  refine S.later (ρ := .told W.t.toTask (W.rid G.P) (W.told G.P o) live)
    (s' := p.put run (.told W.t.toTask (W.rid G.P) (W.told G.P o) live)) (out := .valueShares val) ?_ ?_ rfl t2 ?_ both
    (fun a u => e ▸ ⟨rfl, u⟩) rfl (fun _ => .inr rfl)
    (.inr ⟨_, _, _, _, rfl, fun a u => ?_, W, msg, o, fx, both.bound ▸ Option.isSome_of_mem bd, rfl, job, rfl, opens, began, rfl, ⟨_, rfl⟩,
      fun a k q => ?_⟩) fun B a _ v u => .inl ?_
  · rw [right, go_bind, hu, if_neg fail, go_map, along]
    erw [t1]
  · rw [code, eval_bind, tested, if_neg fail, fills, eval_bind, eval_map, eval_forEach, ← fill_put]
    refine congrArg (fun y => (Output.valueShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨-, b, u, y1, rfl, -⟩ := each a k q
      simp only [val, q, y1]
      exact congrArg some (G.eval_shareValue S.own ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ rfl here)
  · rw [code]
    refine only_bind (quiet _) ?_
    rw [tested, if_neg fail, fills]
    refine only_bind (only_hash _) (only_map _ (only_forEach fun a y d => ?_))
    obtain ⟨k, q, rfl⟩ := Option.map_eq_some_iff.1 d
    obtain ⟨-, b, u, y1, rfl, -⟩ := each a k q
    exact only_bind (only_hash _) (only_bind (only_coins (S.bound bd hc t2.grown _ _))
      (only_map _ (only_pad ((t5 a (Option.isSome_of_mem q) a.2).2 _ y1))))
  · exact e ▸ ⟨rfl, sub a u⟩
  · obtain ⟨-, b, u, y1, rfl, -, -, y4, y5⟩ := each a k q
    refine ⟨_, t3.only.grows.live y1, rfl, rfl, rfl, (both.asked ..).trans y4, (t5 a (Option.isSome_of_mem q) a.2).1, ?_⟩
    rw [t4, (l4 a).2]
    cases d : (t.m.tries i.2 W.toFixed a).closed with
    | none => rfl
    | some v => exact (y5 (S.rel.low.good.chain.closed d).1).elim
  · by_cases q : B = W.toFixed
    exacts [by subst q; rwa [t4, (l4 a).2] at u, both.out _ _ (fun d => q d.1) ▸ u]
end Graupel.Reshare.Moves.Mirror.World
