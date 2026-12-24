import EarnedProperties.Witness.CountsClaims
import RimeEarned.Witness.Plays
import EarnedProperties.Proof.CopiesFixed
/-! # A state and a credit are copied -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Common RimeCapped Row RimeCapped.Wit RimeEarned CopiesFixed
open RimeEarned.Wit (Goes Mid)
variable {ρ : Row} {α : Type} {pr : Price} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

/-- The purse with callers named by their process. -/
def flatten (p : Purse ρ.K (Bool × Unit)) : Purse ρ.K Bool := ⟨p.owner.map (·.1), p.sent, fun b => p.credit (b, ()), p.copies⟩
theorem owns_iff (p : Purse ρ.K (Bool × Unit)) (h : ℕ) (b : Bool) : (flatten p).Owns h b ↔ p.Owns h (b, ()) := by
  simp only [Purse.Owns, flatten, List.getElem?_map]
  rcases p.owner[h]? with _ | ⟨c, ⟨⟩⟩ <;> simp
theorem turned_eq (p : Purse ρ.K (Bool × Unit)) (m : RimeCapped.Move ρ) : turned D (flatten p) true m = turned D p (true, ()) m := by
  cases m <;> simp only [turned, owns_iff]
theorem after_eq (p : Purse ρ.K (Bool × Unit)) (m : RimeCapped.Move ρ) (r) : after pr D (flatten p) true m r = flatten (after pr D p (true, ()) m r) := by
  cases m <;> try rfl
  · simp only [after]; split_ifs
    · simp [Purse.born, flatten]
    · rfl
  · simp only [after]; split_ifs
    · simp only [Purse.earn, flatten]; congr 1; funext b; cases b <;> simp
    · rfl
theorem after_other (p : Purse ρ.K (Bool × Unit)) (m : RimeCapped.Move ρ) (r) : (after pr D p (true, ()) m r).credit (false, ()) = p.credit (false, ()) := by
  cases m <;> try rfl
  all_goals simp only [after]; split_ifs <;> simp [Purse.born, Purse.earn]
/-- Requests of the base by the first process run as in the game with no copies. -/
theorem lifted (p : Lead D α) {w w' : World ρ (Bool × Unit)} {v}
    (c : Can O.rel ((p.via fun m => call (Move.ask (.base (true, ()) m))).serve (CopiesFixed.answer pr D i a x) w) (v, w')) :
    Goes pr O i a x p (w.state, flatten w.purse) v (w'.state, flatten w'.purse) ∧ w'.tale = w.tale ∧
      w'.purse.credit (false, ()) = w.purse.credit (false, ()) := by
  induction p generalizing w with
  | ret b => cases c; exact ⟨rfl, rfl, rfl⟩
  | draw l k ih => obtain ⟨b, m, c⟩ := c; exact ⟨⟨b, m, (ih b c).1⟩, (ih b c).2⟩
  | ask m k ih =>
    obtain ⟨r, c1, c2⟩ := can_bind.1 (show Can O.rel (CopiesFixed.answer pr D i a x (.ask (.base (true, ()) m)) w >>= fun r =>
      ((k r.1).via fun m => call (Move.ask (.base (true, ()) m))).serve (CopiesFixed.answer pr D i a x) r.2) _ from c)
    obtain ⟨y, c3, rfl⟩ := can_map.1 c1
    obtain ⟨g, e, e'⟩ := ih _ c2
    have key : Can O.rel (RimeEarned.Wit.host pr i a x m (w.state, flatten w.purse)) (y.1, y.2.1, flatten y.2.2) ∧
        y.2.2.credit (false, ()) = w.purse.credit (false, ()) := by
      rw [RimeEarned.Wit.host, party, turned_eq]
      rw [party] at c3
      rcases t : turned D w.purse (true, ()) m with _ | no <;> rw [t] at c3
      · obtain ⟨z, c4, rfl⟩ := can_map.1 c3
        exact ⟨can_map.2 ⟨z, c4, by rw [after_eq]⟩, after_other ..⟩
      · obtain rfl := can_pure.1 c3
        exact ⟨rfl, rfl⟩
    exact ⟨can_bind.2 ⟨_, key.1, g⟩, e, e'.trans key.2⟩
theorem of_leaves {Z : Type} {V : Z → Type} {G : (z : Z) → V z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) {v} (c : Can G p v) : P v := by
  induction p with
  | ret b => exact c ▸ h
  | draw l k ih => obtain ⟨b, -, c⟩ := c; exact ih b (h b) c
  | ask z k ih => obtain ⟨b, -, c⟩ := c; exact ih b (h b) c
/-- The session passes Sign with all flags set, and the books count its attempts. -/
theorem signed {k t gid n cr σ u u'} (S : Steady D k) (f : O.Fits) (M : Mid t gid n cr σ u) {msg e o}
    (c : Goes pr O i a x (RimeEarned.Wit.signed D i gid n msg e).run u o u') : u'.1.books = (u.1.books.opened ρ.ns).drawn ρ.K := by
  obtain ⟨_, w1, c1, c2⟩ := Goes.bind c
  obtain ⟨M1, tk, b, v, kk, rfl, e1⟩ := c1.begin S f M
  have own := RimeEarned.Wit.owns_last M1.owner
  obtain ⟨s1, p1⟩ := w1
  obtain rfl : s1 = _ := e1
  obtain ⟨lows, lo⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun l => S.low f gid l (seeds i v.sd l))
  obtain ⟨pads, hi⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun l => S.high f gid l (seeds i v.sd' l))
  obtain ⟨_, w2, c3, c4⟩ := Goes.bind c2
  obtain ⟨rfl, rfl⟩ := Goes.old (m := .refine ..) c3 (if_pos own) (is_answer_refine O i a x (by exact M.gid) (getD_last M.len _) _ _) rfl
  simp only [Ora.refine, show (O.opened i gid v u.1.books.next 0).list = O.listed i gid v from rfl, lows_listed kk, lo, State.took,
    Option.bind_some, Option.map_some, Option.elim, set_last M.len] at c4
  obtain ⟨_, w3, c5, c6⟩ := Goes.bind c4
  obtain ⟨rfl, rfl⟩ := Goes.old (m := .reveal ..) c5 (if_pos own) (is_reveal O i a x (by exact M.key) (getD_last M.len _) _ _) rfl
  rw [if_pos (by simp)] at c6
  simp only [State.took, Option.elim, set_last M.len] at c6
  obtain ⟨_, w4, c7, c8⟩ := Goes.bind c6
  obtain ⟨rfl, rfl⟩ := Goes.old (m := .sign ..) c7 (if_pos own) (is_answer_sign O i a x (by exact M.gid) (getD_last M.len _) _) rfl
  simp only [Ora.sign] at c8
  erw [highs_listed kk, hi] at c8
  simp only [State.took, Option.bind_some, Option.map_some, Option.elim, set_last M.len] at c8
  obtain ⟨-, rfl⟩ := Goes.pure c8
  rfl
/-- A request for one response that passes all tests. -/
theorem gives {U : Type} {s : State ρ} {p : Purse ρ.K U} {u h j first ready r} (o : p.Owns h u) (n : ¬ p.Short pr u [j])
    (fl : s.sessions.getD h .gone = .flagged first ready) (all : ∀ j, (ready j).isSome) (room : p.Room pr h [j])
    (c : Can O.rel (party pr D i a x (.respond u h [j]) (s, p)) r) :
    ∃ z I y, r = (.sent [z], { s with books := s.books.answered (first + j) I y }, p.pay pr h u [j]) := by
  rw [party, if_neg (not_not.2 o), if_neg n] at c
  obtain ⟨_, d, rfl⟩ := can_map.1 c
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all j)
  obtain rfl := (is_take O fl (o := some ([v.y.1 + scale v.c (whole x).1], { s with books := s.books.answered (first + j) v.I v.c }))
    (.sbind (if_pos ⟨room, fun _ _ => all _⟩) (by
      simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
      exact Is.obind (p := give D x first ready j s) (u := fun y => some ([y.1], y.2))
        (o := some (v.y.1 + scale v.c (whole x).1, { s with books := s.books.answered (first + j) v.I v.c })) (.sbind hv (.opure _))
        fun _ _ => .opure _))).eq _ d
  exact ⟨_, _, _, rfl⟩

/-- The run up to the two requests for responses. -/
theorem upTo {k gid msg e j j' forks r w} (S : Steady D k) (f : O.Fits) (p : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (cap : 1 ≤ pr.cap)
    (d1 : 1 ≤ pr.D) (d2 : pr.D ≤ min pr.C ρ.K)
    (c : Can O.rel ((copier D i forks gid msg e j j').serve (CopiesFixed.answer pr D i a x) ⟨(start (U := Bool × Unit)).1, start.2, [], ⟨0, 0, ∅⟩⟩) (r, w)) :
    if forks then (∃ z z', r = (.sent [z], .sent [z'])) ∧ w.state.books.att = ρ.K ∧ w.state.books.res = 2 ∧
      w.tale.credits = 1 ∧ w.tale.states = 1 ∧ #w.tale.pairs = if j = j' then 1 else 2 else r.2 = .wait ∧ w.tale.credits = 0 ∧ #w.tale.pairs = 1 := by
  rw [copier, serve_seq] at c
  obtain ⟨⟨_, u⟩, c1, c⟩ := can_bind.1 c
  have inv := of_leaves (Counts.leaves_serve (keep (pr := pr) (D := D) (i := i) (a := a) (x := x)) _ ⟨rfl, Tied.start⟩) c1
  obtain ⟨g, tale, other⟩ := lifted _ c1
  obtain ⟨_, w1, e1, g⟩ := Goes.bind g
  obtain ⟨_, e1⟩ := e1.discard
  obtain ⟨-, rfl⟩ := Goes.step (m := .deal 0) e1 rfl (.pure _)
  obtain ⟨_, w2, e2, g⟩ := Goes.bind g
  obtain ⟨-, rfl⟩ := Goes.step (m := .name gid) e2 rfl (.pure _)
  obtain ⟨_, g⟩ := g.discard
  have M0 := fun h1 h2 => Mid.mk (t := image a.2 (whole x) + 0) (gid := gid) (σ := fun _ => ∅) (cr := 0) (n := 0) rfl h1 h2 rfl rfl rfl |>
    fun M => And.intro (g.signed S f p M) (signed S f M g)
  obtain ⟨⟨M, first, ready, fl, all⟩, bk⟩ := M0 (by simp [RimeEarned.start]) (by simp [RimeEarned.start])
  obtain ⟨s, P, tokens, tl⟩ := u
  obtain rfl : tl = ⟨0, 0, ∅⟩ := tale
  have len : s.sessions.length = 1 := M.len
  have tok : tokens.length = 1 := inv.1.trans len
  have own : P.owner = [(true, ())] := by
    have : P.owner.map (·.1) = [true] := M.owner
    obtain ⟨⟨_, ⟨⟩⟩, e, rfl⟩ := List.map_eq_singleton_iff.1 this
    exact e
  have cr : P.credit (true, ()) = min pr.C ρ.K := M.credit.trans (by rw [Nat.zero_add])
  have sent : P.sent = fun _ => ∅ := M.sent
  have zero : P.credit (false, ()) = 0 := other
  have att : s.books.att = ρ.K ∧ s.books.res = 0 := by
    have : s.books = _ := bk
    rw [this]; simp [RimeEarned.start, Books.drawn, Books.opened, Books.empty]
  have pos : {c : Unit | 0 < P.credit (true, c)} = {()} := Set.ext fun ⟨⟩ => by simp [cr]; omega
  have fl0 : (s.sessions ++ [s.sessions.getD 0 .gone]).getD 0 .gone = .flagged first ready := by
    rw [← show s.sessions.getD 0 .gone = _ from fl]; simp [len]
  have fl1 : (s.sessions ++ [s.sessions.getD 0 .gone]).getD 1 .gone = .flagged first ready := by
    rw [← show s.sessions.getD 0 .gone = _ from fl]; simp [len]
  cases forks <;> simp only [Bool.false_eq_true, if_false, if_true, serve_seq, serve_call, serve_pure, can_bind, can_pure, pure_bind,
    CopiesFixed.answer, own, List.getElem?_cons_zero, Option.elim_some, can_map] at c ⊢
  · obtain ⟨_, ⟨y, c1, rfl⟩, _, ⟨y', c2, rfl⟩, e⟩ := c
    obtain ⟨z, I, v, rfl⟩ := gives (by simp [Purse.Owns, planted, own]) (by simp [Purse.Short, planted, cr]; omega) fl0 all
      ⟨by simp, by simp, by simp [planted, own, sent, cap], by simp [planted, own, sent]⟩ c1
    rw [party, if_neg (by simp [Purse.Owns, planted, own, Purse.pay]), if_pos (by simp [Purse.Short, planted, Purse.pay, zero]; omega)] at c2
    obtain rfl := can_pure.1 c2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp [told]
  · obtain ⟨_, ⟨y, c1, rfl⟩, _, ⟨y', c2, rfl⟩, e⟩ := c
    obtain ⟨z, I, v, rfl⟩ := gives (by simp [Purse.Owns, planted, own]) (by simp [Purse.Short, planted, cr]; omega) fl0 all
      ⟨by simp, by simp, by simp [planted, own, sent, cap], by simp [planted, own, sent]⟩ c1
    obtain ⟨z', I', v', rfl⟩ := gives (by simp [Purse.Owns, planted, own, Purse.pay]) (by simp [Purse.Short, planted, Purse.pay, cr]; omega) fl1 all
      ⟨by simp, by simp, by simp [planted, own, sent, cap, Purse.pay], by simp [planted, own, sent, Purse.pay]⟩ c2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 tok
    refine ⟨⟨_, _, rfl⟩, att.1, by simp [Books.answered, att.2], by simp [told, planted, pos], by simp [told], ?_⟩
    by_cases q : j = j' <;> simp [told, len, q]
theorem copied : Copied := by
  refine ⟨fun ρ pr D i k gid msg e j j' S p cap d1 d2 => ⟨pr_one fun O f b c => ?_, pr_one fun O f b c => ?_⟩, RimeEarned.Wit.plays.2,
    fun t h1 h2 => ⟨fun h3 => ⟨fun Qa Qcp _ a b => ?_, by omega, by simp [h3], by simp [h2]⟩, fun h3 w => ?_⟩⟩
  iterate 2
    obtain ⟨a, -, c⟩ := can_bind.1 c
    obtain ⟨_ | ⟨x, l⟩, m, c⟩ := can_bind.1 c
    · exact absurd (can_sample.1 m) S.search
    obtain ⟨⟨r, w⟩, c0, rfl⟩ := can_map.1 c
    exact upTo S f p cap d1 d2 c0
  · simp only [h1, h3] at *; omega
  · have := w.1 9 0 (by decide) le_rfl h3.le
    simp [h1] at this
end EarnedProperties.Wit
