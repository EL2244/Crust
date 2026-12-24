import RimeEarned.Witness.Claims
import RimeCapped.Witness.ControlLone
import RimeCapped.Witness.Toy
import RimeCapped.Proof.Counts.Holds
/-! # A response is earned by sessions -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Common RimeCapped Row RimeCapped.Wit
variable {ρ : Row} {α β : Type} {pr : Price} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

abbrev Both (ρ : Row) := State ρ × Purse ρ.K Bool
variable (pr i a x) in
/-- The party as the caller true meets it. -/
def host (m : Move ρ) (s : Both ρ) : Code D (m.Reply D × Both ρ) := party pr D i a x (.base true m) s
variable (pr O i a x) in
/-- The code p of the caller true can give v and lead from u to u'. -/
def Goes (p : Lead D α) (u : Both ρ) (v : α) (u' : Both ρ) : Prop := Can O.rel (p.serve (host pr i a x) u) (v, u')
theorem serve_sentBy (p : Lead D α) (u : Both ρ) : (sentBy D true p).serve (party pr D i a x) u = p.serve (host pr i a x) u := by
  rw [sentBy, serve_via]; simp only [serve_call]; rfl
variable {u u' : Both ρ}
theorem Goes.bind {p : Lead D α} {f : α → Lead D β} {v} (c : Goes pr O i a x (p >>= f) u v u') :
    ∃ b w, Goes pr O i a x p u b w ∧ Goes pr O i a x (f b) w v u' := by
  rw [Goes, serve_seq] at c
  obtain ⟨w, c, c'⟩ := can_bind.1 c
  exact ⟨w.1, w.2, c, c'⟩
theorem Goes.pure {b v : α} (c : Goes pr O i a x (pure b) u v u') : v = b ∧ u' = u := Prod.mk.inj c
theorem Goes.discard {p : Lead D α} {v} (c : Goes pr O i a x (discard p) u v u') : ∃ b, Goes pr O i a x p u b u' := by
  obtain ⟨b, w, c, c'⟩ := Goes.bind (f := fun _ => Pure.pure ()) c
  exact ⟨b, c'.pure.2 ▸ c⟩
theorem Goes.lbind {p : Lead D α} {f : α → OptionT (Lead D) β} {v} (c : Goes pr O i a x (liftM p >>= f).run u v u') :
    ∃ b w, Goes pr O i a x p u b w ∧ Goes pr O i a x (f b).run w v u' := by
  obtain ⟨_, w, c, c'⟩ := Goes.bind c
  obtain ⟨b, w', d, e⟩ := Goes.bind (f := fun b => Pure.pure (some b)) c
  obtain ⟨rfl, rfl⟩ := e.pure
  exact ⟨b, _, d, c'⟩
/-- A request that (E0) lets pass. -/
theorem Goes.call {m : Move ρ} {v} (c : Goes pr O i a x (call m) u v u') (t : turned D u.2 true m = none) :
    Can O.rel (step D i a x m u.1) (v, u'.1) ∧ u'.2 = after pr D u.2 true m v := by
  rw [Goes, serve_call, host, party, t] at c
  obtain ⟨w, d, e⟩ := can_map.1 c
  cases e; exact ⟨d, rfl⟩
theorem Goes.step {m : Move ρ} {v w} (c : Goes pr O i a x (Common.call m) u v u') (t : turned D u.2 true m = none)
    (k : Is O.rel (step D i a x m u.1) w) : v = w.1 ∧ u' = (w.2, after pr D u.2 true m w.1) := by
  obtain ⟨d, e⟩ := c.call t
  obtain rfl := k.eq _ d
  exact ⟨rfl, Prod.ext rfl e⟩
theorem Goes.old {m : Move ρ} {v w} {s : State ρ} {p} (c : Goes pr O i a x (Common.call m) (s, p) v u') (t : turned D p true m = none)
    (k : Is O.rel (answer D i a x m s) w) (e : RimeEarned.step D i a x m s = answer D i a x m s) : v = w.1 ∧ u' = (w.2, after pr D p true m w.1) :=
  c.step t (e ▸ k)
theorem passing_host (O : Ora D) : Passing O (host pr i a x) Eq :=
  ⟨fun _ => rfl, fun _ _ _ => .trans,
    fun y s _ c => by
      obtain ⟨w, d, rfl⟩ := can_map.1 c
      obtain ⟨_, d', rfl⟩ := can_map.1 (show Can O.rel ((·, s.1) <$> Code.hash D y) w from d); exact ⟨can_hash.1 d', rfl⟩,
    fun y s _ c => by
      obtain ⟨w, d, rfl⟩ := can_map.1 c
      obtain ⟨_, d', rfl⟩ := can_map.1 (show Can O.rel ((·, s.1) <$> Code.ask D y) w from d); exact ⟨can_ask.1 d', rfl⟩⟩
theorem is_step_open {s : State ρ} {gid h} (g : s.gid = some gid) {u} (e : s.sessions.getD h .gone = .committed u) {list} (S)
    (l : list i = (u.cm, u.cm')) : Is O.rel (step D i a x (.open h list S) s) (some u.sd, { s with
      sessions := s.sessions.set h (.opened ⟨u, s.books.next, list, S, O.C (.view gid list S)⟩), books := (s.books.opened ρ.ns).drawn ρ.K }) := by
  rw [step]
  refine Is.congr (is_take O e (o := some (_, _)) ?_) rfl
  exact .sbind g (.sbind (if_pos l) ((is_ask O _).lbind (.opure _)))

/-- The state after n sessions of the caller true have passed Open, with the credit cr and the answered attempts σ. -/
structure Mid (t : Vec 6 Fq) (gid : Dig) (n cr : ℕ) (σ : ℕ → Finset (Fin ρ.K)) (u : Both ρ) : Prop where
  (key : u.1.key = some t) (gid : u.1.gid = some gid) (len : u.1.sessions.length = n) (owner : u.2.owner = List.replicate n true)
  (credit : u.2.credit true = cr) (sent : u.2.sent = σ)
variable {t : Vec 6 Fq} {gid : Dig} {n k cr : ℕ} {σ : ℕ → Finset (Fin ρ.K)}
theorem owns_of {K h : ℕ} {V : Type} {p : Purse K V} {v : V} (e : p.owner = List.replicate n v) (lt : h < n) : p.Owns h v := by simp [Purse.Owns, e, lt]
theorem owns_last {K : ℕ} {V : Type} {p : Purse K V} {v : V} (h : p.owner = List.replicate (n + 1) v) : p.Owns n v := owns_of h n.lt_succ_self
theorem earn_step (C K n : ℕ) : min C (min C (n * K) + K) = min C ((n + 1) * K) := by rw [Nat.add_mul]; omega
theorem Goes.begin (S : Steady D k) (f : O.Fits) (M : Mid t gid n cr σ u) {o} (c : Goes pr O i a x (begin D i gid n 0).run u o u') :
    Mid t gid (n + 1) (min pr.C (cr + ρ.K)) σ u' ∧ ∃ tk b v, O.commit i a.2 gid tk = some (b, v) ∧ o = some (O.listed i gid v, v.sd) ∧ u'.1 = { u.1 with
      sessions := u.1.sessions ++ [.opened (O.opened i gid v u.1.books.next 0)], books := (u.1.books.opened ρ.ns).drawn ρ.K } := by
  obtain ⟨r, w, c1, c2⟩ := Goes.bind c
  obtain ⟨d, e⟩ := Goes.call (m := .commit) c1 rfl
  obtain ⟨fresh, tk, -, c4⟩ := can_answer_commit (x := x) M.gid d
  obtain ⟨⟨b, v⟩, kk⟩ := Option.ne_none_iff_exists'.1 (S.commit f i a.2 gid tk)
  rw [kk] at c4
  obtain ⟨rfl, c₂⟩ := Prod.mk.inj c4
  obtain ⟨d, w', c5, c6⟩ := Goes.lbind c2
  obtain ⟨rfl, rfl⟩ := (Reads.each (P := passing_host O) (v := fun l => ((O.C (.low gid l 0)).1, (O.C (.high gid l 0)).1)) fun l =>
    (Reads.ask _).bind (Reads.bind (f := fun y => Pure.pure ((O.C (.low gid l 0)).1, y.1)) (Reads.ask (.high gid l 0)) (.pure _))).eq _ _ c5
  have z := commit_facts kk
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨rfl, rfl, -⟩ : b1 = v.cm ∧ b2 = v.cm' ∧ _ := z
  obtain ⟨o', w'', c7, c8⟩ := Goes.bind c6
  have ow : w.2.owner = List.replicate (n + 1) true := by rw [e, List.replicate_succ', ← M.owner]; rfl
  obtain ⟨rfl, rfl⟩ := Goes.step (m := .open n (O.listed i gid v) 0) c7 (if_pos (owns_last ow))
    (is_step_open (u := v) (by rw [c₂]; exact M.gid) (by rw [c₂]; exact getD_last M.len _) 0 (update_self ..))
  obtain ⟨rfl, rfl⟩ := Goes.pure c8
  refine ⟨⟨by rw [c₂]; exact M.key, by rw [c₂]; exact M.gid, by simp [c₂, M.len], ow, ?_, by rw [e]; exact M.sent⟩, tk, _, v, kk, rfl, ?_⟩
  · have : w.2.credit true = cr := by rw [e]; exact M.credit
    simp only [after, Option.isSome_some, if_true, Purse.earn, update_self, this]
  · simp only [c₂, Option.map, Option.toList, set_last M.len]; rfl
theorem Goes.spare (S : Steady D k) (f : O.Fits) (M : Mid t gid n cr σ u) {m v} (c : Goes pr O i a x (spare D i gid n m) u v u') :
    ∃ cr', Mid t gid (n + m) cr' σ u' ∧ (cr = min pr.C (n * ρ.K) → cr' = min pr.C ((n + m) * ρ.K)) ∧
      ∀ h < n, u'.1.sessions.getD h .gone = u.1.sessions.getD h .gone := by
  induction m generalizing u' with
  | zero => obtain ⟨-, rfl⟩ := Goes.pure c; exact ⟨cr, M, id, fun _ _ => rfl⟩
  | succ m ih =>
    rw [Wit.spare, List.range_succ, List.forM_eq_forM, List.forM_append] at c
    obtain ⟨_, w, c1, c2⟩ := Goes.bind c
    obtain ⟨_, w', c3, c4⟩ := Goes.bind c2
    obtain ⟨-, rfl⟩ := Goes.pure c4
    obtain ⟨_, c5⟩ := c3.discard
    obtain ⟨cr', M', e, same⟩ := ih c1
    obtain ⟨M'', _, _, _, -, -, e'⟩ := c5.begin S f M'
    refine ⟨_, M'', fun h => by rw [e h]; exact earn_step .., fun h lt => ?_⟩
    rw [← same h lt, e']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show h < w.1.sessions.length by rw [M'.len]; omega)]
/-- The last session passes Sign with all flags set. -/
theorem Goes.signed (S : Steady D k) (f : O.Fits) (p : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (M : Mid t gid n cr σ u) {msg e o}
    (c : Goes pr O i a x (signed D i gid n msg e).run u o u') :
    Mid t gid (n + 1) (min pr.C (cr + ρ.K)) σ u' ∧ ∃ first ready, u'.1.sessions.getD n .gone = .flagged first ready ∧ ∀ j, (ready j).isSome := by
  obtain ⟨_, w1, c1, c2⟩ := Goes.bind c
  obtain ⟨M1, tk, b, v, kk, rfl, e1⟩ := c1.begin S f M
  have own := owns_last M1.owner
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
  refine ⟨⟨M.key, M.gid, by simp [M.len], M1.owner, M1.credit, M1.sent⟩, _, _, getD_last M.len _, fun j => ?_⟩
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (p a.2 (Row.low ((O.opened i gid v u.1.books.next 0).S j) - ∑ l, lows l j)
    (O.C (.order (O.opened i gid v u.1.books.next 0).vw (seeds i v.sd) j)) e)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (S.draws.2.1 a.2 ((O.opened i gid v u.1.books.next 0).y j) I
    (O.C (.draw (O.opened i gid v u.1.books.next 0).tk 1 j)))
  simp only [Ora.ready, Ora.kept, Option.bind_some, hI, hz, Option.map_some]
  rw [test_bind ⟨(S.tests.2 _ _).1, S.tests.1 _ _⟩]; rfl

/-- The reply to the owner's request for the response j of a flagged state. -/
theorem asked {h first ready j r} (M : Mid t gid n cr σ u) (lt : h < n) (fl : u.1.sessions.getD h .gone = .flagged first ready) (all : ∀ j, (ready j).isSome)
    (c : Can O.rel (party pr D i a x (.respond true h [j]) u) (r, u')) :
    (cr < pr.D ∧ r = .wait ∧ u' = u) ∨ (¬ cr < pr.D ∧ ((j ∈ σ h ∨ pr.cap < #(σ h) + 1) ∧ r = .refused ∨ (∃ z, r = .sent [z]) ∧ j ∉ σ h ∧
      Mid t gid n (cr - pr.D) (update σ h (σ h ∪ {j})) u' ∧ u'.1.sessions = u.1.sessions)) := by
  obtain ⟨s, P⟩ := u
  have short : P.Short pr true [j] ↔ cr < pr.D := by rw [← M.credit]; simp [Purse.Short]
  rw [party, if_neg (not_not.2 (owns_of M.owner lt))] at c
  by_cases k : cr < pr.D
  · rw [if_pos (short.2 k)] at c
    exact .inl ⟨k, Prod.mk.inj (can_pure.1 c)⟩
  rw [if_neg (mt short.1 k)] at c
  obtain ⟨_, d, e⟩ := can_map.1 c
  have sent : P.sent = σ := M.sent
  refine .inr ⟨k, ?_⟩
  by_cases room : P.Room pr h [j] ∧ ∀ j' ∈ [j], (ready j').isSome
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all j)
    obtain rfl := (is_take O fl (o := some ([v.y.1 + scale v.c (whole x).1], { s with books := s.books.answered (first + j) v.I v.c }))
      (.sbind (if_pos room) (by
        simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
        exact Is.obind (p := give D x first ready j s) (u := fun y => some ([y.1], y.2))
          (o := some (v.y.1 + scale v.c (whole x).1, { s with books := s.books.answered (first + j) v.I v.c })) (.sbind hv (.opure _))
          fun _ _ => .opure _))).eq _ d
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr ⟨⟨_, rfl⟩, sent ▸ room.1.2.2.2 j (by simp), ⟨M.key, M.gid, M.len, M.owner, by simp [Purse.pay, ← M.credit], by simp [Purse.pay, sent]⟩, rfl⟩
  · obtain rfl := (is_take O fl (o := none) (.congr (.obind (u := fun _ => none) (.test _) fun _ e => by rw [if_neg room] at e; cases e) (by simp))).eq _ d
    refine .inl ⟨?_, (Prod.mk.inj e).1⟩
    by_contra no
    push Not at no
    exact room ⟨⟨by simp, by simp, by simpa [sent] using no.2, by simpa [sent] using no.1⟩, fun _ _ => all _⟩

def toyDraws : Draws toy := { RimeCapped.Wit.toyDraws 256 with }
theorem plays : Plays := by
  refine ⟨fun ρ pr D i k n m gid msg e j S p cap => pr_one fun O f b c => ?_, toyDraws, ?_, toy_places⟩
  · obtain ⟨a, -, c⟩ := can_bind.1 c
    obtain ⟨_ | ⟨x, l⟩, m, c⟩ := can_bind.1 c
    · exact absurd (can_sample.1 m) S.search
    obtain ⟨⟨r, w⟩, c0, rfl⟩ := can_map.1 c
    rw [asker, serve_seq, serve_sentBy] at c0
    obtain ⟨⟨_, u⟩, c1, c0⟩ := can_bind.1 c0
    simp only [serve_seq, serve_call, serve_pure, serve_sentBy, can_bind, can_pure] at c0
    obtain ⟨⟨r1, u1⟩, c2, ⟨r2, u2⟩, c3, ⟨_, u3⟩, c4, ⟨r4, u4⟩, c5, e⟩ := c0
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    obtain ⟨_, w1, d1, d⟩ := Goes.bind (pr := pr) c1
    obtain ⟨_, d1⟩ := d1.discard
    obtain ⟨-, rfl⟩ := Goes.step (m := .deal 0) d1 rfl (.pure _)
    obtain ⟨_, w2, d2, d⟩ := Goes.bind d
    obtain ⟨-, rfl⟩ := Goes.step (m := .name gid) d2 rfl (.pure _)
    obtain ⟨_, w3, d3, d⟩ := Goes.bind d
    obtain ⟨_, d4⟩ := d.discard
    obtain ⟨_, M, e, -⟩ := d3.spare (t := image a.2 (whole x) + 0) (gid := gid) (σ := fun _ => ∅) (cr := 0) S f
      ⟨rfl, by simp [start], by simp [start], rfl, rfl, rfl⟩
    rw [e (by simp), Nat.zero_add] at M
    obtain ⟨M', first, ready, fl, all⟩ := d4.signed S f p M
    rw [earn_step] at M'
    have other : ¬ u.2.Owns n false := fun h => by have := (owns_last M'.owner).symm.trans h; simp at this
    rw [show u = (u.1, u.2) from rfl, party, if_pos other] at c2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 c2)
    refine ⟨rfl, ?_⟩
    rcases asked M' n.lt_succ_self fl all c3 with ⟨h, rfl, rfl⟩ | ⟨h, ⟨no, -⟩ | ⟨⟨z, rfl⟩, -, M2, same⟩⟩
    · obtain ⟨_, M3, e3, same⟩ := Goes.spare S f M' c4
      rw [e3 rfl] at M3
      refine ⟨(if_pos h).mpr rfl, (if_pos rfl).mpr ?_⟩
      rcases asked M3 (by omega) ((same n n.lt_succ_self).trans fl) all c5 with ⟨h, rfl, -⟩ | ⟨h, ⟨no, -⟩ | ⟨z, -⟩⟩
      exacts [(if_pos h).mpr rfl, by simp at no; omega, (if_neg h).mpr z]
    · simp at no; omega
    · obtain ⟨_, M3, -, same'⟩ := Goes.spare S f M2 c4
      refine ⟨(if_neg h).mpr ⟨z, rfl⟩, (if_neg nofun).mpr fun z' e' => ?_⟩
      rcases asked M3 (by omega) ((same' n n.lt_succ_self).trans (same ▸ fl)) all c5 with ⟨-, rfl, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, no, -⟩⟩
      exacts [(nomatch e'), (nomatch e'), by simp at no]
  · have T := toy_steady 256
    exact ⟨T.piece, T.draws, T.tests, T.room.1, le_rfl, show 1 ≤ 9 by decide, le_rfl, Nat.zero_le _, Nat.zero_le _,
      by simpa using Books.empty_holds (ρ := toy) T.room.1⟩
end RimeEarned.Wit
