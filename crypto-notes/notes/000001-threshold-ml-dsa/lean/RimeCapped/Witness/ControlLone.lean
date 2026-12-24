import RimeCapped.Witness.ControlBase
/-! # One session beside corrupt parties, move by move -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {r : Rule} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

theorem test_bind {p : Prop} [Decidable p] {f : Unit → Option α} (h : p) : (if p then some () else none).bind f = f () := by
  rw [if_pos h]; rfl
/-- The seed sd at the place i, and 0 elsewhere. -/
abbrev seeds (i : Fin ρ.T) (sd : Seed) : Fin ρ.T → Seed := update 0 i sd
variable (O r i a) in
/-- The values of a session that passes Sign, from the state s. -/
structure Trace (gid : Dig) (s : State ρ) where
  (fresh : Seed) (tk : Dig) (reply : Dig × Dig × (Fin ρ.K → ρ.Index)) (u : Committed ρ) (lows : Fin ρ.T → LowPads ρ) (pads : Fin ρ.T → HighPads ρ)
  own : O.F (O.C (.token gid i fresh)) tk
  commit : O.commit i a.2 gid tk = some (reply, u)
  room : Room s.books
  low : every (fun l => (O.C (.low gid l (seeds i u.sd l))).2) = some lows
  high : every (fun l => (O.C (.high gid l (seeds i (if r = .tops then 0 else u.sd') l))).2) = some pads
namespace Trace
variable {gid : Dig} {s : State ρ} (τ : Trace O r i a gid s) (x) (t : Vec 6 Fq) (msg : Bytes) (e : Fin ρ.J)
def opened : Opened ρ := O.opened i gid τ.u s.books.next 0
def kept (j : Fin ρ.K) : Option (ρ.Fine × Kept ρ) := O.kept a.2 τ.opened (seeds i τ.u.sd) (fun _ => some e) τ.lows j
def revealed : Revealed ρ := ⟨⟨τ.opened, τ.lows, fun j => (τ.kept e j).map (·.2)⟩, O.mu (.of a t) msg, fun j => (τ.kept e j).map (·.1)⟩
def ready : Fin ρ.K → Option (Ready ρ) := O.ready a.2 x (τ.revealed t msg e) τ.pads
/-- The state after Sign. -/
def signed : State ρ := { s with
  sessions := s.sessions ++ [.flagged s.books.next (τ.ready x t msg e)], books := (s.books.opened ρ.ns).drawn ρ.K
  approved := msg :: s.approved, flagged := (List.ofFn (τ.ready x t msg e)).filterMap (·.map (·.input)) ++ s.flagged }
/-- The reply to Respond, and the last state. -/
def last (h : ℕ) (j : Fin ρ.K) : Option (Vec 5 ℤ) × State ρ := let s' := τ.signed x t msg e
  s'.took h <| (τ.ready x t msg e j).bind fun v => if s'.books.MayAnswer (s.books.next + j % ρ.ns) then
    some (v.y.1 + scale v.c (whole x).1, { s' with books := s'.books.answered (s.books.next + j % ρ.ns) v.I v.c }) else none
/-- The requests from which the caller names inputs. -/
def asked : Asked ρ := ⟨gid, O.listed i gid τ.u, 0, seeds i τ.u.sd, seeds i (if r = .tops then 0 else τ.u.sd), fun _ => some e,
  fun j => (τ.kept e j).map (·.1)⟩
theorem flagged_last (h j) : (τ.last x t msg e h j).2.flagged = (τ.signed x t msg e).flagged := by
  simp only [last, State.took]
  rcases τ.ready x t msg e j with _ | v
  · rfl
  · simp only [Option.bind]; split_ifs <;> rfl
/-- If nothing can fail, each attempt is kept and flagged. -/
theorem ready_some {n} (S : Steady D n) (p : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (j) :
    ∃ v, τ.ready x t msg e j = some v ∧ v.y.1 = (τ.u.y j).1 ∧ (∃ o, v.c = sampleInBall o) := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (p a.2 (Row.low (τ.opened.S j) - ∑ l, τ.lows l j) (O.C (.order τ.opened.vw (seeds i τ.u.sd) j)) e)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (S.draws.2.1 a.2 (τ.opened.y j) I (O.C (.draw τ.opened.tk 1 j)))
  have k : τ.kept e j = some (steps I z + τ.opened.fine j, ⟨e, I, (τ.opened.y j).1, (τ.opened.y j).2 + z⟩) := by
    simp only [kept, Ora.kept, Option.bind_some, hI, hz]
  simp only [ready, Ora.ready, revealed, k, Option.map_some, Option.bind_some]
  refine ⟨_, test_bind ⟨(S.tests.2 _ _).1, S.tests.1 _ _⟩, rfl, ?_⟩
  simp only [Ora.ch]; exact ⟨_, rfl⟩
end Trace

variable {u u' : Mem ρ} {s : State ρ} {l : List (Move ρ)} {gid : Dig} {h : ℕ}
theorem Runs.dbind {p : Lead D α} {f : Unit → OptionT (Lead D) β} {v} (c : Runs O r i a x (discard (liftM p) >>= f).run u v u') :
    ∃ b w, Runs O r i a x p u b w ∧ Runs O r i a x (f ()).run w v u' := by
  obtain ⟨_, w, c₁, c₂⟩ := Runs.bind c
  obtain ⟨_, w', c₃, c₄⟩ := Runs.bind c₁
  obtain ⟨b, c₅, rfl⟩ := Runs.map (f := some) c₃
  obtain ⟨rfl, rfl⟩ := Runs.pure c₄
  exact ⟨b, _, c₅, c₂⟩
theorem Runs.each_quiet {n} {f : Fin n → Lead D α} {P : Fin n → List (Move ρ) → Prop} (mono : ∀ j l l', l <:+ l' → P j l → P j l')
    (one : ∀ j u v u', Runs O r i a x (f j) u v u' → Quiet u u' ∧ P j u'.2) {v} (c : Runs O r i a x (each n f) u v u') :
    Quiet u u' ∧ ∀ j, P j u'.2 := by
  induction n generalizing u u' with
  | zero => obtain ⟨-, rfl⟩ := Runs.pure c; exact ⟨(passing_logged O i r a x).refl _, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨_, w, c₁, c₂⟩ := Runs.bind c
    obtain ⟨_, w', c₃, c₄⟩ := Runs.bind c₂
    obtain ⟨-, rfl⟩ := Runs.pure c₄
    have k := ih (fun j => mono j.succ) (fun j => one j.succ) c₃
    exact ⟨(passing_logged O i r a x).trans _ _ _ (one 0 _ _ _ c₁).1 k.1, Fin.cases (mono _ _ _ c₃.suffix (one 0 _ _ _ c₁).2) k.2⟩
theorem Runs.names {A q mu j v} (c : Runs O r i a x
      (do discard (hash D (mu ++ w1Encode (← aimed D A q j).2)) : OptionT (Lead D) _).run u v u') :
    Quiet u u' ∧ ∀ w, O.aimed A q j = some w → .hash (mu ++ w1Encode w.2) ∈ u'.2 := by
  rcases c.obind with ⟨c₁, -⟩ | ⟨w, u₁, c₁, c₂⟩ <;> obtain ⟨e, k⟩ := c₁.reads (.aimed ..)
  · exact ⟨k, fun _ e' => by simp [← e] at e'⟩
  obtain ⟨_, u₂, c₃, c₄⟩ := Runs.bind c₂
  obtain ⟨_, c₅, rfl⟩ := Runs.map (f := some) c₃
  obtain ⟨-, rfl⟩ := Runs.pure c₄
  refine ⟨(passing_logged O i r a x).trans _ _ _ k (c₅.reads (.hash _)).2, fun w' e' => ?_⟩
  cases e.trans e'
  rw [(Runs.call (m := .hash _) c₅).1]; exact List.mem_cons_self
theorem Runs.names_all {A q mu v} (c : Runs O r i a x (each ρ.K fun j =>
      (do discard (hash D (mu ++ w1Encode (← aimed D A q j).2)) : OptionT (Lead D) _).run) u v u') :
    Quiet u u' ∧ ∀ j w, O.aimed A q j = some w → .hash (mu ++ w1Encode w.2) ∈ u'.2 :=
  Runs.each_quiet (P := fun j l => ∀ w, O.aimed A q j = some w → .hash (mu ++ w1Encode w.2) ∈ l) (fun _ _ _ s p w e => s.subset (p w e))
    (fun _ _ _ _ c => c.names) c
theorem lows_listed {A tk b u} (k : O.commit i A gid tk = some (b, u)) :
    O.lows gid (O.listed i gid u) (seeds i u.sd) = every fun l => (O.C (.low gid l (seeds i u.sd l))).2 := by
  refine congrArg every (funext fun l => ?_)
  rw [if_pos]; · rfl
  by_cases c : l = i
  · subst c; rw [seeds, update_self, Ora.listed, update_self, (commit_facts k).2.2.2.2.1]
  · rw [seeds, update_of_ne c, Ora.listed, update_of_ne c]; rfl
theorem highs_listed {A tk b u} (k : O.commit i A gid tk = some (b, u)) :
    O.highs gid (O.listed i gid u) (seeds i u.sd') = every fun l => (O.C (.high gid l (seeds i u.sd' l))).2 := by
  refine congrArg every (funext fun l => ?_)
  rw [if_pos]; · rfl
  by_cases c : l = i
  · subst c; rw [seeds, update_self, Ora.listed, update_self, (commit_facts k).2.2.2.2.2.1]
  · rw [seeds, update_of_ne c, Ora.listed, update_of_ne c]; rfl
theorem ready_list (A x) (v : Revealed ρ) (list pads) : O.ready A x { v with list := list } pads = O.ready A x v pads := rfl
variable (O i) in
/-- A draw failed, a stream ran out, or the books had no room. -/
def Stuck (A : Mat) (gid : Dig) (s : State ρ) : Prop := (∃ tk, O.commit i A gid tk = none) ∨ ¬ Room s.books ∨
  (∃ l sd, (O.C (.low gid l sd)).2 = none) ∨ ∃ l sd, (O.C (.high gid l sd)).2 = none
theorem Steady.not_stuck {n A} (S : Steady D n) (f : O.Fits) (k : Room s.books) : ¬ Stuck O i A gid s := by
  rintro (⟨tk, e⟩ | e | ⟨l, sd, e⟩ | ⟨l, sd, e⟩)
  exacts [S.commit f _ _ _ _ e, e k, by simpa [e] using S.low f gid l sd, by simpa [e] using S.high f gid l sd]
/-- A session stops before any flag, or it passes Sign, with the named inputs in the record before Reveal. -/
theorem Runs.lone {t msg e j o} (hr : r ≠ .lows) (g : s.gid = some gid) (key : s.key = some t) (n : s.sessions.length = h)
    (c : Runs O r i a x (lone D i r a t gid h msg e j).run (s, l) o u') :
    (o = none ∧ u'.1.flagged = s.flagged ∧ Stuck O i a.2 gid s) ∨ ∃ τ : Trace O r i a gid s, (o, u'.1) = τ.last x t msg e h j ∧
      ∃ k, NoReveal k ∧ k ++ l <:+ u'.2 ∧ ∀ j w, O.aimed a.2 (τ.asked e) j = some w → .hash (O.mu (.of a t) msg ++ w1Encode w.2) ∈ k ++ l := by
  have stuck {fresh tk} {v : Mem ρ} {o : Option ((Fin ρ.T → Dig × Dig) × Seed)} (k : o = none ∧ (O.commit i a.2 gid tk = none ∨ ¬ Room s.books) ∧ v.1.flagged = s.flagged ∧ fresh) :
      v.1.flagged = s.flagged ∧ Stuck O i a.2 gid s := ⟨k.2.2.1, k.2.1.elim (fun k => .inl ⟨_, k⟩) fun k => .inr (.inl k)⟩
  rcases c.obind with ⟨c1, rfl⟩ | ⟨b, w1, c1, c2⟩ <;> obtain ⟨⟨k1, f1, n1⟩, fresh, tk, own, k | ⟨reply, u, k, room, eo, e1⟩⟩ := c1.begin g n
  · exact .inl ⟨rfl, stuck k⟩
  · cases eo
  · cases k.1
  cases eo
  obtain ⟨_, w2, c3, c4⟩ := Runs.bind c2
  have e2 : O.relist r (.refine h (seeds i u.sd) fun _ => some e) w1.1 = w1.1 := by cases r <;> first | rfl | exact absurd rfl hr
  obtain ⟨rfl, rfl⟩ := Runs.step (m := .refine ..) c3 (e2.trans e1) (is_answer_refine O i a x (s := { s with
    sessions := s.sessions ++ [.opened (O.opened i gid u s.books.next 0)], books := (s.books.opened ρ.ns).drawn ρ.K }) g (getD_last n _) _ _)
  simp only [Ora.refine, show (O.opened i gid u s.books.next 0).list = O.listed i gid u from rfl, lows_listed k] at c4
  rcases lo : every (fun l => (O.C (.low gid l (seeds i u.sd l))).2) with _ | lows <;> rw [lo] at c4
  · obtain ⟨rfl, rfl⟩ := Runs.pure c4
    obtain ⟨l, lo⟩ := every_eq_none.1 lo
    exact .inl ⟨rfl, rfl, .inr (.inr (.inl ⟨_, _, lo⟩))⟩
  obtain ⟨_, w3, c5, c6⟩ := Runs.lbind c4
  obtain ⟨rfl, q3, k3, f3, n3⟩ := c5.reads (.digest ..)
  obtain ⟨_, w4, c9, c8⟩ := Runs.dbind c6
  obtain ⟨⟨q4, k4, f4, n4⟩, named⟩ := c9.names_all
  obtain ⟨_, w5, c10, c11⟩ := Runs.bind c8
  simp only [State.took, Option.bind_some, Option.map_some, Option.elim, set_last n] at q3
  obtain ⟨rfl, rfl⟩ := Runs.step (m := .reveal ..) c10 ((relist_other _ _ (by simp)).trans (q4.trans q3)) 
    (is_reveal O i a x (by exact key) (getD_last n _) _ _)
  rw [if_pos (by simp)] at c11
  simp only [State.took, Option.elim, set_last n] at c11
  obtain ⟨_, w6, c12, c13⟩ := Runs.bind c11
  have sub : w4.2 <:+ u'.2 := (List.suffix_cons _ _).trans (c12.suffix.trans c13.suffix)
  have log : w4.2 = (k4 ++ k3 ++ [.refine h (seeds i u.sd) fun _ => some e] ++ k1) ++ l := by simp [f4, f3, f1]
  have none : NoReveal (k4 ++ k3 ++ [.refine h (seeds i u.sd) fun _ => some e] ++ k1) :=
    ((n4.append n3).append (by simp [NoReveal])).append n1
  have sg : ∃ list, O.highs gid list (seeds i (if r = .tops then 0 else u.sd')) =
      every (fun l => (O.C (.high gid l (seeds i (if r = .tops then 0 else u.sd') l))).2) ∧ ∀ (v : Revealed ρ) (s' : State ρ), s'.gid = some gid →
        v.list = O.listed i gid u → s'.sessions = s.sessions ++ [.revealed v] → O.relist r (.sign h (seeds i (if r = .tops then 0 else u.sd'))) s' =
          { s' with sessions := s.sessions ++ [.revealed { v with list := list }] } := by
    by_cases c : r = .tops
    · subst c
      exact ⟨fun l => ((O.listed i gid u l).1, (O.C (.high gid l (seeds i 0 l))).1), congrArg every (funext fun l => test_bind rfl), fun v s' g' lv e => by
        simp only [Ora.relist, g', e, getD_last n, set_last n, lv, if_true]⟩
    · refine ⟨O.listed i gid u, by rw [if_neg c, highs_listed k], fun v s' g' lv e => ?_⟩
      rw [← lv, ← e]; cases r <;> first | rfl | exact absurd rfl c
  obtain ⟨list, hl, sg⟩ := sg
  obtain ⟨rfl, rfl⟩ := Runs.step (m := .sign ..) c12 (sg _ _ g rfl rfl) (is_answer_sign O i a x (by exact g) (getD_last n _) _)
  simp only [Ora.sign] at c13
  erw [hl] at c13
  rcases hi : every (fun l => (O.C (.high gid l (seeds i (if r = .tops then 0 else u.sd') l))).2) with _ | pads <;> rw [hi] at c13
  · obtain ⟨rfl, rfl⟩ := Runs.pure c13
    obtain ⟨l, hi⟩ := every_eq_none.1 hi
    exact .inl ⟨rfl, rfl, .inr (.inr (.inr ⟨_, _, hi⟩))⟩
  simp only [State.took, Option.bind_some, Option.map_some, Option.elim, set_last n] at c13
  have rl := ready_list (O := O) a.2 x ⟨⟨O.opened i gid u s.books.next 0, lows, fun j =>
    (O.kept a.2 (O.opened i gid u s.books.next 0) (update 0 i u.sd) (fun _ => some e) lows j).map (·.2)⟩, O.mu (.of a t) msg, fun j =>
    (O.kept a.2 (O.opened i gid u s.books.next 0) (update 0 i u.sd) (fun _ => some e) lows j).map (·.1)⟩ list pads
  simp only [rl, show (O.opened i gid u s.books.next 0).first = s.books.next from rfl] at c13
  obtain ⟨e₁, e₂⟩ := Runs.step (m := .respond ..) c13 (relist_other _ _ (by simp)) (is_respond O i a x (getD_last n _) _)
  refine .inr ⟨⟨fresh, tk, reply, u, lows, pads, own, k, room, lo, hi⟩, ?_, _, none, log ▸ sub, ?_⟩
  · simp only [Trace.last, Trace.signed, Trace.ready, Trace.revealed, Trace.kept, Trace.opened, seeds, e₁, e₂]
    exact Prod.mk.eta
  · simp only [Trace.asked, Trace.kept, Trace.opened, ← log]
    simp only [State.took, Option.elim, Option.map_some, Option.bind_some] at named
    exact named
end RimeCapped.Wit
