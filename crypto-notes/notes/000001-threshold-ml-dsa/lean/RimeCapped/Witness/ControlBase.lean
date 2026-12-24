import RimeCapped.Witness.ControlClaims
import RimeCapped.Witness.Steps
/-! # Runs beside a party that lacks a rule -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α β : Type} {D : Draws ρ}

/-- The answers that the rewired code reads. -/
def Ora.wire (O : Ora D) (r : Rule) : Ora D := { O with
  C := fun
    | .seeds tk => if r = .seeds then ((O.C (.seeds tk)).1, (O.C (.seeds tk)).1) else O.C (.seeds tk)
    | .token gid l x => O.C (.token gid l (if r = .fresh then 0 else x))
    | c => O.C c }
variable {O : Ora D} {r : Rule}
theorem wire_seeds (tk) : ((O.wire .seeds).C (.seeds tk)).2 = ((O.wire .seeds).C (.seeds tk)).1 := rfl
theorem wire_token (gid l x x') : (O.wire .fresh).C (.token gid l x) = (O.wire .fresh).C (.token gid l x') := rfl
theorem Ora.Fits.wire (f : O.Fits) (r : Rule) : (O.wire r).Fits :=
  ⟨fun c => by cases c <;> first | exact PMF.mem_support_uniformOfFintype _ | exact f.1 _, f.2⟩
theorem can_rewire {p : Code D α} {a} : Can O.rel (rewire D r p) a ↔ Can (O.wire r).rel p a := by
  rw [rewire, can_via]
  refine iff_of_eq (congrArg (Can · p a) (funext fun z => funext fun v => propext ?_))
  rcases z with y | c | l
  · exact can_call
  · cases c <;> first | exact can_call | exact can_map.trans ⟨fun ⟨_, e, e'⟩ => by cases can_ask.1 e; exact e', fun e => ⟨_, can_ask.2 rfl, e⟩⟩
  · exact can_call
/-- The state after the list has taken the digests of the seeds that come. -/
def Ora.relist (O : Ora D) (r : Rule) (m : Move ρ) (s : State ρ) : State ρ := match r, m, s.gid with
  | .lows, .refine h sds _, some gid => match s.sessions.getD h .gone with
    | .opened u => { s with sessions := s.sessions.set h (.opened { u with list := fun l => ((O.C (.low gid l (sds l))).1, (u.list l).2) }) }
    | _ => s
  | .tops, .sign h sds, some gid => match s.sessions.getD h .gone with
    | .revealed u => { s with sessions := s.sessions.set h (.revealed { u with list := fun l => ((u.list l).1, (O.C (.high gid l (sds l))).1) }) }
    | _ => s
  | _, _, _ => s
theorem can_relist {m s s'} : Can O.rel (relist D r m s) s' ↔ s' = O.relist r m s := by
  rcases g : s.gid with _ | gid <;> cases r <;> cases m <;> simp only [relist, Ora.relist, g] <;> first
    | exact can_pure
    | generalize s.sessions.getD _ _ = z
      cases z <;> first
        | exact can_pure
        | exact ⟨((Is.each fun _ => (is_ask O _).map _).map _).eq _, fun e => can_map.2 ⟨_, can_each.2 fun _ => can_map.2 ⟨_, can_ask.2 rfl, rfl⟩, e⟩⟩
theorem is_relist (O : Ora D) (r m s) : Is O.rel (relist D r m s) (O.relist r m s) := ⟨fun _ => can_relist.1⟩
theorem relist_other (m s) (k : (∀ h a b, m ≠ .refine h a b) ∧ ∀ h a, m ≠ .sign h a) : O.relist r m s = s := by
  unfold Ora.relist; split <;> simp_all
theorem wire_relist (m s) : (O.wire r).relist r m s = O.relist r m s := rfl
variable (D) in
/-- The party's code after the change of the list. -/
def relisted (i : Fin ρ.T) (r : Rule) : Host D := fun a x m s => relist D r m s >>= answer D i a x m
variable {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}
theorem can_relisted {m s u} (c : Can O.rel (relisted D i r a x m s) u) : Can O.rel (answer D i a x m (O.relist r m s)) u :=
  let ⟨_, d, c⟩ := can_bind.1 c; (is_relist O r m s).eq _ d ▸ c
theorem Ends.wire {𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α} {v} (e : Ends O (without D i r) 𝒜 v) :
    Ends (O.wire r) (relisted D i r) 𝒜 v := by
  refine e.imp fun l e => ⟨e.1, ?_⟩
  have := e.2
  generalize 𝒜 (v.a, l) = p, (start, ([] : List (Move ρ))) = u at this ⊢
  induction p generalizing u with
  | ret b => exact this
  | draw μ k ih => exact this.imp fun b c => ⟨c.1, ih b _ c.2⟩
  | ask m k ih =>
    obtain ⟨_, d, c⟩ := can_bind.1 this
    obtain ⟨w, d', rfl⟩ := can_map.1 d
    obtain ⟨s, e₁, e₂⟩ := can_bind.1 d'
    cases (is_relist O r m _).eq _ e₁
    exact can_bind.2 ⟨_, can_map.2 ⟨w, can_bind.2 ⟨_, can_relist.2 rfl, can_rewire.1 e₂⟩, rfl⟩, ih _ _ c⟩

/-! ## Runs with their record -/
abbrev Mem (ρ : Row) := State ρ × List (Move ρ)
variable (O i r a x) in
/-- The caller's code p can give v and lead from u to u'. -/
def Runs (p : Lead D α) (u : Mem ρ) (v : α) (u' : Mem ρ) : Prop := Can O.rel (p.serve (logged (relisted D i r a x)) u) (v, u')
def NoReveal (k : List (Move ρ)) : Prop := ∀ h msg live, .reveal h msg live ∉ k
/-- The state stays, and the record takes calls of oracles alone. -/
def Quiet (u u' : Mem ρ) : Prop := u'.1 = u.1 ∧ ∃ k, u'.2 = k ++ u.2 ∧ NoReveal k
theorem NoReveal.append {k k' : List (Move ρ)} (n : NoReveal k) (n' : NoReveal k') : NoReveal (k ++ k') := fun h msg live m =>
  (List.mem_append.1 m).elim (n h msg live) (n' h msg live)
theorem passing_plain (O : Ora D) (i r a x) : Passing O (relisted D i r a x) Eq :=
  ⟨fun _ => rfl, fun _ _ _ => .trans, fun y s u c => (passing_answer i a x).hash y s u (by cases r <;> exact can_relisted c),
    fun y s u c => (passing_answer i a x).ask y s u (by cases r <;> exact can_relisted c)⟩
theorem passing_logged (O : Ora D) (i r a x) : Passing O (logged (relisted D i r a x)) Quiet := by
  refine ⟨fun _ => ⟨rfl, [], rfl, by simp [NoReveal]⟩, fun _ _ _ ⟨e, k, f, n⟩ ⟨e', k', f', n'⟩ =>
    ⟨e'.trans e, k' ++ k, by rw [f', f, List.append_assoc], n'.append n⟩, fun y s u c => ?_, fun y s u c => ?_⟩ <;>
    obtain ⟨w, d, rfl⟩ := can_map.1 c
  · exact ((passing_plain O i r a x).hash y _ w d).imp_right fun e => ⟨e.symm, [_], rfl, by simp [NoReveal]⟩
  · exact ((passing_plain O i r a x).ask y _ w d).imp_right fun e => ⟨e.symm, [_], rfl, by simp [NoReveal]⟩
variable {u u' : Mem ρ}
theorem Runs.bind {p : Lead D α} {f : α → Lead D β} {v} (c : Runs O r i a x (p >>= f) u v u') :
    ∃ b w, Runs O r i a x p u b w ∧ Runs O r i a x (f b) w v u' := by
  rw [Runs, serve_seq] at c
  obtain ⟨w, c, c'⟩ := can_bind.1 c
  exact ⟨w.1, w.2, c, c'⟩
theorem Runs.pure {b v : α} (c : Runs O r i a x (pure b) u v u') : v = b ∧ u' = u := Prod.mk.inj c
theorem Runs.map {p : Lead D α} {f : α → β} {v} (c : Runs O r i a x (f <$> p) u v u') : ∃ b, Runs O r i a x p u b u' ∧ v = f b := by
  obtain ⟨b, w, c, c'⟩ := Runs.bind (f := fun b => Pure.pure (f b)) c
  exact ⟨b, c'.pure.2 ▸ c, c'.pure.1⟩
theorem Runs.obind {p : OptionT (Lead D) α} {f : α → OptionT (Lead D) β} {v} (c : Runs O r i a x (p >>= f).run u v u') :
    (Runs O r i a x p.run u none u' ∧ v = none) ∨ ∃ b w, Runs O r i a x p.run u (some b) w ∧ Runs O r i a x (f b).run w v u' := by
  obtain ⟨_ | b, w, c, c'⟩ := Runs.bind c
  exacts [.inl ⟨c'.pure.2 ▸ c, c'.pure.1⟩, .inr ⟨b, w, c, c'⟩]
theorem Runs.lbind {p : Lead D α} {f : α → OptionT (Lead D) β} {v} (c : Runs O r i a x (liftM p >>= f).run u v u') :
    ∃ b w, Runs O r i a x p u b w ∧ Runs O r i a x (f b).run w v u' := by
  obtain ⟨_, w, c, c'⟩ := Runs.bind c
  obtain ⟨b, d, rfl⟩ := Runs.map (f := some) c
  exact ⟨b, w, d, c'⟩
theorem Runs.call {m : Move ρ} {v} (c : Runs O r i a x (call m) u v u') :
    u'.2 = m :: u.2 ∧ Can O.rel (answer D i a x m (O.relist r m u.1)) (v, u'.1) := by
  rw [Runs, serve_call] at c
  obtain ⟨w, d, e⟩ := can_map.1 c
  cases e; exact ⟨rfl, can_relisted d⟩
theorem Runs.step {m : Move ρ} {v s w} (c : Runs O r i a x (Common.call m) u v u') (e : O.relist r m u.1 = s)
    (k : Is O.rel (answer D i a x m s) w) : v = w.1 ∧ u' = (w.2, m :: u.2) :=
  have := k.eq _ (e ▸ c.call.2); ⟨congrArg (·.1) this, Prod.ext (congrArg (·.2) this) c.call.1⟩
theorem Runs.reads {p : Lead D α} {b v} (c : Runs O r i a x p u v u') (k : Reads (passing_logged O i r a x) p b) : v = b ∧ Quiet u u' := k.eq _ _ c
theorem Runs.suffix {p : Lead D α} {v} (c : Runs O r i a x p u v u') : u.2 <:+ u'.2 := by
  induction p generalizing u with
  | ret b => rw [c.pure.2]
  | draw μ k ih => obtain ⟨b, -, c⟩ := c; exact ih b c
  | ask m k ih =>
    obtain ⟨b, w, d, c⟩ := Runs.bind (p := Common.call m) c
    exact (List.suffix_cons m _).trans (d.call.1 ▸ ih b c)
theorem Runs.deal {rest v} (c : Runs O r i a x (Common.call (Move.deal rest)) (start, []) v u') :
    v = some (image a.2 (whole x)) ∧ u' = ({ (start : State ρ) with key := some (image a.2 (whole x) + rest) }, [.deal rest]) := by
  have := c.call
  have e : O.relist r (.deal rest) start = start := by cases r <;> rfl
  rw [e] at this
  obtain ⟨e, e'⟩ := Prod.mk.inj this.2
  exact ⟨e, Prod.ext e' this.1⟩
theorem Runs.name {gid t l v} (c : Runs O r i a x (Common.call (Move.name gid)) ({ (start : State ρ) with key := some t }, l) v u') :
    u' = (⟨some t, some gid, [], .empty, [], []⟩, .name gid :: l) := by
  have := c.call
  have e (s) : O.relist r (.name gid) s = s := by cases r <;> rfl
  rw [e] at this
  exact Prod.ext (by simpa [answer] using this.2) this.1

/-! ## Commit and Open -/
variable (O i) in
/-- The list beside corrupt parties whose seeds are 0. -/
def Ora.listed (gid : Dig) (u : Committed ρ) : Fin ρ.T → Dig × Dig :=
  update (fun l => ((O.C (.low gid l 0)).1, (O.C (.high gid l 0)).1)) i (u.cm, u.cm')
variable (O i) in
def Ora.opened (gid : Dig) (u : Committed ρ) (first : ℕ) (S : Fin ρ.K → ρ.Index) : Opened ρ :=
  ⟨u, first, O.listed i gid u, S, O.C (.view gid (O.listed i gid u) S)⟩
/-- The books have room for one more session. -/
def Room (b : Books ρ) : Prop := b.att + ρ.K ≤ ρ.Qa ∧ b.Holds ρ.ns
theorem commit_facts {l A gid tk c u} (e : O.commit l A gid tk = some (c, u)) :
    c.1 = u.cm ∧ c.2.1 = u.cm' ∧ u.tk = tk ∧ (u.sd, u.sd') = O.C (.seeds tk) ∧ u.cm = (O.C (.low gid l u.sd)).1 ∧
      u.cm' = (O.C (.high gid l u.sd')).1 ∧ ∀ j, D.nonce A (O.C (.draw tk 0 j)) = some (u.y j) := by
  simp only [Ora.commit, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨y, e, p, -, p', -, rfl, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, congrFun (every_eq_some.1 e)⟩
variable {s : State ρ} {l : List (Move ρ)} {gid : Dig} {h : ℕ}
theorem getD_last (n : s.sessions.length = h) (g : Session ρ) : (s.sessions ++ [g]).getD h .gone = g := by subst n; simp
theorem set_last (n : s.sessions.length = h) (g g' : Session ρ) : (s.sessions ++ [g]).set h g' = s.sessions ++ [g'] := by subst n; simp
theorem Runs.begin {S o} (g : s.gid = some gid) (n : s.sessions.length = h) (c : Runs O r i a x (begin D i gid h S).run (s, l) o u') :
    (∃ k, u'.2 = k ++ l ∧ NoReveal k) ∧ ∃ fresh tk, O.F (O.C (.token gid i fresh)) tk ∧
      ((o = none ∧ (O.commit i a.2 gid tk = none ∨ ¬ Room s.books) ∧ u'.1.flagged = s.flagged ∧ u'.1.approved = s.approved ∧
        u'.1.key = s.key ∧ u'.1.gid = s.gid) ∨
      ∃ b u, O.commit i a.2 gid tk = some (b, u) ∧ Room s.books ∧ o = some (O.listed i gid u, u.sd) ∧ u'.1 = { s with
        sessions := s.sessions ++ [.opened (O.opened i gid u s.books.next S)], books := (s.books.opened ρ.ns).drawn ρ.K }) := by
  have e := relist_other (O := O) (r := r)
  rcases c.obind with ⟨c1, rfl⟩ | ⟨b, w, c1, c2⟩ <;> obtain ⟨f, c3⟩ := Runs.call (m := .commit) c1 <;> rw [e _ _ (by simp)] at c3 <;>
    obtain ⟨fresh, tk, own, c4⟩ := can_answer_commit g c3 <;> obtain ⟨c₁, c₂⟩ := Prod.mk.inj c4
  · exact ⟨⟨[_], f, by simp [NoReveal]⟩, fresh, tk, own, .inl ⟨rfl, .inl (by simpa using c₁), by simp [c₂], by simp [c₂], by simp [c₂], by simp [c₂]⟩⟩
  obtain ⟨⟨b, u⟩, k, rfl⟩ := Option.map_eq_some_iff.1 c₁.symm
  obtain ⟨d, w', c5, c6⟩ := c2.lbind
  obtain ⟨rfl, q, l₁, f', n₁⟩ := c5.reads (.each fun _ => (Reads.ask _).bind ((Reads.ask _).bind (.pure _)))
  have z := commit_facts k
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨rfl, rfl, -⟩ : b1 = u.cm ∧ b2 = u.cm' ∧ _ := z
  obtain ⟨o', v, c7, c8⟩ := Runs.bind c6
  rw [k] at c₂
  obtain ⟨rfl, rfl⟩ := Runs.step (m := .open h (O.listed i gid u) S) c7 ((e _ _ (by simp)).trans (q.trans c₂))
    (is_open O i a x (u := u) (s := { s with sessions := s.sessions ++ [.committed u] }) g (getD_last n _) _ _)
  have t : ∃ k, Move.open h (O.listed i gid u) S :: w'.2 = k ++ l ∧ NoReveal k := ⟨.open h (O.listed i gid u) S :: l₁ ++ [.commit], by simp [f', f],
    (NoReveal.append (k := [.open h (O.listed i gid u) S]) (by simp [NoReveal]) n₁).append (by simp [NoReveal])⟩
  split_ifs at c8 with ok <;> obtain ⟨rfl, rfl⟩ := Runs.pure c8
  · exact ⟨t, fresh, tk, own, .inr ⟨_, u, k, ok.2, rfl, by simp only [State.took, Option.elim, Option.map, Option.toList, set_last n]; rfl⟩⟩
  · exact ⟨t, fresh, tk, own, .inl ⟨rfl, .inr fun r => ok ⟨update_self .., r⟩, rfl, rfl, rfl, rfl⟩⟩

/-! ## What cannot fail -/
theorem padded_some {γ : Type} [Fintype γ] [Nonempty γ] {v : Dig × Option γ} (m : v ∈ (padded (pure false) γ).support) : v.2.isSome := by
  simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, rfl, _, -, rfl⟩ := m
  rfl
variable {n : ℕ}
theorem Steady.low (S : Steady D n) (f : O.Fits) (gid l sd) : (O.C (.low gid l sd)).2.isSome := padded_some (S.draws.2.2.1 ▸ f.1 (.low gid l sd))
theorem Steady.high (S : Steady D n) (f : O.Fits) (gid l sd) : (O.C (.high gid l sd)).2.isSome :=
  padded_some (S.draws.2.2.2 ▸ f.1 (.high gid l sd))
theorem Steady.commit (S : Steady D n) (f : O.Fits) (l A gid tk) : O.commit l A gid tk ≠ none := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun j => S.draws.1 A (O.C (.draw tk 0 j)))
  obtain ⟨p, e'⟩ := Option.isSome_iff_exists.1 (S.low f gid l (O.C (.seeds tk)).1)
  obtain ⟨p', e''⟩ := Option.isSome_iff_exists.1 (S.high f gid l (O.C (.seeds tk)).2)
  simp [Ora.commit, e, e', e'']
theorem Steady.one (S : Steady D 1) : Room (Books.empty : Books ρ) := by
  obtain ⟨-, -, -, -, k, -, b⟩ := S.room
  exact ⟨by simpa [Books.empty] using k, by simpa using b⟩
theorem Steady.search (S : Steady D n) : none ∉ (D.search 64).support := none_notMem_search S.piece
end RimeCapped.Wit
