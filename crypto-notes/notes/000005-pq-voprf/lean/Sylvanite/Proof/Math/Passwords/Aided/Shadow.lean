import Sylvanite.Proof.Math.Passwords.Aided.ShadowParts
import Sylvanite.Proof.Math.Passwords.Aided.ShadowCost
/-! `behind` is a `Shadow`. -/
namespace Sylvanite.Pw.Behind
open Final.Model
open Final (Bytes Load Model Scheme Triple)
open Final.Uc hiding Call
open Sylvanite.Comp hiding pure

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} [IsEmpty W.M.E]
  (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) {X : Simulator M W Leak} (ver : Bool)

structure Sh (T : Tab ℕ Tagged ℕ) (s : Mid X) (s' : HS (behind S X ver)) : Prop where
  log : s'.2.1.log = s.1.1
  t : s'.2.1.t = s.1.2.1
  f : s'.2.1.f = bare s.1.2.2
  job : s'.2.1.job = none
  mine : s.2 = s'.2.1.xs.map Prod.fst
  core : Core S.reqId T s'.2.1.xs s'.2.1.ks s'.2.1.js s.1.2.2 s'.2.2

theorem lookup_none {l : List (ℕ × Bytes)} {j : ℕ} : l.lookup j = none ↔ j ∉ l.map Prod.fst := by
  rw [List.lookup_eq_none_iff, List.mem_map]
  exact ⟨fun h ⟨p, a, b⟩ => by simpa [b] using h p a, fun h p a => by simpa using fun e => h ⟨p, a, e.symm⟩⟩

theorem sim_behind (q) (b : Back X) (f') : Final.Uc.sim (behind S X ver) q (b, f') =
    (fun o => (o.1.1, o.1.2, o.2)) <$> (Back.step S ver q b).sim access f' := rfl

/-- One call of the game; `Φ` relates the answers and gives the new table. -/
abbrev Once (c : Call ℕ Tagged ℕ) (c' : Call ℕ ℕ ℕ) (Φ : c.Ans → c'.Ans → Tab ℕ Tagged ℕ → Prop) (s : Mid X)
    (s' : HS (behind S X ver)) : Prop :=
  Bis (fun o o' => ∃ T', Φ o.1 o'.1 T' ∧ Sh S ver T' o.2 o'.2 ∧ o'.2.2.1.count = s'.2.1.count + c.leaks)
    (midCall hard S X ver false c s) (hcall hard S (behind S X ver) ver c' s')

variable {T : Tab ℕ Tagged ℕ} {s : Mid X} {s' : HS (behind S X ver)} (h : Sh S ver T s s')
include h

theorem once_gen : Once hard S ver (.oprf .gen) (.oprf .gen) (fun r r' T' => r' = r.map (fun o => (T.sks.length, o.2)) ∧
    T' = T.addSK (r.map Prod.fst)) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  simp only [Once, midCall, hcall, fcall, functionality, Bool.false_eq_true, if_false,
    map_bind, Functor.map_map]
  rw [sim_behind]
  simp only [Back.step, sim_map, bind_map_left]
  refine (ask_core S h₃ c _).bind ?_
  rintro ⟨⟨l, k⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  dsimp only [bare]
  generalize hk : Option.filter _ k = k'
  have p : ∀ x ∈ k', some x.2 ∉ f.keys ∧ some x.2 ∉ f.held ∧ f.named.lookup x.1 = none := fun x e =>
    of_decide_eq_true (Option.filter_eq_some_iff.1 (hk.trans e)).2
  have : k'.filter (fun k => some k.2 ∉ f'.keys ∧ some k.2 ∉ f'.held ∧ f'.named.lookup k.1 = none) = k' := by
    rcases k' with _ | x
    · rfl
    obtain ⟨a, d, z⟩ := p x rfl
    refine if_pos (decide_eq_true ⟨c.keys ▸ a, fun e => d (c.held _ e), ?_⟩)
    cases w : f'.named.lookup x.1
    exacts [rfl, nomatch z.symm.trans (c.named _ _ w)]
  erw [hk, this]
  refine .pure ⟨_, ⟨by simp [c.nk, c.keys, Function.comp_def], rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, ?_⟩, rfl⟩
  simpa only [Option.map_map, Function.comp_def] using y.key k' fun x e => (p x e).2.1

theorem once_corrupt {i j} (a : T.IsSK i j) : Once hard S ver (.oprf (.corrupt i)) (.oprf (.corrupt j))
    (fun r r' T' => r' = r ∧ T' = T) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  obtain ⟨rfl, k⟩ := c.sk _ _ a
  simp only [Once, midCall, hcall, fcall, functionality, Bool.false_eq_true, if_false,
    Functor.map_map, k, show f'.keys[i]?.join ≠ none from c.keys ▸ k]
  rw [sim_behind]
  simp only [Back.step, Functor.map_map]
  refine (ask_core S (b := { b with f.corrupt := i :: b.f.corrupt }) (by rw [h₃]; rfl) (c.spoil i) _).map ?_
  rintro ⟨r, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  exact ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, y⟩, rfl⟩

theorem once_eval (h1 : S.nOut = 1) {i j} (a : T.IsSK i j) (tag req) :
    Once hard S ver (.oprf (.evaluate i tag req)) (.oprf (.evaluate j tag req)) (fun r r' T' => r' = r ∧ T' = T) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  obtain ⟨rfl, k⟩ := c.sk _ _ a
  simp only [Once, midCall, hcall, fcall, functionality, Bool.false_eq_true, if_false,
    map_bind, Functor.map_map, k, show f'.keys[i]?.join ≠ none from c.keys ▸ k, h1]
  rw [sim_behind]
  simp only [Back.step, sim_map, bind_map_left]
  refine (ask_core S h₃ c _).bind ?_
  rintro ⟨⟨l, _ | _⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  · exact .pure ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, y⟩, rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, if_false, map_bind, Prod.map]
  rw [sim_behind]
  simp only [Back.step, sim_map, bind_map_left, h1, bare_grant]
  have g {u : Fn} : ∃ υ, u.grant S.reqId 1 i tag req = tix u υ := by unfold Fn.grant; split <;> exact ⟨_, rfl⟩
  have z := fun r => y.grant i tag req r
  obtain ⟨υ, e⟩ := g (u := tix f τ)
  obtain ⟨υ', e'⟩ := g (u := tix f' τ')
  rw [e, e'] at z ⊢
  refine (ask_bis (f := tix f υ) (f' := tix f' υ') _ { b with t, log := l ++ b.log, count := b.count + 1, f := bare (tix f υ) } rfl
    c.corrupt (z [])).bind ?_
  rintro ⟨r, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, w⟩
  exact .pure ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, c.answer _ w⟩, rfl⟩

theorem once_load (pk r) : Once hard S ver (.oprf (.validate pk r)) (.oprf (.validate pk r))
    (fun r r' T' => r' = r.map (fun _ => T.ks.length) ∧ T' = T.addK r) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  have := load_bis S ver h₃ c (.full pk (some r))
  simp only [Once, midCall, hcall, fcall, Functor.map_map]
  rw [functionality.eq_def S (behind S X ver)]
  dsimp only
  rw [sim_behind]
  simp only [Back.step, h₄, sim_map, map_bind, bind_map_left, Functor.map_map]
  rw [map_def]
  refine this.bind ?_
  rintro ⟨⟨l, k⟩, t, g⟩ _ ⟨τ, τ', p, hg, rfl, y⟩
  dsimp only at hg p
  subst hg
  have : k.filter (fun x => ((tix f' τ').wanted (.full pk (some r))).all (· = x)) = k := by
    rcases k with _ | x
    exacts [rfl, if_pos (y.wanted (ld := .full pk (some r)) (p x rfl))]
  dsimp only at this ⊢
  rw [this, h₃]
  exact .pure ⟨_, ⟨by simp [c.nl.1, Function.comp_def], rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, y.load _ k⟩, rfl⟩

theorem once_blind {k k'} (a : T.IsK k k') (tag x) : Once hard S ver (.oprf (.blind k tag x)) (.oprf (.blind k' tag x))
    (fun r r' T' => r' = r.map (fun o => (o.1, T.sts.length)) ∧ T' = T.addSt (r.map Prod.snd)) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  obtain ⟨e, ref, a', a⟩ := c.k _ _ a
  have := start_bis S ver h₃ c k tag [x]
  simp only [Once, midCall, hcall, fcall, Functor.map_map]
  rw [functionality.eq_def S (behind S X ver)]
  simp only [a']
  rw [sim_behind]
  simp only [Back.step, e, sim_map, map_bind, bind_map_left, Functor.map_map]
  rw [map_def]
  refine this.bind ?_
  rintro ⟨⟨l, q⟩, t, g⟩ _ ⟨τ, τ', p, hg, rfl, y⟩
  dsimp only at hg p
  subst hg
  simp only [a, Option.getD_some] at p ⊢
  have : q.filter (fun req => (tix f' τ').fresh S.reqId ref tag req ∧ [x].length = S.nOut) = q := by
    rcases q with _ | q
    exacts [rfl, if_pos (decide_eq_true ⟨y.fresh (p _ rfl).1, (p _ rfl).2.1⟩)]
  rw [this]
  refine .pure ⟨_, ⟨by simp [c.ns.1, Function.comp_def], rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, ?_⟩, rfl⟩
  have z := y.start (q.map (⟨ref, tag, ·, [x], true⟩)) fun u hu w => by
    obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 hu
    have := (p _ rfl).1
    have w : f.started S.reqId ref tag (S.reqId q) := w
    simp [Fn.fresh, w] at this
  simpa only [Option.map_map, Function.comp_def, h₃, bare, List.length_map] using z

theorem once_fin {st j} (a : T.IsSt st j) (r) : Once hard S ver (.oprf (.finalize st r)) (.oprf (.finalize j r))
    (fun r r' T' => r' = r ∧ T' = T.close j) s s' := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  obtain ⟨e, -, u, a', a₀⟩ := c.st _ _ a
  simp only [Once, midCall, hcall, fcall, functionality, Bool.false_eq_true, if_false,
    false_and, map_bind, Functor.map_map, a', a₀, top_le_iff, ENat.natCast_ne_top]
  rw [sim_behind]
  simp only [Back.step, e, sim_map, bind_map_left]
  refine (shut_bis S ver h₃ c a₀ r).bind ?_
  rintro ⟨⟨l, v⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, y, rfl⟩
  have z := y.close a a' a₀
  dsimp only at z ⊢
  cases u.isOpen
  · exact .pure ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, z.rejected _ _⟩, rfl⟩
  simp only [if_true]
  rcases w : Fn.settle S.reqId _ ver u r v with _ | ⟨is, g⟩
  · simp only [Option.bind_none, z.settle_none w]
    exact .pure ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, z.rejected _ _⟩, rfl⟩
  · obtain ⟨g', w', z'⟩ := z.settle_some w
    simp only [Option.bind_some, w', Functor.map_map]
    exact Bis.both _ fun _ => ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, h₄, h₅, z'⟩, rfl⟩

omit h in
theorem game (h1 : S.nOut = 1) {α β} {Φ : α → β → _ → Prop} {p p'} (n : ℕ) (l : Lin Φ T p p') (h : Sh S ver T s s') :
    Bis (fun o o' => ∃ T', Φ o.1.1 o'.1 T' ∧ Sh S ver T' o.2 o'.2 ∧ o'.2.2.1.count + n = s'.2.1.count + o.1.2)
      ((p.sim tally n).sim (midCall hard S X ver false) s) (p'.sim (hcall hard S (behind S X ver) ver) s') := by
  have one : ∀ {c c' Ψ s s' n k k'}, Once hard S ver c c' Ψ s s' → (∀ r r' T' u u', Ψ r r' T' → Sh S ver T' u u' →
      Bis (fun o o' => ∃ T', Φ o.1.1 o'.1 T' ∧ Sh S ver T' o.2 o'.2 ∧ o'.2.2.1.count + (n + c.leaks) = u'.2.1.count + o.1.2)
        (((k r).sim tally (n + c.leaks)).sim (midCall hard S X ver false) u) ((k' r').sim (hcall hard S (behind S X ver) ver) u')) →
      Bis (fun o o' => ∃ T', Φ o.1.1 o'.1 T' ∧ Sh S ver T' o.2 o'.2 ∧ o'.2.2.1.count + n = s'.2.1.count + o.1.2)
        (((Comp.query c k).sim tally n).sim (midCall hard S X ver false) s)
        ((Comp.query c' k').sim (hcall hard S (behind S X ver) ver) s') := fun a ih =>
    a.bind fun _ _ ⟨_, x, y, z⟩ => (ih _ _ _ _ _ x y).mono fun _ _ ⟨T', u, v, w⟩ => ⟨T', u, v, by omega⟩
  induction l generalizing s s' n with
  | pure a => exact .pure ⟨_, a, h, rfl⟩
  | sample p _ ih => exact .sample p fun r => ih r n h
  | block x _ ih => exact .query _ fun r => ih r n h
  | rand x _ ih => exact .sample _ fun r => ih r n h
  | hard _ _ _ _ ih => exact ih _ n h
  | gen _ ih => exact one (once_gen hard S ver h) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih r _)
  | corrupt a _ ih => exact one (once_corrupt hard S ver h a) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih _ _)
  | evaluate _ _ a _ ih => exact one (once_eval hard S ver h h1 a ..) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih _ _)
  | validate _ _ _ ih => exact one (once_load hard S ver h ..) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih r _)
  | blind _ _ a _ ih => exact one (once_blind hard S ver h a ..) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih r _)
  | finalize _ a _ ih => exact one (once_fin hard S ver h a _) (by rintro r _ _ _ _ ⟨rfl, rfl⟩; exact ih _ _)

theorem passed (q) : Bis (fun o o' => o.1 = o'.1 ∧ Sh S ver T ((s.1.1, o.2), s.2) (s'.1, o'.2))
    (Final.Uc.sim X q s.1.2) ((fun o => (o.1.1, o.1.2, o.2)) <$> (s'.2.1.ask q).sim access s'.2.2) := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  rw [← id_map (Final.Uc.sim ..)]
  refine (ask_core S h₃ c _).map ?_
  rintro ⟨r, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  exact ⟨rfl, rfl, rfl, rfl, h₄, h₅, y⟩

theorem job (j : Job) (pk r) :
    Bis (fun o o' => o'.1 = none ∧ o'.2.2.1.done = j.done o.1 ∧ Sh S ver (T.addK none) o.2 o'.2)
      (midCall hard S X ver true j.call s) (hcall hard S (behind S X ver) ver (.oprf (.validate pk r))
        (s'.1, { (s'.2.1 : Back X) with job := some j }, s'.2.2)) := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂
  have e : ({ (b : Back X) with job := some j } : Back X).f = bare f := h₃
  simp only [hcall, fcall]
  rw [functionality.eq_def S (behind S X ver)]
  dsimp only
  rw [sim_behind]
  cases j <;> simp only [Job.call, midCall, hcall, fcall, Back.step, Back.work, Back.outer, sim_map, sim_ask, access,
    map_bind, bind_map_left, Functor.map_map] <;> rw [map_def]
  · exact (Bis.refl _).bind fun _ _ x => x ▸ .pure ⟨rfl, rfl, rfl, rfl, h₃, rfl, h₅, c.junk⟩
  · refine (load_bis S ver e c _).bind ?_
    rintro ⟨⟨l, k⟩, t, g⟩ _ ⟨τ, τ', p, hg, rfl, y⟩
    dsimp only at hg p
    subst hg
    exact .pure ⟨rfl, by rw [h₃]; rfl, rfl, rfl, rfl, rfl, h₅, (y.loadOwn p).junk⟩
  · rename_i k tag x
    refine (start_bis S ver e c k tag [x]).bind ?_
    rintro ⟨⟨l, q⟩, t, g⟩ _ ⟨τ, τ', p, hg, rfl, y⟩
    dsimp only at hg p
    subst hg
    have n : b.f.sessions.length = f.sessions.length := by simp [h₃, bare]
    refine .pure ⟨rfl, by simp [n, Job.done, Function.comp_def], rfl, rfl, rfl, rfl, by simp [n, h₅], ?_⟩
    dsimp only
    rw [n]
    refine (y.startOwn x _ fun u hu => ?_).junk
    obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨(p _ rfl).1, rfl, (p _ rfl).2.2⟩

theorem fin (st : Tagged) (r) : Bis (fun o o' => o.1 = o'.1 ∧ Sh S ver T o.2 (s'.1, o'.2))
    (midCall hard S X ver true (.oprf (.finalize st r)) s)
    (Final.Uc.sim (behind S X ver) (.inl (.inl (.inr (.fin st.1 r)))) s'.2) := by
  obtain ⟨⟨L, t, f⟩, m⟩ := s
  obtain ⟨L', b, f'⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, c⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ c
  subst h₁ h₂ h₅
  rw [sim_behind]
  simp only [midCall, Back.step, Back.fin, true_and]
  cases a : b.xs.lookup st.1 with
  | none =>
    rw [if_pos (lookup_none.1 a)]
    exact .pure ⟨rfl, rfl, rfl, h₃, h₄, rfl, c⟩
  | some x =>
    rw [if_neg (fun n => nomatch a.symm.trans (lookup_none.2 n))]
    simp only [hcall, fcall, functionality, sim_bind, map_bind, Functor.map_map]
    cases e : f.sessions[st.1]?.join with
    | none =>
      simp only [Back.shut, h₃, bare_at, e, Option.map_none]
      exact .pure ⟨rfl, rfl, rfl, h₃, h₄, rfl, c⟩
    | some u =>
      simp only [top_le_iff, ENat.natCast_ne_top, if_false, map_bind]
      refine (shut_bis S ver h₃ c e r).bind ?_
      rintro ⟨⟨l, v⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, y, rfl⟩
      have z := y.closeLeft e fun w k d n => by have := (c.st w k d).2.1; rw [n, a] at this; cases this
      dsimp only at z ⊢
      cases o : u.isOpen
      · exact .pure ⟨rfl, rfl, rfl, rfl, h₄, rfl, z.rejected _ _⟩
      simp only [if_true]
      rcases w : Fn.settle S.reqId _ ver u r v with _ | ⟨is, g⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, h₄, rfl, z.rejected _ _⟩
      obtain ⟨i, y, rfl, d⟩ := y.settle_own a e o w
      simp only [i, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_some,
        List.head?_cons, Option.map_some, sim_map, Functor.map_map, bind_map_left, bind_pure_comp]
      cases y with
      | own =>
        obtain ⟨g', d, d'⟩ := d
        simp only [Back.value, Back.outer, sim_map, sim_ask, access, d, Functor.map_map]
        rw [map_bind, map_def]
        exact (Bis.refl _).bind fun _ _ z => z ▸ .pure ⟨rfl, rfl, rfl, rfl, h₄, rfl, d'⟩
      | other =>
        simp only [Back.value, Back.outer, sim_ask, access]
        rw [if_neg (by exact id), Functor.map_map, map_bind, map_def]
        exact (Bis.refl _).bind fun _ _ z => z ▸ .pure ⟨rfl, rfl, rfl, rfl, h₄, rfl, d⟩

end Sylvanite.Pw.Behind

namespace Sylvanite.Pw
open Final Final.Uc Behind

noncomputable def shadow {Leak O} {M : Model Bytes H} {W : World Bytes H O} [IsEmpty W.M.E] (hard)
    (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver) (h1 : S.nOut = 1) : Shadow hard S X ver where
  Y := behind S X ver
  view := Back.view
  armed j b := { b with job := some j }
  arm _ _ := rfl
  peek _ := rfl
  idle _ _ := rfl
  Sh := Sh S ver
  init := ⟨rfl, rfl, rfl, rfl, rfl, by constructor <;> simp [Tab.IsSK, Tab.IsK, Tab.IsSt, Gap, Res, Fn.started,
    Finset.eq_empty_iff_forall_notMem]⟩
  log h := ⟨h.log, by rw [Back.view, h.f]; rfl⟩
  game n l h := game hard S ver h1 n l h
  op e h := passed S ver h (.inl (.inl e))
  hash q h := passed S ver h (.inl (.inr q))
  job j pk r h := job hard S ver h j pk r
  fin st r h := fin hard S ver h st r
  steps := Back.steps S ver
  values := Back.values S ver

end Sylvanite.Pw
