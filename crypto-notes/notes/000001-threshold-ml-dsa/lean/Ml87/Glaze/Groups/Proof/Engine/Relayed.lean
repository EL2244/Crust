import Ml87.Glaze.Groups.Proof.Engine.Relog
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Relayed` for keys on small groups.
/-! # A game over a session, and a relayed game, as games of machines -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
attribute [local irreducible] Prog.Same
variable {Γ : Setting} {τ : Testing} {S S' : Session Γ} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {m : Machine S}

/-- The state of a game and that of a machine's game agree, where `J` relates session and machine. -/
structure Fitted (C : Finset (Party Γ.ρ)) (J : S'.State → m.σ → Prop) (g : Config (scheme₂ Γ τ S')) (u : Hall τ S m.σ) : Prop where
  (log : g.log = relog S' u.1) (bad : g.log.Corrupt = (· ∈ C)) (state : g.state = u.2.1) (session : J g.shared.1 u.2.2.1) (board : g.shared.2 = u.2.2.2)
variable {J : S'.State → m.σ → Prop} {g : Config (scheme₂ Γ τ S')} {u : Hall τ S m.σ}
theorem Fitted.oracle (h : Fitted C J g u) (y) : Like (fun a b => a.1 = b.1 ∧ Fitted C J a.2 b.2)
    ((model₂ Γ τ S' Qa Qs).answer (.oracle y) g) (m.answer τ C Qa Qs (.oracle y) u) := Like.map ((Like.refl _).mono fun _ _ e => ⟨e, h⟩)
theorem Fitted.posted (h : Fitted C J g u) (c y) : Like (fun a b => a.1 = b.1 ∧ Fitted C J a.2 b.2)
    ((model₂ Γ τ S' Qa Qs).answer (.ideal c (.inr (.inr y))) g) (m.answer τ C Qa Qs (.ideal c (.inr (.inr y))) u) := by
  simp only [Model.answer, Machine.answer, h.bad, ideal₂, Machine.ideal, h.board]
  split
  · exact Like.map (.sample (.both _ fun _ _ => ⟨rfl, h.log, h.bad, h.state, h.session, rfl⟩))
  · exact .pure ⟨rfl, h⟩
theorem Fitted.step (hS : S'.late = true) (own : ∀ i ∉ C, ∀ x z z', J z z' → Tied (fun a b => a.1 = b.1 ∧ J a.2 b.2) (S'.own (· ∈ C) i x z) (m.own i x z'))
    (h : Fitted C J g u) (i run y) : Like (fun a b => a.1 = b.1 ∧ Fitted C J a.2 b.2)
    ((model₂ Γ τ S' Qa Qs).answer (.step i run y) g) (m.answer τ C Qa Qs (.step i run y) u) := by
  have e : (¬ g.log.Corrupt i ∧ (model₂ Γ τ S' Qa Qs).allows g.log i run y ∧ (y.isLeft → ∀ t, ¬ g.log.Started i run t)) = Allowed τ C Qa Qs u.1 i run y := by
    rw [← allowed_eq S', ← h.log, h.bad]; rfl
  simp only [Model.answer, Machine.answer, e]
  split
  swap; · exact .pure ⟨rfl, h⟩
  next ok =>
  refine .left (Prog.Same.sample_pure ..) ?_
  simp only [serve_map, serve_via, hS, h.state, bind_map_left]
  rw [← bind_pure_comp]
  refine (Like.serve (I := fun (z : Ideal S') (z' : m.σ × Board Γ) => J z.1 z'.1 ∧ z.2 = z'.2) (fun x z z' t => ?_) _ ⟨h.session, h.board⟩).bind fun a b t => .pure ?_
  · rcases x with x | x | x <;> simp only [serve_call, Scheme.link, Machine.link, ideal₂, h.bad, Option.elim]
    · exact Like.map ((Like.refl _).mono fun _ _ e => ⟨e, t⟩)
    · exact .sample (.map ((own i ok.1 x _ _ t.1).mono fun _ _ _ _ v => ⟨v.1, v.2, t.2⟩))
    · rw [t.2]; exact .sample (.both _ fun _ _ => ⟨rfl, t.1, rfl⟩)
  · rw [t.1]
    refine ⟨rfl, by rw [h.log]; rfl, ?_, rfl, t.2.1, t.2.2⟩
    rw [← h.bad]; funext j; simp [Log.Corrupt, Log.add]
theorem fitted_first {pub st z z'} (h : J z z') : Fitted (τ := τ) C J ⟨⟨pub, C.toList.map .corrupt⟩, st, z, {}⟩ (first τ C pub, st, z', {}) :=
  ⟨by simp only [relog, first, List.map_map]; rfl, funext fun i => by simp [Log.Corrupt], rfl, h, rfl⟩
theorem game_eq (A : Adversary (scheme₂ Γ τ S') (Forgery (types Γ))) :
    (model₂ Γ τ S' Qa Qs).game C ((model₂ Γ τ S' Qa Qs).unapproved 0) A = opening C >>= fun x => sample S'.start >>= fun z =>
      (A x.1).serve (model₂ Γ τ S' Qa Qs).answer ⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, z, {}⟩ >>= fun r => verdict τ Qa Qs r.1 r.2.log := by
  simp only [Model.game, Model.play, opening, LawfulMonad.bind_assoc, bind_map_left, pure_bind, goal_eq]

variable (S C) in
/-- The session as a machine. -/
abbrev itself : Machine S := ⟨S.State, S.start, S.net (· ∈ C), S.own (· ∈ C)⟩
theorem game_itself (hS : S.late = true) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) :
    ((model₂ Γ τ S Qa Qs).game C ((model₂ Γ τ S Qa Qs).unapproved 0) A).Same ((itself S C).game τ C Qa Qs A) := by
  rw [game_eq]
  refine Prog.Same.right _ fun x => Prog.Same.right _ fun z => Like.same ?_
  refine (Like.serve (I := Fitted (m := itself S C) C Eq) (fun y g u h => ?_) _ (fitted_first rfl)).bind fun a b t => by
    rw [t.1, t.2.log, verdict_eq]; exact .refl _
  rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y | y⟩
  · exact h.oracle y
  · exact h.step hS (fun i _ x z z' e => e ▸ (Tied.refl _).mono fun _ _ _ _ e => ⟨congrArg _ e, congrArg _ e⟩) i run y
  · simp only [Model.answer, model₂, Model.static, false_and, if_false]; exact .pure ⟨rfl, h⟩
  · simp only [Model.answer, Machine.answer, h.bad, ideal₂, Machine.ideal, h.board, h.session]
    split
    · exact Like.map (.sample (.both _ fun _ _ => ⟨rfl, h.log, h.bad, h.state, rfl, rfl⟩))
    · exact .pure ⟨rfl, h⟩
  · simp only [Model.answer, Machine.answer, h.bad, ideal₂, Machine.ideal, h.board, h.session]
    split
    · cases c
      · exact Like.map (.sample (.pure ⟨rfl, h.log, h.bad, h.state, h.session, h.board⟩))
      · exact Like.map (.sample (.both _ fun _ _ => ⟨rfl, h.log, h.bad, h.state, rfl, rfl⟩))
    · exact .pure ⟨rfl, h⟩
  · exact h.posted c y

section
variable {Q θ X Y : Type} {R : Q → Type} (C) (S') (start : PMF (θ × X × S'.State)) (ν : (x : S.Net) → θ × X × S'.State → PMF (S.Reply x × θ × X × S'.State))
  (own : Party Γ.ρ → (x : Run Γ) → θ → x.Ans × θ)
/-- A relay with what lies below it, as a machine. -/
abbrev stacked : Machine S where
  σ := θ × X × S'.State
  start := start
  net := ν
  own i x z := if i ∈ C then pure ((own i x z.1).1, (own i x z.1).2, z.2) else (S'.own (· ∈ C) i x z.2.2).map fun r => (r.1, z.1, z.2.1, r.2)
variable {C S' start ν own} {H : (q : Q) → Y → Oracles Γ (R q × Y)} {mk : X → Config (scheme₂ Γ τ S') → Y}
  {move : (y : Move (scheme₂ Γ τ S')) → Prog Q R y.Reply} {net : (x : S.Net) → θ → Prog Q R (S.Reply x × θ)}
theorem relayed (hS : S'.late = true)
    (hm : ∀ y x g, (∀ c z, y ≠ .ideal c (.inl z)) → ((move y).serve H (mk x g)).Same ((fun r => (r.1, mk x r.2)) <$> (model₂ Γ τ S' Qa Qs).answer y g))
    (hn : ∀ y t x g, g.log.Corrupt = (· ∈ C) → ((net y t).serve H (mk x g)).Same
      ((fun r => ((r.1, r.2.1), mk r.2.2.1 { g with shared := (r.2.2.2, g.shared.2) })) <$> sample (ν y (t, x, g.shared.1))))
    {α : Type} (p : Prog (Move (scheme₂ Γ τ S)) Move.Reply α) (t x pub st z) :
    Like (fun a b => a.1.1 = b.1 ∧ ∃ x g, a.2 = mk x g ∧ g.log = relog S' b.2.1)
      ((p.serve (relaying C move net own) t).serve H (mk x ⟨⟨pub, C.toList.map .corrupt⟩, st, z, {}⟩))
      (p.serve ((stacked S' C start ν own).answer τ C Qa Qs) (first τ C pub, st, (t, x, z), {})) := by
  let m := stacked S' C start ν own
  let J (t : θ) (x : X) (z : S'.State) (z' : m.σ) : Prop := z' = (t, x, z)
  rw [serve_serve_pair]
  refine Like.mapL ((Like.serve (I := fun (a : θ × Y) (u : Hall τ S m.σ) => ∃ x g, a.2 = mk x g ∧ Fitted C (J a.1 x) g u) ?_ p
    ⟨x, _, rfl, fitted_first rfl⟩).mono fun a b ⟨e, x, g, e', h⟩ => ⟨e, x, g, e', h.log⟩)
  rintro y ⟨t, _⟩ u ⟨x, g, rfl, h⟩
  have pass {y' : Move (scheme₂ Γ τ S')} {β : Type} {f : y'.Reply → β} {q : Oracles Γ (β × Hall τ S m.σ)} (ne : ∀ c z, y' ≠ .ideal c (.inl z))
      (k : Like (fun a b => f a.1 = b.1 ∧ Fitted C (J t x) a.2 b.2) ((model₂ Γ τ S' Qa Qs).answer y' g) q) :
      Like (fun (a : β × θ × Y) b => a.1 = b.1 ∧ ∃ x g, a.2.2 = mk x g ∧ Fitted C (J a.2.1 x) g b.2)
        ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (f r, t)) <$> move y').serve H (mk x g)) q := by
    rw [serve_map, Functor.map_map]
    exact Like.mapL <| .left (hm y' x g ne) <| Like.mapL (k.mono fun a b v => ⟨v.1, x, _, rfl, v.2⟩)
  rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y | y⟩
  · exact pass (f := id) (fun _ _ e => by cases e) (h.oracle y)
  · refine pass (f := id) (fun _ _ e => by cases e) (h.step hS (fun i hi y z z' e => ?_) i run y)
    subst e; simp only [m, if_neg hi]
    exact .mapR (.self _ fun _ _ => ⟨rfl, rfl⟩)
  · exact .pure ⟨rfl, x, g, rfl, h⟩
  · simp only [relaying, Machine.answer, Machine.ideal]
    split
    swap; · exact .pure ⟨rfl, x, g, rfl, h⟩
    rw [serve_map, Functor.map_map, show u.2.2.1 = (t, x, g.shared.1) from h.session]
    exact Like.map <| .left (hn y t x g h.bad) <| Like.mapL <| .sample <| .mapR <| .self _ fun r _ => ⟨rfl, _, _, rfl, h.log, h.bad, h.state, rfl, h.board⟩
  · simp only [relaying, Machine.answer, Machine.ideal, serve_pure, map_pure]
    split
    swap; · exact .pure ⟨rfl, x, g, rfl, h⟩
    next ok =>
    refine Like.mapR (.sure fun b hb => ?_)
    rcases c with _ | i
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
      exact ⟨rfl, x, g, rfl, h.log, h.bad, h.state, h.session, h.board⟩
    · simp only [Option.elim, m, if_pos (ok i rfl), show u.2.2.1 = (t, x, g.shared.1) from h.session] at hb
      obtain ⟨_, hb', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hb'
      exact ⟨rfl, x, g, rfl, h.log, h.bad, h.state, rfl, h.board⟩
  · exact pass (f := id) (fun _ _ e => by cases e) (h.posted c y)
end

end Glaze.Game.Joined.OnEngine
