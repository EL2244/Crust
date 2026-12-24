import Glaze.Game.Proof.RimeKeys.SimulatedViews
/-! # Moves under a named key -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j i : Party Γ.ρ} {n : Numbers} {Qr run : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m m' : Mach Γ R} {g : Plays Γ R} {κ : Keys Γ} {r : Fin R}

theorem move_serve {c} (e : g r = some c) (y : Move (scheme₃ Γ)) : (moveAt r (.inl y)).serve (offers C n Qr X) g =
    (fun a => (a.1, update g r (some a.2))) <$> (model₃ Γ n.Qa n.Qs Qr).answer y c := by
  rw [moveAt, serve_call]
  show (fun a => (a.1, update g r a.2)) <$> shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ (X r).drawn) (.inl y) (g r) = _
  rw [e]; exact Functor.map_map ..
theorem Ties.moved (h : Ties C j X m g) {x} (nm : m.boxes (j, x) ≠ none) (hr : m.number x.first = some r) {B K L H}
    (off : ∀ y ≠ x, B y = m.board.coins y ∧ L y = m.logs y ∧ ∀ l, K (l, y) = m.merged (l, y)) (dom : ∀ l, m.merged (l, x) ≠ none → K (l, x) ≠ none)
    (plain : Plain (L x)) {c} (fit : Match C { m with board := { m.board with coins := B }, merged := K, logs := L, holder := H } x (X r).drawn c) :
    Ties C j X { m with board := { m.board with coins := B }, merged := K, logs := L, holder := H } (update g r (some c)) :=
  { h with
    idle := fun y e => by
      have : y ≠ x := by rintro rfl; exact nm e
      obtain ⟨a, b, d⟩ := h.idle y e
      exact ⟨(off y this).2.1.trans a, (off y this).1.trans b, fun l => ((off y this).2.2 l).trans (d l)⟩
    loaded := fun l y p e => ⟨by
      by_cases b : y = x
      exacts [b ▸ dom l (b ▸ (h.loaded _ _ _ e).1), ((off y b).2.2 l).trans_ne (h.loaded _ _ _ e).1], (h.loaded _ _ _ e).2⟩
    plain := fun y => by
      by_cases b : y = x; exacts [b ▸ plain, by simpa only [(off y b).2.1] using h.plain y]
    free := fun r' e => by
      by_cases b : r' = r
      · obtain ⟨p, a⟩ := Option.ne_none_iff_exists'.1 nm; exact ⟨_, b ▸ hr, (h.boxes _ _ _ a).1⟩
      · exact h.free r' (by rwa [update_of_ne b] at e)
    opened := fun v r' s a b => by
      obtain ⟨e, w, d, f, u⟩ := h.opened v r' s a b
      exact ⟨e, w, d, (update_of_ne (by rintro rfl; exact nm (b x ((h.number _ _ a).2.1 _ hr))) ..).trans f, u⟩
    tied := fun y r' e e' => by
      by_cases b : r' = r
      · subst b; cases h.once _ _ nm e ((h.number _ _ hr).2.1 _ e'); exact ⟨c, update_self .., fit⟩
      · have : y ≠ x := by rintro rfl; exact b (Option.some.inj (e'.symm.trans hr))
        obtain ⟨c', a, z⟩ := h.tied y r' e e'
        exact ⟨c', (update_of_ne b ..).trans a, z.pub, by simpa only [(off y this).2.1] using z.events, z.shared.trans (off y this).1.symm,
          fun l hl => by simpa only [(off y this).2.2] using z.state l hl⟩ }
theorem ask_coins {x} (k : m.board.Certified x) (c y) : m.ask C c (.coins x y) = (fun r => (r.1, { m with board :=
    { m.board with coins := update m.board.coins x r.2 } })) <$> sample (ideal₂ (· ∈ C) c y.1 (m.board.coins x)) := by
  rw [Mach.ask, board, if_pos k]; rfl
theorem turn_coins (c x y) : Turn test C j n Qr runs X (.ask c (.coins x y)) := fun m κ g h ag a => by
  rw [machine_of test a]
  by_cases k : m.board.Certified x
  · have nm := a.2 k
    obtain ⟨r, w, hr, -, e, z⟩ := h.game nm
    obtain ⟨l, ev, th⟩ := z.events
    have bad := corrupt_eq (th.plain (h.plain x)) ev
    simp only [feign, below₇, if_pos (show (lab m κ).board.Certified x from k), show (lab m κ).number x.first = some r from hr, serve_map, serve_seq,
      move_serve e, Model.answer, bad, if_pos a.1, answer, Mach.before, ask_coins k, z.shared]
    refine .both _ fun b _ => .ret (.inr ⟨rfl, ⟨κ, rfl, ag⟩, ?_⟩)
    exact h.moved nm hr (K := m.merged) (L := m.logs) (H := m.holder) (fun y e => ⟨update_of_ne e .., rfl, fun _ => rfl⟩) (fun _ => id) (h.plain x)
      ⟨z.pub, ⟨l, ev, th⟩, (update_self x b.2 m.board.coins).symm, z.state⟩
  · simp only [feign, below₇, if_neg (show ¬ (lab m κ).board.Certified x from k), board]
    show Side _ (_ <$> m.ask C c (.coins x y)) _
    rw [Mach.ask, board, if_neg k]
    exact .both _ fun b _ => .ret (.inr ⟨rfl, ⟨κ, rfl, ag⟩, h⟩)
theorem session_side {x} (k : m.board.Certified x) (y s) :
    Side (fun a b => a.1 = b.1 ∧ a.2 = { m with board := { m.board with coins := update m.board.coins x b.2 } }) (m.stepOn C i run x y s)
      (((scheme₃ Γ).step i run y () s).serve ((scheme₃ Γ).link (· ∈ C) i) (m.board.coins x)) := by
  refine .serve (I := fun m' z => m' = { m with board := { m.board with coins := update m.board.coins x z } }) ?_ (.none _ 0) (by rw [update_eq_self])
  rintro (y | y) _ z - rfl
  · exact .ask y fun _ => .ret ⟨rfl, rfl⟩
  · dsimp only
    rw [ask_coins (by exact k)]
    simp only [update_self, update_idem]
    exact .both _ fun _ _ => .ret ⟨rfl, rfl⟩
/-- The holders after a step that said `o`. -/
def holding' (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) (o : (scheme₃ Γ).Out) :=
  (m.after (.act i run (.session x y)) (some o)).holder
theorem feign_session (E) {x y} (ld : (i, x, process run) ∈ m.loaded) (hr : m.number x.first = some r) :
    feign test C j E (.act i run (.session x y)) (secs m, lab m κ) = if m.Passes i run x y then (fun o => (o.map (·.1), secs m,
      { lab m κ with holder := o.elim m.holder fun o => holding' m i run x y o.1 })) <$> moveAt r (.inl (.step i run y))
    else pure (some (.inner .refused, none), secs m, lab m κ) := by
  by_cases p : m.Passes i run x y <;> [rw [if_pos p]; rw [if_neg p]] <;>
    simp only [feign, pretend₇, show (lab m κ).loaded = m.loaded from rfl, show (lab m κ).number = m.number from rfl, if_pos ld, hr] <;>
    rcases y with t | ⟨y, os⟩
  · simp only [Functor.map_map, update_eq_self]
    congr 1; funext o; cases o <;> rfl
  · cases y with
    | pool1 id S B =>
      simp only [Functor.map_map, update_eq_self]
      congr 1; funext o; rcases o with _ | ⟨⟨o, _⟩, _⟩; rfl; cases o <;> rfl
    | _ =>
      dsimp only
      rw [if_pos (by exact p)]
      simp only [Functor.map_map, update_eq_self]
      congr 1; funext o; cases o <;> rfl
  · exact (p trivial).elim
  · cases y with
    | pool1 id S B => exact (p trivial).elim
    | _ =>
      dsimp only
      rw [if_neg (by exact p)]
      simp only [map_pure, update_eq_self]
/-- A step that goes to the game. -/
theorem passed (u : Unweighted Γ.Δ) (h : Ties C j X m g) (ag : Agree C κ m.board.keys) {x y s} (a : m.Allows C j n Qr runs (.act i run (.session x y)))
    (ld : (i, x, process run) ∈ m.loaded) (e : m.merged (i, x) = some s) (hr : m.number x.first = some r) :
    Side (After C j X) ((fun r => (r.1, r.2.after (.act i run (.session x y)) r.1)) <$>
        (fun r => (some r.1.1.1, { r.2 with merged := update r.2.merged (i, x) (some r.1.2) })) <$> m.stepOn C i run x y s)
      ((fun a => ((a.1.map (·.1), secs m, { lab m κ with holder := a.1.elim m.holder fun o => holding' m i run x y o.1 }), a.2)) <$>
        (moveAt r (.inl (.step i run y))).serve (offers C n Qr X) g) := by
  obtain ⟨-, k, nm⟩ := h.loaded _ _ _ ld
  obtain ⟨_, w, hr', -, hw, z⟩ := h.game nm
  cases hr.symm.trans hr'
  obtain ⟨l, ev, th⟩ := z.events
  have bad := corrupt_eq (th.plain (h.plain x)) ev
  obtain ⟨d, st⟩ := z.state i a.1
  have go : i ∉ C ∧ (model₃ Γ n.Qa n.Qs Qr).allows w.log i run y ∧ (y.isLeft → ∀ t, ¬ w.log.Started i run t) :=
    ⟨a.1, (allows_iff (w' := ⟨w.log.pub, l⟩) ev).2 ((th.allows _ _).1 (a.2 ld).1), fun b t c => ((a.2 ld).2 b).1 t
      (let ⟨o, n, c⟩ := (started_iff (w' := ⟨w.log.pub, l⟩) ev).1 c; ⟨o, n, th.sub _ c⟩)⟩
  rw [move_serve hw, answer_step (s := s) u bad (st.trans (by rw [e]; rfl)) go, z.shared]
  simp only [_root_.map_bind, Functor.map_map]
  refine .right _ fun _ => (session_side k _ _).map ?_
  rintro ⟨⟨⟨o, _⟩, s'⟩, _⟩ ⟨_, b⟩ ⟨⟨⟩, ⟨⟩⟩
  refine .inr ⟨rfl, ⟨κ, rfl, ag⟩, ?_⟩
  refine h.moved nm hr (H := holding' m i run x y o) (fun y f => ⟨update_of_ne f .., update_of_ne f .., fun l => update_of_ne (by simp [f]) ..⟩) (fun l => ?_) ?_
    ⟨z.pub, ⟨.step i run y o [] :: l, by simp only [Log.add, ev, List.cons_append], ?_⟩, (update_self x b m.board.coins).symm, fun l hl => ?_⟩
  · rw [update_apply]; split; exacts [fun _ => nofun, id]
  · rw [update_self]; rintro _ (_ | ⟨_, b⟩)
    exacts [⟨_, _, _, _, rfl, fun l => ((a.2 ld).2 l).2⟩, h.plain x _ b]
  · dsimp only; rw [update_self]; exact .keep _ th
  · by_cases c : l = i
    · subst c; exact ⟨d, by simp only [update_self, Option.getD]⟩
    · simpa only [update_of_ne c, update_of_ne (show (l, x) ≠ (i, x) by simp [c])] using z.state l hl
theorem turn_session (u : Unweighted Γ.Δ) (x y) : Turn test C j n Qr runs X (.act i run (.session x y)) := fun m κ g h ag a => by
  rw [machine_of test a, show m.before j (.act i run (.session x y)) = m from rfl]
  by_cases ld : (i, x, process run) ∈ m.loaded
  swap
  · simp only [answer, le_refl, if_true, feign, pretend₇, show (lab m κ).loaded = m.loaded from rfl, if_neg ld]
    exact .ret (Or.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, ag⟩, h⟩)
  obtain ⟨mg, -, nm⟩ := h.loaded _ _ _ ld
  obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 mg
  obtain ⟨r, w, hr, -, hw, z⟩ := h.game nm
  rw [feign_session _ ld hr]
  simp only [answer, le_refl, if_true, if_pos ld, e, Option.elim_some]
  split
  · rw [serve_map]; exact passed u h ag a ld e hr
  next p =>
  have idle : Idle (.step i run y (.inner .refused, none) []) ∧ holding' m i run x y (.inner .refused, none) = m.holder := by
    rcases y with t | ⟨y, os⟩
    · exact (p trivial).elim
    · cases y <;> first | exact (p trivial).elim | exact ⟨⟨rfl, rfl⟩, rfl⟩
  obtain ⟨l, ev, th⟩ := z.events
  have := h.moved nm hr (B := m.board.coins) (K := m.merged) (L := update m.logs x (.step i run y (.inner .refused, none) [] :: m.logs x))
    (H := holding' m i run x y (.inner .refused, none)) (fun y f => ⟨rfl, update_of_ne f .., fun _ => rfl⟩) (fun _ => id)
    (by rw [update_self]; rintro _ (_ | ⟨_, b⟩); exacts [⟨_, _, _, _, rfl, fun l => ((a.2 ld).2 l).2⟩, h.plain x _ b])
    ⟨z.pub, ⟨l, ev, by dsimp only; rw [update_self]; exact .drop idle.1 th⟩, z.shared, z.state⟩
  rw [← hw, update_eq_self] at this
  refine .ret (Or.inr ⟨rfl, ⟨κ, Prod.ext rfl ?_, ag⟩, this⟩)
  show lab m κ = { lab m κ with holder := holding' m i run x y (.inner .refused, none) }
  rw [idle.2]; rfl

end Glaze.Game.RimeKeys.Plant.Simulating
