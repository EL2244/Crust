import Glaze.Finer.Game.Statement.GeneratedRuns
import Glaze.Finer.Game.Proof.Generated.SignsAfterKey
import Glaze.Finer.Game.Proof.Generated.SignsAfterShift
-- A copy of `Glaze.Game.Proof.Generated.SignsAfterInside` for cells of 11 bits and more signers.
/-! # Under a certified key that all honest parties hold, a session is the session of the game with a dealt key -/
noncomputable section
namespace Glaze.Game.Generated.After
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map game
open Common.Threshold Common.Threshold.Witness Function Classical JointTest Game.Run
open Finset hiding image pi
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop} {σ α : Type} {R₀ Qa Qs Qr : ℕ}

/-- An allowed step, under any host of the oracles. -/
theorem under_step {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (h : (y : O) → σ → PMF (RO y × σ)) {i run x}
    (c : Config S) (t : σ) (ok : ¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) :
    Common.under h M.answer (.step i run x) (c, t) = S.coins.bind fun u =>
      (lawWith (Common.under h (S.link c.log.Corrupt i)) (S.step i run x u (c.state i)) (c.shared, t)).map fun r =>
        (some r.1.1, ⟨c.log.add (.step i run x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2.1⟩, r.2.2) := by
  simp only [Common.under, Model.answer, if_pos ok, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [lawWith_seq, lawWith_serve', PMF.bind_map, PMF.map_bind]
  simp only [Function.comp, lawWith_pure, PMF.pure_map]
  rfl
/-- Inputs and replies of the steps that are no commands. -/
def inputs (w : Log (scheme₃ Γ)) : List ((scheme₃ Γ).In × (scheme₃ Γ).Out) :=
  w.events.filterMap fun | .step _ _ (.inr x) o _ => some (x, o) | _ => none
theorem allows_inputs {w w' : Log (scheme₃ Γ)} (e : inputs w = inputs w') (i run run' x) :
    (model₃ Γ Qa Qs Qr).allows w i run (.inr x) ↔ (model₃ Γ Qa Qs Qr).allows w' i run' (.inr x) := by
  have key {β} (f : Event (scheme₂ Γ) → Option β) (left : ∀ i r t o n, f (.step i r (.inl t) o n) = none) (bad : ∀ i, f (.corrupt i) = none)
      (right : ∀ j r x o n, f (.step j r (.inr x) o n) = f (.step i 0 (.inr x) o [])) :
      (plainLog w).events.filterMap f = (plainLog w').events.filterMap f := by
    have one (w : Log (scheme₃ Γ)) : (plainLog w).events.filterMap f = (inputs w).filterMap fun p => f (.step i 0 (.inr p.1.1) p.2.1 []) := by
      rw [plainLog, inputs, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr ?_
      rintro (⟨_, _, _ | _, _, _⟩ | _) -
      exacts [left .., right .., bad _]
    rw [one, one, e]
  obtain ⟨x, os⟩ := x
  cases x <;> try rfl
  all_goals
    simp only [model₃, model₂, Sum.map_inr]
    rw [key _ (fun _ _ _ _ _ => rfl) (fun _ => rfl)]
  · rintro _ _ x _ _; cases x <;> rfl
  · rintro _ _ x o _; cases x <;> try rfl
    rcases o with o | _ <;> try rfl
    cases o <;> rfl

variable (G : Table₄ Γ) {h : (y : _ ⊕ Ora₅ Γ.ρ) → σ → PMF (Hashes₅ Γ y × σ)} (H : ∀ z t, h (.inl z) t = .pure (G z, t)) (y : Ident Γ.ρ)
/-- The resources hold the coins of the key `y`. -/
def Holds (z : Board Γ) (z' : Ideal Γ) : Prop := z.coins y = z' ∧ z.Certified y
structure Mirrors (c : Config (scheme₅ Γ test binds)) (c' : Config (scheme₃ Γ)) : Prop where
  state : ∀ i, ¬ c'.log.Corrupt i → (c.state i).2 y = some (later₃ (c'.state i))
  shared : Holds y c.shared c'.shared
  corrupt : c.log.Corrupt = c'.log.Corrupt
  seen : inputs (under y c.log) = inputs c'.log
  began : ∀ i, (∃ t, c.log.Started i 1 t) ↔ ∃ t, c'.log.Started i 0 t
variable {y}
theorem coins_cpl (bad c a) {z z'} (e : Holds y z z') (t : σ) : Cpl (fun r r' => r.1.1 = r'.1 ∧ Holds y r.1.2 r'.2)
    (lawWith h (board bad c (.coins y a) z) t) (ideal₂ bad c a.1 z') := by
  rw [board, if_pos e.2, lawWith_map, lawWith_sample, PMF.map_comp, e.1]
  exact Cpl.graph _ _ fun r _ => ⟨rfl, by simp, e.2⟩
include H
theorem session_cpl (bad i) {x x'} (e : ∀ r, control₅ binds i x r = (fun o => (o.elim .quiet .inner, r)) <$> op₅ (.session y x'))
    {s : (scheme₅ Γ test binds).State} {s'} (hs : s.2 y = some (later₃ s')) {z z'} (hz : Holds y z z') (t : σ) :
    Cpl (fun r r' => r.1.1 = (.inner r'.1.1.1, []) ∧ r'.1.1.2 = [] ∧ r.1.2.2 y = some (later₃ r'.1.2) ∧ Holds y r.2.1 r'.2)
      (lawWith (Common.under h ((scheme₅ Γ test binds).link bad i)) ((scheme₅ Γ test binds).step i 1 x () s) (z, t))
      (lawWith (desk G bad i) ((scheme₃ Γ).step i 0 x' () s') z') := by
  have notes : Leaves (·.1.2 = []) ((scheme₃ Γ).step i 0 x' () s') := by
    dsimp only
    split_ifs
    exacts [rfl, leaves_map _ _ (leaves_all _ fun _ => rfl)]
  have later := step₃_later i 0 x' s'
  generalize (scheme₃ Γ).step i 0 x' () s' = p at notes later
  change Cpl _ (lawWith _ (_ <$> (control₅ binds i x _).serve _ _) _) _
  rw [e, serve_map, op₅, serve_call, operate₅, hs, Option.elim_some, later, via_map, lawWith_map, lawWith_map, lawWith_map, lawWith_map,
    PMF.map_comp, PMF.map_comp, PMF.map_comp, lawWith_via]
  refine Cpl.map_left (((cpl_run (Rel := fun u z' => Holds y u.1 z') (ok := fun _ => True) ?_ p (only_all p) hz).right
    (lawWith_leaves notes z')).imp ?_)
  · rintro (o | a) ⟨z, t⟩ z' - hz
    · simp only [lawWith_call, Common.under, Scheme.link, lawWith_map, H, PMF.pure_map]
      exact Coupled.pure ⟨rfl, hz⟩
    · simp only [ask₅, lawWith_call, Common.under, Scheme.link, desk, sample, fixed, PMF.bind_pure]
      exact Cpl.map_left (coins_cpl bad (some i) a hz t)
  · rintro ⟨r, u⟩ ⟨_, z'⟩ ⟨⟨rfl, hz⟩, n⟩
    exact ⟨rfl, n, by simp, hz⟩

/-- One step of a session. -/
theorem step_cpl {i x x'} (e : ∀ r, control₅ binds i x r = (fun o => (o.elim .quiet .inner, r)) <$> op₅ (.session y x'))
    (left : x.isLeft = x'.isLeft) (seen : ∀ (w : Log (scheme₅ Γ test binds)) (w' : Log (scheme₃ Γ)) o, inputs (under y w) = inputs w' →
      inputs (under y (w.add (.step i 1 x (.inner o) []))) = inputs (w'.add (.step i 0 x' o [])))
    {c : Config (scheme₅ Γ test binds)} {c'} (m : Mirrors y c c')
    (allows : (model₅ Γ test binds R₀ Qa Qs Qr).allows c.log i 1 x ↔ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x') (t : σ) :
    Cpl (fun r r' => (r.1 = none ∧ r'.1 = none ∨ ∃ o, r.1 = some (.inner o, []) ∧ r'.1 = some (o, [])) ∧ Mirrors y r.2.1 r'.2)
      (Common.under h (model₅ Γ test binds R₀ Qa Qs Qr).answer (.step i 1 x) (c, t)) (game G (model₃ Γ Qa Qs Qr) (.step i 0 x') c') := by
  have same : (¬ c.log.Corrupt i ∧ (model₅ Γ test binds R₀ Qa Qs Qr).allows c.log i 1 x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i 1 t)) ↔
      ¬ c'.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t) := by
    simp only [m.corrupt, allows, left, ← not_exists (p := Log.Started _ _ _), m.began]
  by_cases ok : ¬ c'.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t)
  · rw [under_step _ _ _ _ (same.2 ok), game_step G _ _ ok, turn, m.corrupt, PMF.map_bind]
    refine Cpl.draw _ fun _ _ => Coupled.map ((session_cpl G H _ i e (m.state i ok.1) m.shared t).imp ?_)
    rintro ⟨⟨_, s⟩, z, t⟩ ⟨⟨⟨o, _⟩, s'⟩, z'⟩ ⟨rfl, rfl, hs, hz⟩
    refine ⟨.inr ⟨o, rfl, rfl⟩, fun j good => ?_, hz, ?_, seen _ _ _ m.seen, fun j => ?_⟩
    · by_cases e : j = i
      · subst e; simpa using hs
      · simpa only [update_apply, if_neg e] using m.state j fun b => good (List.mem_cons_of_mem _ b)
    · funext j; simpa [Log.Corrupt, Log.add] using congrFun m.corrupt j
    · have := m.began j
      simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
      refine or_congr ?_ this
      rcases x with x | x <;> rcases x' with x' | x' <;> simp at left ⊢
  · simp only [Common.under, game, Model.answer, if_neg ok, if_neg (mt same.1 ok), lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨.inl ⟨rfl, rfl⟩, m⟩
theorem inside_cpl (x u c') (hx : Sent x) (m : Mirrors y u.1 c') : Cpl (fun r r' => r.1 = r'.1 ∧ Mirrors y r.2.1 r'.2)
    (lawWith (Common.under h (model₅ Γ test binds R₀ Qa Qs Qr).answer) (inside y x) u) (game G (model₃ Γ Qa Qs Qr) x c') := by
  obtain ⟨c, t⟩ := u
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨i, a⟩
  · simp only [inside, lawWith_call, Common.under, Model.answer, lawWith_map, H, PMF.pure_map]
    exact Coupled.pure ⟨rfl, m⟩
  · obtain ⟨rfl, hx⟩ := hx
    rcases x with x | x
    · obtain ⟨r, rfl⟩ := hx _ rfl
      simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G H (c := c) ?_ ?_ ?_ m ?_ t).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ => rfl, rfl, fun _ _ _ => id, Iff.rfl, by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
    · simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G H (c := c) ?_ ?_ (fun _ _ _ e => ?_) m ?_ t).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ => rfl, rfl, by simpa [inputs, under, Log.add] using e, allows_inputs m.seen i 1 0 x,
        by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
  · exact hx.elim
  · simp only [inside, lawWith_call, Common.under, Model.answer, game, show c.log.Corrupt = _ from m.corrupt]
    split_ifs
    · simp only [lawWith_map, fixed_map, PMF.map_comp, sample, fixed, PMF.bind_pure]
      exact Coupled.map ((coins_cpl _ i a m.shared t).imp fun r r' e => ⟨congrArg some e.1, m.state, e.2, m.corrupt, m.seen, m.began⟩)
    · simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, m⟩
/-- **Each result of the session in the game with a dealt key can come under the certified key.** -/
theorem inside_mem {p : Prog (Move (scheme₃ Γ)) Move.Reply α} (hp : Only Sent p) {u c'} (m : Mirrors y u.1 c') {a}
    (ha : a ∈ ((lawWith (game G (model₃ Γ Qa Qs Qr)) p c').map (·.1)).support) :
    ∃ u', (a, u') ∈ (lawWith (Common.under h (model₅ Γ test binds R₀ Qa Qs Qr).answer) (p.via (inside y)) u).support ∧ u'.1.shared.Certified y := by
  have e := Cpl.map_eq (f := fun r => (r.1, r.2.1.shared.Certified y)) (f' := fun r => (r.1, True))
    ((cpl_run (inside_cpl (R₀ := R₀) (Qa := Qa) (Qs := Qs) (Qr := Qr) G H) p hp m).imp fun _ _ e => Prod.ext e.1 (eq_true e.2.shared.2))
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨r', hr', e⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
  exact ⟨r'.2, by rw [lawWith_via, ← show r'.1 = r.1 from e]; exact hr', of_eq_true e'⟩

end Glaze.Game.Generated.After
