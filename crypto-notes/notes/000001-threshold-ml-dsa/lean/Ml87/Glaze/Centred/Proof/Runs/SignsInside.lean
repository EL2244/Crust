import Ml87.Glaze.Centred.Proof.Runs.SignsLater
import Ml87.Glaze.Centred.Game.Witness.ForgedWhole
-- A copy of `Glaze.Centred.Proof.Runs.SignsInside` at the constants of ML-DSA-87.
/-! # Under a key that all honest parties have loaded, a session is the session of the game with a dealt key -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked only_sample
open Finset hiding image pi
open Gyre.Links (Primitives)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {α : Type} {R₀ Qa Qs Qr : ℕ}

/-! ## The moves of the honest network -/
/-- Each command is a request to sign. -/
def Asks {τ : Types} {β : Type} (x : Command τ ⊕ β) : Prop := ∀ t, x = .inl t → ∃ r, t = .sign r
def Sent : Move (scheme₇ D) → Prop | .step _ run x => run = 0 ∧ Asks x | .corrupt _ => False | _ => True
theorem only_state {Q σ β : Type} {R : Q → Type} {ok : Q → Prop} {n : ℕ} {f : Fin n → StateT σ (Prog Q R) β} (h : ∀ i s, Only ok (f i s)) (s) :
    Only ok (each n f s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact only_bind (p := f 0 s) (h 0 s) fun r => only_bind (p := each n (fun i => f i.succ) r.2) (ih (fun _ => h _) _) fun _ => trivial
theorem only_obey (i) (p : Calls₇ Γ α) : Only Sent (Rounds.obey (S := scheme₇ D) i p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨trivial, ih⟩
    | inr x => rw [Rounds.obey]; exact ⟨trivial, fun r => by cases r; exacts [trivial, ih _]⟩
theorem only_installing (kept) (J : Job Γ) (last x) : Only Sent (installing (D := D) kept J last x) := by
  have lead (J : Job Γ) : Only (fun y => ∀ x, y = .round x → Asks x) (J.lead₂ (step := step₂) x.1 last).run := by
    obtain ⟨done, later, -, e, only⟩ := Witness.lead₂_shape (J := J) x.1 last
    rw [e]
    refine only_seq (only_round ?_) fun _ => via_self later.run ▸ only_via only fun y h => only_call ?_
    · rintro _ ⟨⟩ _ ⟨⟩; exact ⟨_, rfl⟩
    · rintro _ rfl _ rfl; cases h.1
  rw [installing, carrying]
  refine only_map (only_serve (P := fun y : Act (scheme₇ D) => ∀ x, y = .round x → Asks x) (only_bind (only_call (by rintro _ ⟨⟩ _ ⟨⟩)) fun y => ?_) ?_ _)
  · split
    swap; · trivial
    refine only_via (P := fun y => ∀ x, y = .round x → Asks x) (only_map (only_serve (lead _) ?_ _)) ?_
    · rintro ((y | y) | y | y) m h
      iterate 2 exact only_map (only_call nofun)
      · cases y <;> first | exact only_map (only_call nofun) | trivial
      · refine only_map (only_call ?_)
        rintro _ ⟨⟩ t e
        cases y <;> cases e
        exact h _ rfl _ rfl
    · rintro (y | ⟨y, m⟩ | y) h
      · exact only_call nofun
      · cases y <;> exact only_call nofun
      · refine only_map (only_call ?_)
        rintro _ ⟨⟩ t e
        cases y <;> cases e
        exact h _ rfl _ rfl
  · rintro (y | y | y) st h
    iterate 2 exact only_map (only_call trivial)
    refine only_state (fun i st => ?_) st
    split_ifs
    · unfold deliver
      cases st i
      exacts [only_map (only_call ⟨rfl, h _ rfl⟩), only_bind only_sample fun _ => only_bind (only_obey ..) fun _ => trivial]
    · trivial

/-! ## The two games -/
/-- Inputs and replies of the steps that are no commands. -/
def inputs (w : Log (scheme₇ D)) : List (In₇ Γ × Said₇ Γ) := w.events.filterMap fun | .step _ _ (.inr x) o _ => some (x, o) | _ => none
theorem allows_inputs {w w' : Log (scheme₇ D)} (e : inputs w = inputs w') (i run run' x) :
    (model₇ D Qa Qs Qr).allows w i run (.inr x) ↔ (model₇ D Qa Qs Qr).allows w' i run' (.inr x) := by
  have key {β} (f : Event (scheme₇ D) → Option β) (left : ∀ i r t o n, f (.step i r (.inl t) o n) = none) (bad : ∀ i, f (.corrupt i) = none)
      (right : ∀ j r x o n, f (.step j r (.inr x) o n) = f (.step i 0 (.inr x) o [])) : w.events.filterMap f = w'.events.filterMap f := by
    have one (w : Log (scheme₇ D)) : w.events.filterMap f = (inputs w).filterMap fun p => f (.step i 0 (.inr p.1) p.2 []) := by
      rw [inputs, List.filterMap_filterMap]
      refine List.filterMap_congr ?_
      rintro (⟨_, _, _ | _, _, _⟩ | _) -
      exacts [left .., right .., bad _]
    rw [one, one, e]
  have a : requests w = requests w' := key _ (fun _ _ _ _ _ => rfl) (fun _ => rfl) fun _ _ x _ _ => by cases x <;> rfl
  have b : Named.answers w = Named.answers w' := key _ (fun _ _ _ _ _ => rfl) (fun _ => rfl) fun _ _ x o _ => by
    rcases x with _ | _ | ⟨x, _⟩ <;> try rfl
    cases x <;> try rfl
    rcases o with _ | ⟨o | _, _⟩ <;> try rfl
    cases o <;> rfl
  rcases x with _ | _ | ⟨x, _⟩
  exacts [.rfl, by simp only [model₇, a], by cases x <;> simp only [model₇, b]]
abbrev Answers₅ (Γ : Setting) (π : Primitives) := (z : Hash₅ Γ π) → Hashes₅ Γ π z
def Answers₅.low (G : Answers₅ Γ π) : Answers₇ Γ := fun z => G (.inl z)
abbrev model₅ (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (R₀ Qa Qs Qr : ℕ) : Model (scheme₅ π D test) :=
  modelOn D test True True _ _ _ R₀ Qa Qs Qr
def Has (kid : Dig) (s : (scheme₅ π D test).State) (s' : (scheme₇ D).State) : Prop := kid ∈ s.2.2.1.loaded ∧ s.2.2.2 kid = some (later₇ s')
structure Mirrors (kid : Dig) (c : Config (scheme₅ π D test)) (c' : Config (scheme₇ D)) : Prop where
  state : ∀ i, ¬ c'.log.Corrupt i → Has kid (c.state i) (c'.state i)
  shared : c.shared.coins kid = c'.shared
  corrupt : c.log.Corrupt = c'.log.Corrupt
  seen : inputs (under kid c.log) = inputs c'.log
  began : ∀ i, (∃ t, c.log.Started i 1 t) ↔ ∃ t, c'.log.Started i 0 t
variable (G : Answers₅ Γ π) {kid : Dig}
abbrev game₅ (M : Model (scheme₅ π D test)) (x c) := fixed G (M.answer x c)
theorem coins_cpl (bad c a) {z : Register Γ π} : Cpl (fun r r' => r.1 = r'.1 ∧ r.2.coins kid = r'.2)
    (fixed G (register bad c (.coins kid a) z)) (ideal₂ bad c a.1 (z.coins kid)) := by
  rw [register, Witness.fixed_map]
  simp only [sample, fixed, PMF.bind_pure]
  exact Cpl.graph _ _ fun r _ => ⟨rfl, update_self ..⟩
theorem session_cpl (bad i) {x x'} {s : (scheme₅ π D test).State} {s'} (hs : Has kid s s') (e : ∀ r, control₅ i True True x r s.2.2.1 =
      op₅ .describe >>= fun _ => (fun o => (.inner o, r, s.2.2.1)) <$> op₅ (.session kid x')) (z : Register Γ π) :
    Cpl (fun r r' => r.1.1 = (.inner r'.1.1.1, []) ∧ r'.1.1.2 = [] ∧ Has kid r.1.2 r'.1.2 ∧ r.2.coins kid = r'.2)
      (lawWith (fun y z => fixed G ((scheme₅ π D test).link bad i y z)) ((scheme₅ π D test).step i 1 x () s) z)
      (lawWith (desk (𝒮 := scheme₇ D) G.low bad i) ((scheme₇ D).step i 0 x' () s') (z.coins kid)) := by
  have notes : Leaves (·.1.2 = []) ((scheme₇ D).step i 0 x' () s') := Threshold.Witness.leaves_map _ _ (Threshold.Witness.leaves_all _ fun _ => rfl)
  have later (t) : operate₅ (π := π) i test 1 (.session kid x') (t, s.2.2.2) = (fun r => (r.1.1, t, update s.2.2.2 kid (some (later₇ r.2)))) <$>
      ((scheme₇ D).step i 0 x' () s').via fun | .inl y => ora₅ (.inl y) | .inr y => ask₅ (.coins kid y) := by
    refine (show _ = (s.2.2.2 kid).elim (pure (.installed none, t, s.2.2.2)) fun z => (fun r => (r.1.1, t, update s.2.2.2 kid (some r.2))) <$>
      ((scheme₇ D).step i 1 x' () z).via (fun | .inl y => ora₅ (.inl y) | .inr y => ask₅ (.coins kid y)) from rfl).trans ?_
    rw [hs.2, Option.elim_some, step₇_later, via_map, Functor.map_map]
  generalize (scheme₇ D).step i 0 x' () s' = p at notes later
  change Cpl _ (lawWith _ (_ <$> Prog.via _ ((control₅ i True True x _ _).serve _ _)) _) _
  rw [e, serve_seq, op₅, serve_call, show ∀ u, operate₅ (π := π) (D := D) i test 1 .describe u = (·, u) <$> ask₅ .describe from fun _ => rfl, bind_map_left]
  simp only [serve_map, op₅, serve_call, later, via_bind, via_map, via_via, ask₅, via_call, lawWith_map, lawWith_seq, lawWith_call, PMF.map_comp]
  change Cpl _ (PMF.map _ (PMF.bind (PMF.pure _) _)) _
  rw [PMF.pure_bind, PMF.map_comp, lawWith_via]
  refine Cpl.map_left (((cpl_run (Rel := fun z z' => Register.coins z kid = z') (ok := fun _ => True) ?_ p (only_all p)
    (s := { z with fixed := z.fixed ∨ ∃ j ∈ some i, ¬ bad j }) (t := z.coins kid) rfl).right
    (lawWith_leaves notes _)).imp ?_)
  · rintro (o | a) z _ - rfl
    · simp only [ora₅, via_call, onOracles, lawWith_call]; exact Coupled.pure ⟨rfl, rfl⟩
    · simpa only [via_call, lawWith_call, desk, Scheme.link, sample, fixed, PMF.bind_pure] using coins_cpl G bad (some i) a
  · rintro ⟨r, u⟩ ⟨_, z'⟩ ⟨⟨rfl, hz⟩, n⟩
    exact ⟨rfl, n, ⟨hs.1, update_self ..⟩, hz⟩
/-- One step of a session. -/
theorem step_cpl {i x x'} (e : ∀ f : Folder, kid ∈ f.loaded → ∀ r, control₅ i True True x r f =
      op₅ .describe >>= fun _ => (fun o => (.inner o, r, f)) <$> op₅ (.session kid x'))
    (left : x.isLeft = x'.isLeft) (seen : ∀ (w : Log (scheme₅ π D test)) (w' : Log (scheme₇ D)) o, inputs (under kid w) = inputs w' →
      inputs (under kid (w.add (.step i 1 x (.inner o) []))) = inputs (w'.add (.step i 0 x' o [])))
    {c : Config (scheme₅ π D test)} {c'} (m : Mirrors kid c c')
    (allows : (model₅ π D test R₀ Qa Qs Qr).allows c.log i 1 x ↔ (model₇ D Qa Qs Qr).allows c'.log i 0 x') :
    Cpl (fun r r' => (r.1 = none ∧ r'.1 = none ∨ ∃ o, r.1 = some (.inner o, []) ∧ r'.1 = some (o, [])) ∧ Mirrors kid r.2 r'.2)
      (game₅ G (model₅ π D test R₀ Qa Qs Qr) (.step i 1 x) c) (Run.game G.low (model₇ D Qa Qs Qr) (.step i 0 x') c') := by
  have same : (¬ c.log.Corrupt i ∧ (model₅ π D test R₀ Qa Qs Qr).allows c.log i 1 x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i 1 t)) ↔
      ¬ c'.log.Corrupt i ∧ (model₇ D Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t) := by
    simp only [m.corrupt, allows, left, ← not_exists (p := Log.Started _ _ _), m.began]
  by_cases ok : ¬ c'.log.Corrupt i ∧ (model₇ D Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t)
  · have one {O RO τ} {𝒮 : Scheme τ O RO} (g : (x : O) → RO x) (M : Model 𝒮) {i run x} (c : Config 𝒮)
        (ok : ¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) : fixed g (M.answer (.step i run x) c) = 𝒮.coins.bind fun u =>
        (lawWith (fun y z => fixed g (𝒮.link c.log.Corrupt i y z)) (𝒮.step i run x u (c.state i)) c.shared).map fun r =>
          (some r.1.1, ⟨c.log.add (.step i run x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
      rw [Model.answer, if_pos ok]
      refine congrArg _ (funext fun u => (Threshold.Witness.fixed_bind g (Prog.serve _ (𝒮.step i run x u _) _) _).trans ?_)
      rw [Run.fixed_serve]; rfl
    rw [game₅, Run.game, one _ _ _ (same.2 ok), one _ _ _ ok, m.corrupt, ← m.shared]
    refine Cpl.draw _ fun _ _ => Coupled.map ((session_cpl G _ i (m.state i ok.1) (e _ (m.state i ok.1).1) _).imp ?_)
    rintro ⟨⟨_, s⟩, z⟩ ⟨⟨⟨o, _⟩, s'⟩, z'⟩ ⟨rfl, rfl, hs, hz⟩
    refine ⟨.inr ⟨o, rfl, rfl⟩, fun j good => ?_, hz, ?_, seen _ _ _ m.seen, fun j => ?_⟩
    · by_cases e : j = i
      · subst e; simpa only [update_self] using hs
      · simpa only [update_apply, if_neg e] using m.state j fun b => good (List.mem_cons_of_mem _ b)
    · funext j; simpa [Log.Corrupt, Log.add] using congrFun m.corrupt j
    · have := m.began j
      simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
      refine or_congr ?_ this
      rcases x with x | x <;> rcases x' with x' | x' <;> simp at left ⊢
  · simp only [game₅, Run.game, Model.answer, if_neg ok, if_neg (mt same.1 ok)]
    exact Coupled.pure ⟨.inl ⟨rfl, rfl⟩, m⟩
theorem inside_cpl (x c c') (hx : Sent x) (m : Mirrors kid c c') : Cpl (fun r r' => r.1 = r'.1 ∧ Mirrors kid r.2 r'.2)
    (lawWith (game₅ G (model₅ π D test R₀ Qa Qs Qr)) (inside kid x) c) (Run.game G.low (model₇ D Qa Qs Qr) x c') := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨i, a⟩
  · rw [inside, lawWith_call]; exact Coupled.pure ⟨rfl, m⟩
  · obtain ⟨rfl, hx⟩ := hx
    rcases x with x | x
    · obtain ⟨r, rfl⟩ := hx _ rfl
      simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G (c := c) ?_ ?_ ?_ m ?_).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ h _ => by simp only [control₅, h, if_true]; rfl, rfl, fun _ _ _ => id, Iff.rfl,
        by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
    · simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G (c := c) ?_ ?_ (fun _ _ _ e => ?_) m ?_).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ h _ => by simp only [control₅, h, if_true], rfl, by simpa [inputs, under, Log.add] using e, allows_inputs m.seen i 1 0 x,
        by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
  · exact hx.elim
  · simp only [inside, lawWith_call, Model.answer, game₅, Run.game, show c.log.Corrupt = _ from m.corrupt]
    split_ifs
    · simp only [Witness.fixed_map, sample, fixed, PMF.bind_pure, ← m.shared]
      exact Coupled.map ((coins_cpl G _ i a).imp fun r r' e => ⟨congrArg some e.1, m.state, e.2, m.corrupt, m.seen, m.began⟩)
    · exact Coupled.pure ⟨rfl, m⟩
/-- **Each result of the session in the game with a dealt key can come under the loaded key.** -/
theorem inside_mem {p : Prog (Move (scheme₇ D)) Move.Reply α} (hp : Only Sent p) {c c'} (m : Mirrors kid c c') {a c₁}
    (ha : (a, c₁) ∈ (lawWith (Run.game G.low (model₇ D Qa Qs Qr)) p c').support) :
    ∃ c₂, (a, c₂) ∈ (lawWith (game₅ G (model₅ π D test R₀ Qa Qs Qr)) (p.via (inside kid)) c).support := by
  have e := Cpl.map_eq (f := (·.1)) (f' := (·.1)) ((cpl_run (inside_cpl (R₀ := R₀) (Qa := Qa) (Qs := Qs) (Qr := Qr) G) p hp m).imp fun _ _ e => e.1)
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨_, ha, rfl⟩)
  exact ⟨r.2, by rw [lawWith_via, ← show r.1 = a from e]; exact hr⟩

end Glaze.Game.Generated.Signing
