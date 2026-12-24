import Ml87.Glaze.Game.Proof.Untested.RelayMoves
-- A copy of `Glaze.Game.Proof.Untested.Relay` at the constants of ML-DSA-87.
/-! # The network in the game is a run with no log and no caps -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {κ : Duties} (P : Probe Γ) {Qa Qs : ℕ}
namespace Relay

/-- Each step in the log is the approval, or an input for a listed pool of one block. -/
def Logged (w : Log (κ.scheme Γ)) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events →
  (∃ r, x = .inl (.sign r)) ∨ ∃ y, x = .inr y ∧ inPool y ∈ P.ids ∧ OneBlock y
structure Tied (pub : Public × Pair) (st : Party Γ.ρ → State Γ) (c : Config (κ.scheme Γ)) (w : Site Γ) : Prop where
  state : w.1 = c.state P.i
  shared : w.2 = c.shared
  others : ∀ l, l ≠ P.i → c.state l = st l
  corrupt : c.log.Corrupt = (· ∈ P.C)
  pub : c.log.pub = pub
  logged : Logged P c.log
def Listed (x : Move (κ.scheme Γ)) : Prop := (∃ y, x = .oracle y) ∨ ∃ id ∈ P.ids, Names P id x
variable {P}
theorem allowed (fits : P.Fits Qa Qs) {w : Log (κ.scheme Γ)} (h : Logged P w) (i) {y : In Γ} (m : inPool y ∈ P.ids) (one : OneBlock y) :
    (κ.model Γ Qa Qs).allows w i 0 (.inr y) := by
  obtain ⟨-, -, -, -, nodup, qa, qs, -⟩ := fits
  cases y <;> try trivial
  · obtain rfl : _ = 1 := one
    refine le_trans (sum_le_sum_of_subset (t := P.ids.toFinset.image (·, 1))
      (insert_subset (mem_image_of_mem _ (List.mem_toFinset.2 m)) fun p hp => ?_)) ?_
    · obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      rcases e' with ⟨j, run, x, o, n⟩ | j
      · dsimp only at hp
        split at hp <;> cases hp
        rename_i e; cases e
        obtain ⟨_, e⟩ | ⟨_, e, m, one⟩ := h _ _ _ _ _ he' <;> cases e
        obtain rfl : _ = 1 := one
        exact mem_image_of_mem _ (List.mem_toFinset.2 m)
      · cases hp
    · rw [sum_image fun _ _ _ _ e => (Prod.ext_iff.1 e).1]
      simpa [List.toFinset_card_of_nodup nodup] using qa
  · obtain rfl : _ = 0 := one
    refine le_trans (card_le_card (t := P.ids.toFinset.image (·, 0))
      (insert_subset (mem_image_of_mem _ (List.mem_toFinset.2 m)) fun p hp => ?_)) (card_image_le.trans ((List.toFinset_card_le _).trans qs))
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rcases e' with ⟨j, run, x, o, n⟩ | j
    · dsimp only at hp
      split at hp <;> cases hp
      rename_i e; cases e
      obtain ⟨_, e⟩ | ⟨_, e, m, one⟩ := h _ _ _ _ _ he' <;> cases e
      obtain rfl : _ = 0 := one
      exact mem_image_of_mem _ (List.mem_toFinset.2 m)
    · cases hp
variable (g : Table Γ) {pub : Public × Pair} {st : Party Γ.ρ → State Γ}
theorem step_cpl {x c w} (h : Tied P pub st c w) (ok : (κ.model Γ Qa Qs).allows c.log P.i 0 x ∧ (x.isLeft → ∀ t, ¬ c.log.Started P.i 0 t))
    (hx : (∃ r, x = .inl (.sign r)) ∨ ∃ y, x = .inr y ∧ inPool y ∈ P.ids ∧ OneBlock y) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied P pub st r.2 r'.2) (Run.game g (κ.model Γ Qa Qs) (.step P.i 0 x) c) (solo κ P g (.step P.i 0 x) w) := by
  rw [game_step g _ c ⟨by rw [h.corrupt]; exact notMem_erase _ _, ok⟩, h.corrupt, ← h.state, ← h.shared, solo, turn]
  erw [PMF.pure_bind]
  rw [show desk (𝒮 := κ.scheme Γ) g (· ∈ P.C) P.i = asks g (· ∈ P.C) P.i from funext fun y => by cases y <;> rfl]
  refine Coupled.map ((Cpl.self _).imp ?_)
  rintro r _ ⟨rfl, -⟩
  refine ⟨rfl, by simp, rfl, fun l ne => (update_of_ne ne ..).trans (h.others l ne), ?_, h.pub, fun j run y o n m => ?_⟩
  · rw [← h.corrupt]; funext j; simp [Log.Corrupt, Log.add]
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact hx
    · exact h.logged _ _ _ _ _ m
theorem move_cpl (fits : P.Fits Qa Qs) (x c w) (hx : Listed P x) (h : Tied P pub st c w) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied P pub st r.2 r'.2) (Run.game g (κ.model Γ Qa Qs) x c) (solo κ P g x w) := by
  cases x with
  | oracle y =>
    simp only [Run.game, Model.answer, fixed_map, call, fixed, PMF.pure_map, solo]
    exact Coupled.pure ⟨rfl, h⟩
  | corrupt j => obtain ⟨_, e⟩ | ⟨_, -, e⟩ := hx; exacts [(nomatch e), e.elim]
  | ideal l y =>
    obtain ⟨_, e⟩ | ⟨_, -, e, -⟩ := hx; · cases e
    rw [Run.game, Model.answer, if_pos (by rw [h.corrupt]; exact e), fixed_map, solo, h.shared]
    refine Coupled.map ((Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, -⟩
    exact ⟨rfl, h.state, rfl, h.others, h.corrupt, h.pub, h.logged⟩
  | step i run y =>
    obtain ⟨_, e⟩ | ⟨_, m, rfl, rfl, y, rfl, rfl, one⟩ := hx; · cases e
    exact step_cpl g h ⟨allowed fits h.logged _ m one, nofun⟩ (.inr ⟨y, rfl, m, one⟩)
theorem protects (fits : P.Fits Qa Qs) (row : Γ.ρ ∈ rows) {c w} (h : Tied P pub st c w) :
    (κ.model Γ Qa Qs).Protects c.log false (holding c.log.pub.1) := by
  refine ⟨.inl rfl, fun _ r => ?_⟩
  cases r with
  | first =>
    have : #P.C = Γ.ρ.T - 1 := by rw [Probe.C, card_erase_of_mem fits.2.2.1, fits.1, fits.2.2.2.2.2.2.2.1]
    have t := (rows_sizes _ row).1
    have e : ({l ∈ (holding c.log.pub.1).com.parties | ¬ (κ.model Γ Qa Qs).Honest c.log (holding c.log.pub.1) l} : Finset _) = P.C := by
      ext l
      simp [Model.Honest, Log.Party, holding, h.corrupt, Duties.model, Model.static]
    unfold Model.Fit
    rw [e]
    exact ⟨show #P.C < Γ.ρ.T by omega, this.le⟩
  | next _ a =>
    obtain ⟨_, _, _, _, _, _, _, _, m⟩ := a
    obtain ⟨_, e⟩ | ⟨_, e, -⟩ := h.logged _ _ _ _ _ m <;> cases e
theorem fixed_plainWith (f : PoolDraw Γ) : fixed g (plainWith P f) = (Common.unif (Rho × Mat)).bind fun a =>
    (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (fixed g (P.ids.filterMapM (m := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)) fun _ =>
      f (a, image a.2 d.secret) d (muAt g.H (Public.pk (a, image a.2 d.secret)) P.M))).map ((a, image a.2 d.secret), d.heldBy, ·) := by
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  refine (fixed_bind g (digest ..) _).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, fixed_bind]
  rfl
theorem played (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs) {pool : PoolCode κ Γ} {f : PoolDraw Γ}
    (only : ∀ pub st mu id, Only (Names P id) (pool pub st mu id).run) (gives : Gives κ P pool f) : Played κ P Qa Qs pool f := by
  intro g
  rw [Model.play, fixed_bind, fixed_plainWith]
  change Cpl _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine Cpl.draw _ fun a _ => Cpl.draw _ fun d _ => Cpl.draw_left _ fun K _ => ?_
  generalize (a, image a.2 d.secret) = k
  rw [fixed_serve]
  change Cpl _ (lawWith (Run.game g _) _ _) _
  have start : Tied (κ := κ) P (k, d.estimate ∅) (dealt k d K) ⟨⟨(k, d.estimate ∅), P.C.toList.map .corrupt⟩, dealt k d K, fun _ => none⟩
      (dealt k d K P.i, fun _ => none) :=
    ⟨rfl, rfl, fun _ _ => rfl, funext fun i => by simp [Log.Corrupt], rfl, fun i run x o n m => by simp at m⟩
  rw [Probe.network, lawWith_call_seq]
  have first := step_cpl (Qa := Qa) (Qs := Qs) g (x := .inl (.sign ⟨holding k, P.S, P.M, ()⟩)) start
    ⟨trivial, fun _ t ⟨o, n, m⟩ => by simp at m⟩ (.inl ⟨_, rfl⟩)
  have sign : ∀ r ∈ (solo κ P g (.step P.i 0 (.inl (.sign ⟨holding k, P.S, P.M, ()⟩))) (dealt k d K P.i, fun _ => none)).support,
      Ready P k d K P.ids r.2 := by
    intro r hr
    simp only [solo, Duties.control, control, dealt, if_true, Pg.serve_pure, map_pure, lawWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨⟨rfl, by simp [job], rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  refine Cpl.skip (Rel := fun r _ => ∃ w, Tied P (k, d.estimate ∅) (dealt k d K) r.2 w ∧ Ready P k d K P.ids w)
    (((first.right sign).trans (Cpl.of_left (Rel := fun _ _ => True) (q := .pure ()) fun _ _ _ => trivial)).imp
      fun _ _ ⟨_, e, _⟩ => ⟨_, e.1.2, e.2⟩) ?_
  rintro ⟨_, c⟩ ⟨w, tie, ready⟩
  have hash (x : Bytes) : lawWith (Run.game g (κ.model Γ Qa Qs)) (call (Move.oracle (.inl x))) c = .pure (g.H x, c) := by
    simp only [lawWith_call, Run.game, Model.answer, fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
  rw [lawWith_seq]
  erw [(reads_still (Run.game g (κ.model Γ Qa Qs)) c).digest hash, PMF.pure_bind]
  have all (cap : Captured (κ.scheme Γ)) (held : ∀ l ∈ P.C, cap l = some (dealt k d K l)) := (cpl_run (move_cpl g fits) _ (only_pools fun id m =>
    only_mono (fun x e => .inr ⟨id, m, e⟩) (only _ cap (muAt g.H (Public.pk k) P.M) id)) tie).trans
    (pools_cpl g (only (k, d.estimate ∅) cap (muAt g.H (Public.pk k) P.M)) (f := f k d (muAt g.H (Public.pk k) P.M))
      (fun id w => gives g k d K cap id w held) fits.2.2.2.2.1 ready)
  refine Cpl.map_right ?_
  dsimp only
  refine Cpl.imp (all _ fun l hl => by simp only [hl, if_true]) ?_
  rintro r l ⟨r', ⟨e, tie⟩, rfl, key⟩
  refine ⟨?_, protects fits row tie⟩
  rw [tie.pub, e]
  refine congrArg (k, ·, r'.1) (funext fun l => ?_)
  by_cases i : l = P.i
  · rw [i, ← tie.state, key]
  · rw [tie.others l i]; rfl
end Relay

theorem relays : Relays := fun _ _ _ _ _ row fits =>
  ⟨fun _ => Relay.played row fits fun _ _ _ _ => Relay.only_ask .., fun _ _ => Relay.played row fits fun _ _ _ _ => Relay.only_askTwice ..⟩

end Glaze.Game.Untested.Proof
