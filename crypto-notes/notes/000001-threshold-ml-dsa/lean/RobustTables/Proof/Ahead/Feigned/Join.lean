import RobustTables.Proof.Ahead.Feigned.Easy

/-! # The simulation is the caller in the first mode, from the steps -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher)
open MoulinCores (coupled_maps Sim)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}

/-- A coupling may use what holds on the support of its left side. -/
theorem coupled_with {α β : Type} {Rel : α → β → Prop} {P : α → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') (e : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  have := c (fun a => if P a then F a else 0) F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
    split_ifs with u; exacts [hF a b ⟨r, u⟩, zero_le]
  exact (mean_mono μ fun a m => by rw [if_pos (e a m)]).trans this
theorem all_match (same : StepSame) (c : Commits) (a : Audits) (l : Locks) (F : X.Fine C C' ε) (x : X.Move) : Matches C C' Q ν key h g x := by
  cases x with
  | ask z => exact matches_ask z
  | keys a => exact matches_keys a
  | name y m n => exact matches_name y m n
  | spoil b => exact matches_spoil b
  | shown y => exact matches_shown y
  | lock j b => exact l p X C C' Q ε ν key τ h F g j b
  | ready j b => exact matches_ready j b
  | pass j b K => exact matches_pass j b K
  | hold j y => exact matches_hold same F j y
  | commit j b => exact c p X C C' Q ε ν key τ h F g j b
  | audit j b => exact (a p X C C' Q ε ν key τ h F g j b).1
  | sums j b s => exact (a p X C C' Q ε ν key τ h F g j b).2.1 s
  | single j b => exact (a p X C C' Q ε ν key τ h F g j b).2.2
  | dismiss j b => exact matches_dismiss j b
  | judge j c => exact matches_judge j c
  | late x => exact matches_late same F x
theorem sim (k : Keeps) (o : Holds) (m : ∀ x, Matches C C' Q ν key h g x) (F : X.Fine C C' ε) :
    Sim (fun s s' => Inv C C' key g s.1.front s.2.1 s.2.2.1 ∧ Tie g s s') (near C C' Q ν key h g) (far C C' Q ν key h g) := by
  rintro (z | x) s s' ⟨i, e⟩
  · obtain ⟨f, U, rfl⟩ := e.shape
    have b (G : X.Grove) (u : After.Left X τ) : far C C' Q ν key h g (.inl z) (G, u) = (h z u.2).map fun r => (r.1, G, u.1, r.2) := by
      simp only [far, under, aheadAt]
      rw [lawWith_map, Pairs.law_lift, lawWith_call]
      simp only [After.left, under, After.midHost]
      rw [lawWith_map, Pairs.law_lift, lawWith_call]
      simp only [After.beside, PMF.map_comp]; rfl
    rw [b, near, Ahead.beside, ev_map, ev_sample]
    exact coupled_maps _ fun r _ => ⟨rfl, i, ⟨rfl, rfl, rfl, rfl, rfl, rfl, e.salt, e.used, e.shown⟩⟩
  · refine (coupled_with (m x s s' i e) (P := fun r => Inv C C' key g r.2.1.front r.2.2.1 r.2.2.2.1 ∧
      Grows C x s.1 s.2.1 s.2.2.1 r.2.1 r.2.2.1 r.2.2.2.1) fun r hr => ⟨o p X C C' Q ε ν key τ h F g x s i r hr, ?_⟩).mono
      (fun r r' c => ⟨c.1.1, c.2.1, c.1.2 c.2.2⟩) le_rfl le_rfl
    exact (ends_ev (k p X C C' Q ε τ h .late key x s F i.base) r hr).2
theorem near_under (x) (s : St X τ) : under (tablesOn ν C g) (Ahead.beside C C' Q h .late key) x (s, ()) =
    (near C C' Q ν key h g x s).map fun r => (r.1, r.2, ()) := by
  rw [near, ev, fixed_via, PMF.map_comp]; rfl
theorem run_cells {α : Type} (A : X.Player α) (t : τ) : spread h true (feignedRun C C' Q ν key A) t =
    (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> A.serve (plain C C' Q ν key h) ({}, ({}, {}, {}), t) := by
  suffices ∀ (s : Far X τ), spread h true (A.serve (runHost C C' Q ν key) (s.1, s.2.1)) s.2.2 =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> A.serve (plain C C' Q ν key h) s from this ({}, ({}, {}, {}), t)
  induction A with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    refine (serve_seq _ (runHost C C' Q ν key x (s.1, s.2.1)) _ _).trans ?_
    show _ = _ <$> (plain C C' Q ν key h x s >>= _)
    rw [plain, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1 (r.1.2.1, r.1.2.2, r.2))

theorem feigned_steps (k : Keeps) (fl : Flat) (ne : Nest) (sa : Salts) (se : Sem) (same : StepSame) (o : Holds) (c : Commits) (a : Audits) (l : Locks) :
    Ahead.Feigned := by
  intro p X C C' Q ε ν key α A test τ h t F
  rw [mean_lawWith_seq, ne, mean_lawWith_map, fl p X ν τ _ h true, run_cells, show ∀ (f : _ → _) (q : Code X _), Ahead.drawn ν (f <$> q) = (Ahead.drawn ν q).map f from
    fun f q => by rw [Ahead.drawn, MoulinCores.Blur.lazy_ro, Ahead.drawn, MoulinCores.Blur.lazy_ro, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl,
    mean_map, ← sa p X C C' Q ε ν key τ h F α A t]
  refine drawn_le ν _ _ _ _ fun g => ?_
  rw [fixed_first, mean_map, mean_caller, Common.fixed_serve, show (fun x s => fixed g (salted C C' Q ν key h x s)) = far C C' Q ν key h g from
    funext₂ (se p X C C' Q ε ν key τ h F g)]
  have e := lawWith_abs (h := near C C' Q ν key h g) (h' := under (tablesOn ν C g) (Ahead.beside C C' Q h .late key)) (fun s => (s, ()))
    (fun x s => (near_under x s).symm) A ({}, {}, {}, t)
  rw [← e, mean_map]
  have start : Inv C C' key g ({} : X.Front) {} {} ∧ Tie g (({}, {}, {}, t) : St X τ) ({}, ({}, {}, {}), t) := by
    have nb : ¬ Busy .fresh := by rintro (u | u | u) <;> cases u
    exact ⟨⟨⟨fun _ _ u => (nb u).elim, fun _ u => (u rfl).elim, fun _ _ u => u.elim nofun nofun, nofun, nofun, nofun⟩, Pairs.sound_first,
      nofun, .inl rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ u => (nb u).elim, nofun, nofun⟩⟩
  refine ((sim k o (all_match same c a l F) F).run A start _ _ (fun _ => mean_ind_le_one _ _) fun r r' u => ?_).trans_eq (by rw [one_mul, add_zero])
  obtain ⟨f, U, w⟩ := u.2.2.shape
  simp only [← u.1, w]; exact le_rfl

end RobustTables.Ahead.Feigned
