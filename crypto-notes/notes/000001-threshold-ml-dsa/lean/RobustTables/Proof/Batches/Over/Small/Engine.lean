import RobustTables.Proof.Batches.Over.Small.Frame

/-! # The moves that call the batches once: hashes, streams, salts and replies -/
noncomputable section
namespace RobustTables.Batch.Over.Small
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {ε : ℝ}

/-! ## Hashes -/
theorem agree_hash (z) : Agree X N g key c υ ω (.hash z) := by
  rintro ⟨s, ⟨m, u⟩, f⟩ ⟨r, w⟩ R
  have l : left X N g key υ (.hash z) (s, (m, u), f) = .pure (g.hash z, s, (m, u), f) := by
    simp only [left, turn, runL_map]
    erw [runL_ask, eng_hash, PMF.pure_map, PMF.pure_map]
  have e : ahead X N g key true ω (.hash z) (r, w) = .pure (g.hash z, r, w) := by
    simp only [ahead, right, Copy.move]
    erw [runR_engine, engOn, eng_hash, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rw [l, e]
  exact Coupled.pure (.inr ⟨rfl, R⟩)

/-! ## Streams -/
theorem agree_fix (k marks beside) : Agree X N g key c υ ω (.fix k marks beside) := by
  rintro ⟨s, ⟨m, u⟩, f⟩ ⟨r, w⟩ R
  have fx : r.home.fixed = s.fixed := R.copied.fixed
  by_cases h : s.fixed.isSome
  · have l : left X N g key υ (.fix k marks beside) (s, (m, u), f) = .pure ((), s, (m, u), f) := by
      simp only [left, turn, h, if_true, runL_pure, PMF.pure_map]
    have e : ahead X N g key true ω (.fix k marks beside) (r, w) = .pure ((), r, w) := by simp only [ahead, fx, h, if_true]
    rw [l, e]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  have kn : ¬ f.known.isSome := mt R.noted.fixed.2 h
  have kn' : f.known = none := Option.not_isSome_iff_eq_none.1 kn
  have none' (rid B) : f.records rid ≠ some B := fun a => kn (R.sound.request rid B a).1
  have no (rid o) : ¬ Recorded X f rid o := fun ⟨B, _, a, _⟩ => none' rid B a
  have same : r.func = { f with hid := r.func.hid, stand := r.func.stand, made := r.func.made } := R.twin.same
  have ms : r.mem = m ∧ r.sim = u := Prod.ext_iff.1 R.sim
  obtain rfl : υ = fun rid S => roundsOf C' (ω.1 rid S) := funext₂ R.linked.rounds
  simp only [left, turn, ahead, fx, h, Bool.false_eq_true, if_false, if_true, runL_map, engOn, ms.1, ms.2]
  erw [runL_ask, eng_fix, eng_fix]
  simp only [PMF.pure_map]
  refine Coupled.pure (.inr ⟨trivial, ?_⟩)
  exact {
    linked := R.linked
    sim := rfl
    sound := { R.sound with
      salt := fun j q => (kn (R.sound.salt j q).2.1).elim
      request := fun rid B a => (none' rid B a).elim }
    twin := { R.twin with
      same := by rw [same]; rfl
      link := fun rid B a => (none' rid B a).elim }
    copied := { R.copied with fixed := rfl }
    noted := {
      salts := R.noted.salts
      fixed := by simp
      known := fun _ => ⟨k.src, fun P rid => by simp only [knownAt, kn']; rfl⟩
      runs := fun j n rid o q => (no _ _ (R.noted.runs j n rid o q).1).elim
      has := fun j y q => let ⟨_, _, a, _⟩ := R.noted.has j y q; (no _ _ a).elim
      takers := fun b l q => let ⟨_, _, a, _⟩ := R.noted.takers b l q; (no _ _ a).elim }
    stocked := {
      made := R.stocked.made
      recorded := fun rid o q => (no rid o q).elim
      values := fun rid S z q => (h (R.stocked.values rid S z q).1).elim }
    fronts := { R.fronts with named := fun y n q => let ⟨_, _, _, _, _, _, a, _⟩ := R.fronts.named y n q; (no _ _ a).elim }
    desks := { R.desks with } }

/-! ## Salts -/
theorem agree_draw (j) : Agree X N g key c υ ω (.draw j) := by
  rintro ⟨s, ⟨m, u⟩, f⟩ ⟨r, w⟩ R
  have ky : r.key = s.held.desk.book.key := R.copied.key
  have same : r.func = { f with hid := r.func.hid, stand := r.func.stand, made := r.func.made } := R.twin.same
  have kn : r.func.known = f.known := by rw [same]
  have ms : r.mem = m ∧ r.sim = u := Prod.ext_iff.1 R.sim
  simp only [left, turn, ahead, right, Copy.move, ky]
  by_cases h : s.held.desk.book.key = none
  · simp only [h, if_true, runL_pure, runR_pure, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  simp only [h, if_false, runL_map, runR_map]
  erw [runL_ask, runR_engine, engOn, eng_draw, eng_draw]
  simp only [PMF.map_comp]
  by_cases q : j ∉ C ∧ f.known.isSome
  · rw [if_pos q, if_pos (kn ▸ q), PMF.map_comp, PMF.map_comp]
    refine coupled_maps _ fun a _ => .inr ⟨rfl, ?_⟩
    let f₁ : (F.setting C C').Func := { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }
    have S : Sound X f₁ := { R.sound with
      salt := fun l hl => by
        by_cases e : l = j
        · subst e
          refine ⟨q.1, q.2, R.sound.later l _ ?_⟩
          simp [f₁]
        · simp only [f₁, update_of_ne e] at hl ⊢
          exact R.sound.salt l hl
      later := fun l n hn => R.sound.later l n (by
        by_cases e : l = j
        · subst e; simp only [f₁, update_self] at hn; exact Nat.lt_of_succ_lt hn
        · simpa only [f₁, update_of_ne e] using hn) }
    have T : Twin c f₁ { r.func with
        count := update r.func.count j (r.func.count j + 1), salt := update r.func.salt j (some a)
        stood := update r.func.stood j r.func.store } :=
      { R.twin with same := by rw [same] }
    have := rel_frame (m₁ := (m, u)) R S T ⟨rfl, rfl, fun _ a => a, fun _ B a => ⟨B, a, rfl, rfl, fun _ => rfl⟩, fun _ _ _ a => a⟩
      (σ := update s.salts j (s.salts j + 1)) (by rw [show s.salts = f.count from R.noted.salts])
    simp only [comp, show r.home.salts = s.salts from R.copied.salts, ms.1, ms.2]
    exact this
  · rw [if_neg q, if_neg (kn ▸ q), PMF.pure_map, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, R⟩)

/-! ## Replies -/
/-- Uniform leaves for a list of attempts. -/
def leavesFor : List Name → PMF (List (Name × Dig))
  | [] => .pure []
  | a :: l => (unif Dig).bind fun d => (leavesFor l).map ((a, d) :: ·)
theorem law_leaves {Q σ : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ)) (t : σ) (l : List Name) :
    lawWith h (l.mapM fun a => (a, ·) <$> sample (unif Dig)) t = (leavesFor l).map (·, t) := by
  induction l with
  | nil => exact (PMF.pure_map (·, t) []).symm
  | cons a l ih =>
    rw [List.mapM_cons, leavesFor, PMF.map_bind, bind_map_left, lawWith_sample_seq]
    refine congrArg _ (funext fun d => ?_)
    rw [lawWith_seq, ih, PMF.bind_map, PMF.map_comp]
    rfl
theorem quiet_ask (j n) (z : Post E) : Quiet (.inr (z.ask j n)) := by cases z <;> trivial
/-- What the holders do with the answer to a reply. -/
def postL (g : Fns Y E) (s : Home Y) (j : p.Party) (n : ℕ) (a : E.Answer) : PMF ((E.Answer × Option Dig) × Home Y) :=
  match a, s.runs j n with
  | .locked y, some (rid, o) => let b := Y.lot rid o.crew
    if s.front.stage j b = .fresh then (leavesFor (o.leaves Y rid j)).map fun d => ((.locked y, some (g.left.early (.root b j (d.map (·.2))))), { s with
      leaf := update s.leaf j (d.foldl (fun g x => update g x.1 x.2) (s.leaf j)), front := s.front.move j b .locked
      under := update s.under j (update (s.under j) b n) })
    else .pure ((.locked y, none), s)
  | a, _ => .pure ((a, none), s)
theorem left_post (j n z s e) : left X N g key υ (.post j n z) (s, e) =
    (eng X g.hash (.inr (z.ask j n)) e).bind fun a => (postL g s j n a.1).map fun b => (b.1, b.2, a.2) := by
  simp only [left, turn, runL_bind, PMF.map_bind]
  erw [runL_ask]
  refine congrArg _ (funext fun ⟨a, e'⟩ => ?_)
  dsimp only
  unfold postL
  rcases s.runs j n with _ | ⟨rid, o⟩
  · cases a <;> simp only [runL_pure, PMF.pure_map]
  cases a
  case locked y =>
    dsimp only
    split_ifs with q
    · simp only [rooted, if_true, runL_map, runL_bind, runL_party, runL_pure, PMF.pure_map, PMF.pure_bind]
      rw [runL, law_leaves]
      simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun d => ?_)
      erw [fixed_early, PMF.pure_bind]; rfl
    · simp only [runL_pure, PMF.pure_map]
  all_goals simp only [runL_pure, PMF.pure_map]
/-- What the translator does with it. -/
def postR (g : Fns Y E) (s s' : Copy Y E) (j : p.Party) (n : ℕ) (a : E.Answer) : PMF ((E.Answer × Option Dig) × Copy Y E) :=
  match a, s.home.runs j n with
  | .locked y, some (rid, o) => let b := Y.lot rid o.crew
    if s.home.front.stage j b = .fresh then (leavesFor (o.leaves Y rid j)).map fun d => ((.locked y, some (g.own (.root b j (d.map (·.2))))),
      { s' with home := { s.home with
        front := s.home.front.move j b .locked, leaf := update s.home.leaf j (d.foldl (fun g x => update g x.1 x.2) (s.home.leaf j))
        under := update s.home.under j (update (s.home.under j) b n) } })
    else .pure ((.locked y, none), s')
  | a, _ => .pure ((a, none), s')
theorem right_post (j n z r w) : ahead X N g key true ω (.post j n z) (r, w) =
    (eng X g.hash (.inr (z.ask j n)) ((r.mem, r.sim), r.func)).bind fun a =>
      (postR g r { r with mem := a.2.1.1, sim := a.2.1.2, func := a.2.2 } j n a.1).map fun b => (b.1, b.2, w) := by
  simp only [ahead, right, Copy.move, runR_bind, PMF.map_bind]
  erw [runR_engine, engOn, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun ⟨a, e'⟩ => ?_)
  simp only [comp]
  unfold postR
  rcases r.home.runs j n with _ | ⟨rid, o⟩
  · cases a <;> simp only [runR_pure, PMF.pure_map]
  cases a
  case locked y =>
    dsimp only
    split_ifs with q
    · simp only [runR_bind, runR_pure]
      rw [runR, law_leaves]
      simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun d => ?_)
      erw [runR_own, PMF.pure_bind]; rfl
    · simp only [runR_pure, PMF.pure_map]
  all_goals simp only [runR_pure, PMF.pure_map]
theorem agree_post (es : EngineStep) (J : Joined Y E X ε) (sh : Shared g) (j n z) : Agree X N g key c υ ω (.post j n z) := by
  rintro ⟨s, m, f⟩ ⟨r, w⟩ R
  rw [left_post, right_post, show (r.mem, r.sim) = m from R.sim]
  refine coupled_seq (es p F Y C C' E X N ε J g.hash c _ m f r.func (quiet_ask j n z) R.sound R.twin) ?_
  rintro ⟨a, m₁, f₁⟩ ⟨a', m₁', f₁'⟩ (d | ⟨e₁, e₂, S, T, G⟩)
  · refine of_left _ fun x hx _ => .inl ?_
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact d
  dsimp only at e₁ e₂ S T G ⊢
  subst e₁ e₂
  have R₁ := rel_grows (m₁ := m₁) R S T G
  refine Coupled.map ?_
  unfold postL postR
  rw [show r.home.runs = s.runs from R.copied.runs, show r.home.front.stage = s.front.stage from R.copied.stage,
    show r.home.leaf = s.leaf from R.copied.leaf, show r.home.under = s.under from R.copied.under]
  split
  · dsimp only
    split_ifs with q
    · exact coupled_maps _ fun d _ => .inr ⟨by rw [sh.root], rel_lock R₁ q _ _⟩
    · exact Coupled.pure (.inr ⟨rfl, R₁⟩)
  · exact Coupled.pure (.inr ⟨rfl, R₁⟩)

end RobustTables.Batch.Over.Small
