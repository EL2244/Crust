import Gyre.Records.Proof.FollowDealTools
import Gyre.Records.Proof.FollowEasy
/-! # The step of dealing -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t : Reshare.State p}

theorem runs_masks {α : Type} {c : Code p π α} (h : Path masks (fun _ _ => True) (fun _ => True) c) {y}
    (run : (y, u) ∈ (lft g (Records.run z (widthOf Γ H E) c) s).support) (st) : (reader g z (widthOf Γ H E) ω gf).Runs c (s.on st) y (u.on st) := by
  unfold Reader.Runs
  rw [← lft_trueRun, Calm.run (h.mono (fun c h => by rcases c with _ | c; trivial; cases c <;> trivial) fun _ h => h),
    lft, run_masks h, fixed_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, run, rfl⟩
/-- The states after a dealing are tied. -/
theorem tied_dealt (inj : Injective enc) {st} (T : TiedAt g z (widthOf Γ H E) ω gf enc s (s.on st) t) {n x v a W M e links coins κ item y}
    (hx : s.state.procs[n]? = some x) (m : Mirrors g ω s t n x a W) (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : Linked z x M links)
    (hκ : κ = fun l => gPriv g (.kappa (keys n l) (x.job, M) x.party l)) (shut : n ∉ s.opened) (mv : Moved g s u)
    (cut : ∀ l, trim (rowsOf (a, M)) (item l) = item l)
    (run : (y, u) ∈ (lft g (Records.run z (widthOf Γ H E) (publish enc x M e links (keys n) coins
      (fun r => x.job.com.at (trim (rowsOf (a, M)) (dealt ω x.job.com n) r) x.party) κ item
      (fun _ => pure (gHash g ((a, M), .inl (x.party, none)))) fun γ => (header (rowsOf (a, M)) (dealt ω x.job.com n) γ).sigma)) s).support) :
    let F : Shadow p π := { u with
      state := { u.state with procs := u.state.procs.set n y.2 }
      items := update u.items n item
      known := update u.known n fun l => if l ∈ p.C ∩ x.job.com.members then
        some fun r => x.job.com.at (trim (rowsOf (a, M)) (dealt ω x.job.com n) r) l else none }
    TiedAt g z (widthOf Γ H E) ω gf enc F (F.on { st with procs := st.procs.set n { y.2 with points := v, mine := (filler x.job.com
      (header (rowsOf (a, M)) (dealt ω x.job.com n) (gHash g ((a, M), .inl (x.party, none)))).sigma x.party) } }) { t with
      procs := t.procs.set n ⟨x.party, a, some M, W, x.halted,
        some (header (rowsOf (a, M)) (dealt ω x.job.com n) (gHash g ((a, M), .inl (x.party, none))))⟩ } := by
  intro F
  obtain ⟨h, ey, hγ, hσ, hw⟩ := leaves_fixed (P := fun r : _ × Shadow p π => _) (lv_serve (publish_shape (enc := enc) ..) _ _) _ run
  dsimp only at ey
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have es : u.state = s.state := mv.state
  have at_n : F.state.procs[n]? = some y.2 := by simp only [F, es, List.getElem?_set_self lt]
  have at_m (k) (c : k ≠ n) : F.state.procs[k]? = s.state.procs[k]? := by simp only [F, es, List.getElem?_set_ne c.symm]
  have later : s.state.Later F.state := later_set hx (y := y.2) (by simp only [F, es])
    (by rw [ey]; exact ⟨rfl, rfl, rfl, fun _ h => h, by simp [h1]⟩) (es ▸ List.prefix_rfl) (es ▸ List.prefix_rfl)
  have me : F.state.dealer (x.job, M) x.party = some (n, y.2) := State.dealer_iff.2 ⟨h2, at_n, by simp [ey], by simp [ey], by simp [ey]⟩
  have run' := runs_masks (ω := ω) (gf := gf) (masks_publish ..) run F.state
  have good : Good (reader g z (widthOf Γ H E) ω gf) enc F.state F := by
    have G₀ : Good (reader g z (widthOf Γ H E) ω gf) enc s.state (s.on F.state) := T.good.carry rfl fun sid i w hw =>
      ⟨⟨_, shadow_dealer.2 ⟨w, hw, rfl⟩, rfl⟩, let ⟨w', a, _, b, _⟩ := later.dealer hw; ⟨_, shadow_dealer.2 ⟨w', a, rfl⟩, b⟩⟩
    have G₁ := (publish_good inj G₀ hx h1 h2 h3 (fun l => hκ ▸ (if_pos ⟨_, shadow_dealer.2 ⟨_, me, rfl⟩, by simp [ey]⟩).symm)
      (fun _ => .pure _) run').1
    rw [← es] at G₁
    exact G₁.carry rfl fun sid i w hw => and_self_iff.2 ⟨_, shadow_dealer.2 ⟨w, hw, rfl⟩, rfl⟩
  have wide : Wider s F := wider_of_later mv.entries later
  obtain ⟨i1, i2, i3, i4⟩ := (T.good.procs n x hx).idle h1
  have rows := rows_eq m.task M
  refine T.update (n := n) mv.entries later mv.listed (fun sid i w hw => ?_) good ?_ (fun k c => ?_) ?_ (fun y' hy' => ?_)
    (fun _ h => h) (fun _ h => .inl h) (by simpa only [F, es] using T.diskW wide)
    (by simpa only [F, es] using T.firstW wide) fun k c => .inl (mv.opened ▸ c)
  · obtain ⟨⟨k, w'⟩, hw', rfl⟩ := shadow_dealer.1 hw
    obtain ⟨d1, d2, d3, d4, d5⟩ := State.dealer_iff.1 hw'
    by_cases c : k = n
    · subst c
      obtain rfl : y.2 = w' := Option.some.inj (at_n.symm.trans d2)
      obtain rfl : (x.job, M) = sid := Prod.ext (by simpa [ey] using d4) (by simpa [ey] using d5)
      obtain rfl : x.party = i := by simpa [ey] using d3
      refine ⟨(T.good.procs k x hx).honest, (a, M), by simp [trSid, wide.task m.task], fun l hl => .inl ?_⟩
      by_contra c; simp [F, c] at hl
    · obtain ⟨b1, b, b2, b3⟩ := T.shows sid i _ (shadow_dealer.2 ⟨(k, w'), State.dealer_iff.2 ⟨d1, at_m k c ▸ d2, d3, d4, d5⟩, rfl⟩)
      exact ⟨b1, b, wide.sid b2, by simp only [F, update_of_ne c, mv.known]; exact b3⟩
  · simp only [F, es]
    exact bare_put T.bare n rfl (by simp only [ey, Proc.fill, Option.elim, hσ])
  · exact ⟨at_m k c, List.getElem?_set_ne c.symm, by simp only [F, update_of_ne c, mv.items], by simp only [F, update_of_ne c, mv.known],
      by simp only [F, mv.opened]; exact id⟩
  · simp only [F, es, List.length_set, T.length]
  · obtain rfl : y.2 = y' := Option.some.inj (at_n.symm.trans hy')
    refine ⟨a, W, ey ▸ wide.task m.task, ?_, fun _ => m.fresh i2, fun M' hM h' hh => ?_, by simp [ey, i2], by simp [ey, i3], by simp [ey, i3],
      fun c => (shut (mv.opened ▸ c)).elim⟩
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 m.proc).1, ey]
      simp only [ownIdeal, Option.map_some, Option.bind_some, hγ, hσ, ← rows]; rfl
    · rw [ey] at hM hh ⊢
      cases hM; cases hh
      simp only [← rows, F, update_self]
      refine ⟨hγ, by rw [hσ, hγ], fun l w c => by simpa [hκ] using hw l w c, fun l w c => ?_, fun l c => by simp [c], trivial, cut⟩
      split at c <;> cases c; rfl
theorem couples_deal (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (n M e a b) :
    Couples g z keys ω gf enc Γ H E s s' t (.deal n M e a b) := by
  unfold Couples
  rw [lft]
  simp only [hostSim, mimic, rgt_get, Move.proc]
  cases hx : s.state.procs[n]? with
  | none =>
    have sv : sieved s (.deal n M e a b) = .deal n M e a b := by simp [sieved, sieve, Move.proc, hx]
    have : lft g (driveSim z ω gf enc Γ H E (.deal n M e a b)) s = .pure ({}, s) := by
      have d : drive enc Γ H E (.deal n M e a b) s.state = pure ({}, s.state) := by unfold drive; simp only [Move.proc, hx]
      unfold driveSim
      rw [lft_get, sv, d]
      simp only [ahead, pure_bind, Bool.false_eq_true, false_and, if_false]; rfl
    simp only [T.none' hx]
    rw [show fixed (ansG g) _ = _ from this]
    exact Coupled.pure (.inr ⟨rfl, T⟩)
  | some x =>
    obtain ⟨v, hx'⟩ := T.proc' hx
    simp only [hx']
    show Coupled _ 1 0 (lft g (dealSim z keys ω enc Γ H E s.state.seeds n x M e a b) s) _
    rw [dealSim, lft_sample, rgt_sample]
    refine coupled_bind (Coupled.refl _) ?_
    rintro coins _ rfl
    rw [rgt_get, T.seeds, lft_bind, rgt_bind]
    have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (run_on (z := z) (wd := widthOf Γ H E)
      (checkList enc s.state.seeds n x M e a b coins) s _ T.same)
      (tri_run _ T.listed T.shows)
    rw [← T.twin] at c
    refine coupled_bind c ?_
    rintro ⟨o, u⟩ _ ⟨rfl, mv, run⟩
    rw [← (calm_admit ..).run (ω := ω) (gf := gf), lft_trueRun] at run
    have T₁ : TiedAt g z (widthOf Γ H E) ω gf enc u (u.on s'.state) t := T.moved mv (T.good.quiet (Quiet.checkList ..) run)
    cases o with
    | none => exact Coupled.pure (.inr ⟨rfl, T₁⟩)
    | some links =>
      obtain ⟨h1, h2, h3⟩ := admit_runs T.good hx run
      obtain ⟨f0, f1, f2, f3⟩ := admit_facts run
      have hu : u.state.procs[n]? = some x := mv.state ▸ hx
      obtain ⟨A, W, m⟩ := T₁.procs n x hu
      have ec : x.job.com = A.com := (trTask_com m.task).symm
      have sid : trSid u (x.job, M) = some (A, M) := by simp [trSid, m.task]
      have bt {D} : Tri g D (batch (x.job, M)).run u fun b w => b = some (A, M) ∧ w = u := (Tri.batch T₁.listed _).imp fun b w h => by
        obtain rfl := h.2.2.2 (by simp [sid]); exact ⟨h.2.2.1.trans sid, rfl⟩
      have bt' {D} : Tri g D (batch (x.job, M)).run (u.on s'.state) fun b w => b = some (A, M) ∧ w = u.on s'.state := by
        unfold Tri; rw [(Blind.batch _ u s'.state T₁.same).1]; exact Path.map bt fun _ h => ⟨h.1, by rw [h.2]⟩
      have id := ideal_deal (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) m.proc ⟨by simp [h1], h2, ec ▸ f0, ec ▸ f1, ec ▸ f2, fun i hi k hk => by
        obtain ⟨y, hy, p1, p2, -⟩ := T.good.signed i _ (f3 i hi k hk)
        obtain ⟨A', W', m'⟩ := T₁.procs k y (mv.state ▸ hy)
        exact ⟨_, m'.proc, p1, Option.some.inj ((p2 ▸ m'.task).symm.trans m.task)⟩⟩
      obtain ⟨d1, d2⟩ := decode (p.C ∩ x.job.com.members) (fun i r => x.job.com.at (trim (rowsOf (A, M)) (dealt ω x.job.com n) r) i)
        (header (rowsOf (A, M)) (dealt ω x.job.com n) (gHash g ((A, M), .inl (x.party, none)))).sigma
      dsimp only at id
      rw [← ec] at id
      rw [lft_bind, lft_det (bt (D := fun _ => True)), PMF.pure_bind, rgt_bind, rgt_det bt', PMF.pure_bind]
      dsimp only
      rw [rgt_bind, rgt_ideal, id, PMF.pure_bind, lft_bind, lft_det (D := fun _ => True) (Tri.idealG _), PMF.pure_bind, rgt_bind,
        rgt_det (Tri.idealG _), PMF.pure_bind, lft_sample, rgt_sample]
      refine coupled_bind (Coupled.refl _) ?_
      rintro w _ rfl
      rw [lft_bind, lft_det (D := fun _ => True) (tri_kappas ..), PMF.pure_bind, rgt_bind, rgt_det (tri_kappas ..), PMF.pure_bind]
      dsimp only
      rw [funext d2, publish_points x v _ _ _ _ _ _ (fun r => x.job.com.at (trim (rowsOf (A, M)) (dealt ω x.job.com n) r) x.party) _ _ _ _
        (fun γ => (header (rowsOf (A, M)) (dealt ω x.job.com n) γ).sigma) _ rfl, run_map, lft_bind, rgt_bind,
        rgt_map, PMF.bind_map]
      refine coupled_bind (couple_blind (run_on _ u _ T₁.same) (tri_run _ T₁.listed T₁.shows)) ?_
      rintro ⟨y, u₂⟩ _ ⟨rfl, mv₂, run₂⟩
      have := tied_dealt (v := v) inj T₁ hu m h1 h2 h3 rfl (fun c => by
        obtain ⟨y, c1, c2⟩ := T₁.shown n c; rw [hu] at c1; cases c1; simp [h1] at c2) mv₂ (fun l => by
          rw [rows_eq m.task]; funext r; simp only [gaps]; split_ifs <;> simp +contextual [trim]) run₂
      refine Coupled.pure (.inr ⟨rfl, ?_⟩)
      convert this using 1
      simp only [Shadow.on]
      congr 2
      funext l; split
      · rw [d1 l ‹_›]
      · rfl
theorem step_deal (inj : Injective enc) : Step g z keys ω gf enc Γ H E (· matches .inl (.deal ..)) := by
  rintro (x | mv) s s' t hP T -
  · cases hP
  cases mv
  case deal => exact couples_deal inj T _ _ _ _ _
  all_goals cases hP
end Gyre.Records
