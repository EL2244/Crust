-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandStep`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandOpen
import MoulinMajority.Adaptive.Static.Proof.Simulation.Moves
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)}
  {F : β × World G × State G × Bool → ℝ≥0∞}

theorem run_due (W : Well w g s ds) {a : OnlineRun G} (ha : a ∈ s.runs) :
    ∃ D, ds[a.own.1]? = some D ∧ (w.crowds ds)[a.own.1]? = some (crowdOf w a.own.1 D) ∧ s.Fine g (crowdOf w a.own.1 D) a := by
  obtain ⟨C, hC, fine⟩ := W.tidy.runs a ha
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 ((crowds_get _).symm.trans hC)
  exact ⟨D, hD, hC, fine⟩
theorem calm_ends (W : Well w g s ds) {C : Crowd G} (hC : C ∈ w.crowds ds) {s₁ : State G} (e : s₁.tags = s.tags) {c p} {a : OnlineRun G}
    (u : C.Under a.transcript) (no : ∀ f k, PartySteps.head g p = .send f k → a.party ∈ f.echo → Shut s C → C.at a.transcript ≠ 1) :
    Calm w ds s (s₁.ends g c a p).2 := by
  rcases ends_tags g s₁ c a p with h | ⟨f, k, hf, he, h⟩
  · exact .inl (h.trans e)
  · refine .inr ⟨_, h.trans (by rw [e]), fun C' hC' sh u' => ?_⟩
    obtain rfl := crowd_unique W.tidy hC' hC u' u
    exact no f k hf he sh
theorem mask_batch (W : Well w g s ds) {a : OnlineRun G} (ha : a ∈ s.runs) {pool} (hp : a.result = some (some pool)) (δ) :
    mask s ds δ a.own.1 = 0 := by
  obtain ⟨D, hD, -, fine⟩ := run_due W ha
  obtain ⟨-, -, -, S, key, K, ht, -⟩ := fine.kept pool hp
  exact if_neg fun x => ((sealed_iff w hD).1 x).plain (by simp [ht])
theorem calm_wave (W : Well w g s ds) (c ts msg) : Calm w ds s (waveOf g s c ts msg).2 := by
  unfold waveOf
  rcases ha : s.runs[c]? with _ | a
  · exact .inl rfl
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact .inl rfl
  · exact .inl rfl
  obtain ⟨D, hD, -, fine⟩ := run_due W (List.mem_of_getElem? ha)
  obtain ⟨-, -, -, S, key, K, ht, -⟩ := fine.kept pool hp
  dsimp only
  split_ifs
  all_goals first
    | exact .inl rfl
    | exact calm_ends W (crowd_mem hD) (by rfl) (a := waveRun a ts msg) (fine.under.1.cons _) fun _ _ _ _ sh => absurd (by simp [ht]) sh.plain
theorem blind_enter {ε : ℕ → Vals} (e : Entry G) (hε : e.transcript.task matches .reshare .. ∨ ε e.runNo = 0) (x : Vals) :
    Blind g ε (e.run s x) e.flow := by
  rcases hε with h | h
  · obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
    cases t with
    | reshare S key ρ =>
      exact ⟨nofun, fun f k hf => by
        obtain rfl : handSent (.reshare S key ρ) j = f := (PartySteps.send.inj hf).1
        exact handSent_lump ..⟩
    | _ => simp at h
  · exact blind_of g _ (by show lump _ _ (ε e.runNo) = 0; rw [h, lump_zero]) _
theorem enter_shift {ε : ℕ → Vals} (e : Entry G) (hε : e.transcript.task matches .reshare .. ∨ ε e.runNo = 0) (wide : Bool → X Vals) :
    fixed g (State.enter (plainHooks wide) { e with out := e.out + bump e.transcript.task e.party (ε e.runNo) } (shiftS ε s)) =
      (fixed g (e.draw (plainHooks wide))).map fun x =>
        (((s.add (e.run s x)).ends g s.runs.length (e.run s x) e.flow).1,
          shiftS ε ((s.add (e.run s x)).ends g s.runs.length (e.run s x) e.flow).2) := by
  rw [enter_eq, fixed_bind]
  refine congrArg (fixed g (e.draw (plainHooks wide))).bind (funext fun x => ?_)
  rw [fixed_settle g wide _ _ (add_get ..)]
  refine congrArg PMF.pure (Eq.trans ?_ (ends_shift g ε _ (blind_enter e hε x)))
  have run : Entry.run { e with out := e.out + bump e.transcript.task e.party (ε e.runNo) } (shiftS ε s) x = shiftRun ε (e.run s x) := by
    simp only [Entry.run, shiftRun, fill_bump hε]
    rw [add_right_comm]; rfl
  have add : (shiftS ε s).add (shiftRun ε (e.run s x)) = shiftS ε (s.add (e.run s x)) := by
    simp only [shiftS, State.add, List.map_append, List.map_cons, List.map_nil]
  rw [run, add, show (shiftS ε s).runs.length = s.runs.length from List.length_map ..]; rfl
variable (hG : G.Ok) (truth : Truth) (kept : Kept') (B : Bounds g F) (good : Good g w s ds) (wide : Bool → X Vals)
include hG truth kept B good
theorem next_le (un : ¬ ∃ C ∈ w.crowds ds, Rooted s C) (c r p) (f : Response G → β) :
    avg (unif (Coins G)) (fun δ => F (f (nextOf g (shiftS (mask s ds δ) s) c r p).1, shiftW (mask s ds δ) w,
      (nextOf g (shiftS (mask s ds δ) s) c r p).2, false)) ≤ pot w s ds := by
  have after : Good g w (nextOf g s c r p).2 ds := ⟨((kept G g hG).2 _ _ _ good.1).2.2.2 (.next c r p) (fun _ => pure 0) _ (by
    rw [fixed_next]; exact (PMF.mem_support_pure_iff ..).2 rfl), good.2⟩
  have calm (h : Calm w ds s (nextOf g s c r p).2) (blind : ∀ δ a P, s.runs[c]? = some a →
      a.take s.tags (fun _ => False) r p = some (.inr P) → Blind g (mask s ds δ) (heard a r) P) :
      avg (unif (Coins G)) (fun δ => F (f (nextOf g (shiftS (mask s ds δ) s) c r p).1, shiftW (mask s ds δ) w,
        (nextOf g (shiftS (mask s ds δ) s) c r p).2, false)) ≤ pot w s ds :=
    le_trans (av_mono _ fun δ _ => le_of_eq (by rw [next_shift g _ _ (blind δ)])) (B.stay h after (f (nextOf g s c r p).1))
  rcases ha : s.runs[c]? with _ | a
  · exact calm (.inl (by simp only [nextOf, ha])) fun _ _ _ h => by rw [ha] at h; cases h
  rcases tk : a.take s.tags (fun _ => False) r p with _ | x | P
  iterate 2
    exact calm (.inl (by simp only [nextOf, ha, tk, Sum.elim_inl])) fun _ _ _ h h' => by
      cases ha.symm.trans h; rw [tk] at h'; cases h'
  obtain ⟨D, hD, hC, fine⟩ := run_due good.1 (List.mem_of_getElem? ha)
  have u : (crowdOf w a.own.1 D).Under (heard a r).transcript := fine.under.1.cons r
  have ends (no : ∀ f k, PartySteps.head g P = .send f k → a.party ∈ f.echo → Shut s (crowdOf w a.own.1 D) →
      (crowdOf w a.own.1 D).at (heard a r).transcript ≠ 1) : Calm w ds s (nextOf g s c r p).2 := by
    simp only [nextOf, ha, tk, Sum.elim_inr]
    exact calm_ends good.1 (crowd_mem hD) (by rfl) u no
  rcases (truth G g s _ hG good.1.tidy a (List.mem_of_getElem? ha) _ hC).1 r p P tk with rfl | ⟨rfl, reach⟩
  · exact calm (ends nofun) fun _ _ _ h h' => by
      cases ha.symm.trans h; cases tk.symm.trans h'; exact blind_fail ..
  by_cases op : Shut s (crowdOf w a.own.1 D) ∧ a.party ∈ (crowdOf w a.own.1 D).t.parties
  · refine opening hG kept B good un ha rfl hD op.1 op.2 u ?_ tk f
    have := op.1.at_le hG good.1.tidy (crowd_mem hD) reach
    have := fine.under.1.at_cons r
    show (crowdOf w a.own.1 D).at ⟨a.transcript.task, r :: a.transcript.past⟩ = 1
    omega
  · refine calm (ends fun f k hf he sh h1 => op ⟨sh, ?_⟩) fun δ _ _ h _ => ?_
    · rwa [echo_of hf, show (crowdOf w a.own.1 D).at ⟨a.transcript.task, r :: a.transcript.past⟩ = 1 from h1, echo_one sh.plain] at he
    · cases ha.symm.trans h
      refine blind_of g _ ?_ _
      show lump a.transcript.task a.party (mask s ds δ a.own.1) = 0
      by_cases old : a.party ∈ a.transcript.task.parties
      · rw [mask, if_neg fun x => op ⟨(sealed_iff w hD).1 x, fine.under.1.t ▸ old⟩, lump_zero]
      · exact if_neg old
theorem after_le (un : ¬ ∃ C ∈ w.crowds ds, Rooted s C) (x : OnlineMove G) (f : x.Reply → β) :
    avg (unif (Coins G)) (fun δ => avg (fixed g (State.answer (plainHooks wide) x (shiftS (mask s ds δ) s))) fun r =>
      F (f r.1, shiftW (mask s ds δ) w, r.2, false)) ≤ pot w s ds := by
  cases x with
  | ora z => exact le_trans (av_mono _ fun δ _ => le_of_eq (avg_pure _ _)) (B.fam (f (g z)) w s ds good)
  | look =>
    refine le_trans (av_mono _ fun δ _ => le_of_eq ((avg_pure _ _).trans ?_)) (B.fam (f (s.tags,
      s.runs.map (·.log.head?.elim .other (·.1.step)), s.stored.map fun y => (y.1, y.2.1))) w s ds good)
    simp only [shiftS, List.map_map, member]; rfl
  | next c r p =>
    exact le_trans (av_mono _ fun δ _ => le_of_eq (by rw [fixed_next, avg_pure])) (next_le hG truth kept B good un c r p f)
  | sign c ts msg =>
    refine le_trans (av_mono _ fun δ _ => le_of_eq ?_) (B.stay (calm_wave good.1 c ts msg)
      ⟨((kept G g hG).2 _ _ _ good.1).2.2.2 (.sign c ts msg) wide _ (by
        rw [fixed_wave]; exact (PMF.mem_support_pure_iff ..).2 rfl), good.2⟩ (f (waveOf g s c ts msg).1))
    rw [fixed_wave, avg_pure, wave_shift g _ _ fun a pool ha hp => mask_batch good.1 (List.mem_of_getElem? ha) hp δ]
omit truth good in
theorem enter_le (enters : Enters) {a κ I} (R : Ready w g s ds a κ I) (len : ds.length ≤ G.maxRuns) (f : Response G → β) :
    avg (unif (Coins G)) (fun δ => avg (fixed g (State.enter (plainHooks wide) ((shiftW (mask s ds δ) w).entryAt I a κ)
      (shiftS (mask s ds δ) s))) fun r => F (f r.1, shiftW (mask s ds δ) w, r.2, false)) ≤ pot w s ds := by
  obtain ⟨no, D, v, hD, hv, he, hl, up, -⟩ := enters G w ds a κ I hG R.well.sane R.well.owes R.run.1 R.run.2.1 R.run.2.2
  have ht : a.transcript.task = D.base.task := (congrArg Transcript.task up :)
  obtain ⟨y, hy, -, ty⟩ := owes_get R.well.owes hD
  obtain rfl : (I, v) = y := Option.some.inj (hv.symm.trans hy)
  have entry (ε : ℕ → Vals) : (shiftW ε w).entryAt I a κ =
      ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party + bump a.transcript.afterCommit.task a.party (ε no)⟩ := by
    obtain ⟨no', D', v', hD', hv', he', -⟩ :=
      enters G (shiftW ε w) ds a κ I hG (sane_shift R.well.sane) (owes_shift R.well.owes) R.run.1 R.run.2.1 R.run.2.2
    have : ((shiftW ε w).entryAt I a κ).runNo = (w.entryAt I a κ).runNo := congrArg (List.idxOf I) (shiftW_rids ε w)
    rw [he, he'] at this
    obtain rfl : no' = no := this
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    rw [shiftW_get, hv] at hv'
    obtain rfl : (v + fun j => bump I.1 j (ε no')) = v' := (Prod.ext_iff.1 (Option.some.inj hv')).2
    rw [he', shiftW_of, show bump a.transcript.afterCommit.task = bump I.1 by funext j e; rw [bump, bump, Transcript.after_t, Task.after_home, ht, ← ty],
      Pi.add_apply, add_assoc]
  obtain ⟨hl', up'⟩ := Transcript.after_step hl up fun h => by have := (owes_pays R.well.owes hD).packed h; omega
  have u : (crowdOf w no D).Under a.transcript.afterCommit := ⟨hl'.ge, up'⟩
  have at0 : (crowdOf w no D).at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le hl'.le
  have well := ((kept G g hG).2 _ _ _ R.well).2.2.1 a κ I wide R
  rw [he] at well
  let e : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩
  refine le_trans (av_mono _ fun δ _ => le_of_eq ((congrArg (avg · _) ((congrArg (fun x => fixed g (State.enter _ x _)) (entry _)).trans
    (enter_shift e ((mask_ok (w := w) δ no _ (by rw [crowds_get, hD]; rfl)).symm.imp (fun sh => u.t ▸ sh.1) id) wide))).trans
    (av_map _ _ _))) ?_
  rw [av_comm]
  refine av_le _ fun x hx => B.stay (calm_ends R.well (crowd_mem hD) (s₁ := s.add (e.run s x)) (a := e.run s x) (c := s.runs.length)
    (p := e.flow) rfl u fun _ _ _ _ _ => at0.trans_ne zero_ne_one) ⟨well _ ?_, len⟩
    (f ((s.add (e.run s x)).ends g s.runs.length (e.run s x) e.flow).1)
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨x, hx, by rw [fixed_settle g wide _ _ (add_get ..)]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinMajority.Adaptive.Hand
