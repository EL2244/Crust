import MoulinMajority.Sealed.Adaptive.Late.Proof.Base
import MoulinMajority.Adaptive.Proof.HeldBase
import MoulinMajority.Adaptive.Static.Proof.TopEngineAll
/-! # The outputs of a session may be drawn again, in the game with late names -/
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Later
open MoulinMajority.Check (val_mix Post.Splits Post.among Post.posterior_core Post.among_congr)
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {V α : Type} {ρ : Task G → Plan} {U : Above G} {w : World G} {x : Move G} {k : ℕ}

/-! ## Facts that do not see the names -/
theorem renames_locked {a b : PrepRun G} (r : Renames a b) : b.Locked ↔ a.Locked := by
  have one {a b : PrepRun G} (e : b.log.map (·.1) = a.log.map (·.1)) : b.Locked → a.Locked := fun ⟨y, m, h⟩ => by
    obtain ⟨y', m', e'⟩ := List.mem_map.1 (show y.1 ∈ a.log.map (·.1) by rw [← e]; exact List.mem_map.2 ⟨y, m, rfl⟩)
    exact ⟨y', m', by rw [show y'.1 = y.1 from e']; exact h⟩
  exact ⟨one r.steps, one r.steps.symm⟩
theorem dead_named : (w.late ρ x).Dead k ↔ w.Dead k := by
  have one {a b : PrepRun G} (r : Renames a b) : ((w.late ρ x).index b.transcript = some k ∧ (b.wait.isNone ∧ ¬ b.Locked ∨
      b.transcript.task.receivers = ∅ ∧ ∃ j ∈ b.transcript.task.parties \ G.corrupt, j ≠ b.party ∧ b.own.1.named j ≠ none)) ↔
      (w.index a.transcript = some k ∧ (a.wait.isNone ∧ ¬ a.Locked ∨
      a.transcript.task.receivers = ∅ ∧ ∃ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party ∧ a.own.1.named j ≠ none)) := by
    rw [late_index, r.transcript, r.wait, renames_locked r, r.party]
    exact and_congr_right' (or_congr_right (and_congr_right' (exists_congr fun j => and_congr_right fun hj => by
      rw [r.honest j (mem_sdiff.1 hj).2])))
  exact ⟨fun ⟨b, m, h⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', (one r).1 h⟩,
    fun ⟨a, m, h⟩ => let ⟨b, m', r⟩ := late_mem m; ⟨b, m', (one r).2 h⟩⟩
theorem passedAt_named : (w.late ρ x).PassedAt k ↔ w.PassedAt k := by simp only [World.PassedAt, late_tables, late_committed]
theorem drewAt_named {j : Party G} : (w.late ρ x).DrewAt k j ↔ w.DrewAt k j := by
  have one {a b : PrepRun G} (r : Renames a b) : (b.party = j ∧ (w.late ρ x).Drew k b) ↔ (a.party = j ∧ w.Drew k a) := by
    simp only [World.Drew, r.party, r.transcript, late_index]
  exact ⟨fun ⟨b, m, h⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', (one r).1 h⟩,
    fun ⟨a, m, h⟩ => let ⟨b, m', r⟩ := late_mem m; ⟨b, m', (one r).2 h⟩⟩
theorem holds_named {d : Transcript G} {j : Party G} {b : PrepRun G} (e : w.peerRun d j = some b) (two : 2 ≤ b.transcript.past.length) :
    (w.late ρ x).holds d j = w.holds d j := by
  have := late_peer (ρ := ρ) (x := x) (w := w) d j
  rw [e] at this
  rcases e' : (w.late ρ x).peerRun d j with _ | b'
  · rw [e'] at this; cases this
  rw [e'] at this
  cases this with
  | some r => rw [holds_mate e, holds_mate e', r.eq_of (.inl (by omega)), own_late]
theorem turn_named (I v ω) : (turn k I v ω w).late ρ x = turn k I v ω (w.late ρ x) := by
  have e : turn k I v ω w = { w.put k ω with tables := (w.put k ω).tables, committed := reset w.committed I v } := rfl
  rw [e, late_with, late_put, turn, late_committed]
  cases x <;> rfl
theorem past_late {a : PrepRun G} {κ I v v' ω'} (hG : G.Ok) (hρ : Fitting ρ) (kept : a.result = some κ) (h : Past ρ a k κ I v v' ω' w) :
    Past ρ a k κ I v v' ω' (w.late ρ x) := by
  obtain ⟨c, hc, f⟩ := fine_of_mem h.sane.toTidy h.mem
  obtain ⟨b, hb, r⟩ := late_some (ρ := ρ) (x := x) hc
  cases r.eq_of (.inr (.inl (idle_of_kept f (by simp [kept]))))
  refine ⟨late_sane h.sane, List.mem_of_getElem? hb, (late_index _).trans h.index, by rw [late_committed]; exact h.look, fun j hj => ?_⟩
  obtain ⟨b, m⟩ := mate_of_passed passed hG hρ h.sane h.mem kept (a.transcript.task.enters_subset hj)
  have e : (w.put k ω').peerRun a.transcript j = some (w.putRun k ω' b) := by rw [put_mate, m.mate]; rfl
  rw [holds_named m.mate m.settled.two, ← late_put, holds_named e (by rw [putRun_dg]; exact m.settled.two)]
  exact h.kin j hj

/-! ## Draws ahead -/
theorem draws_worth {ν : PMF V} {M : World G → Prop} {μ : Mode G (Laws U)} {μ' : V → Mode G (Laws U)} (L : DrawsLate ρ ν M μ μ')
    (blind : ∀ (w : World G) x, M (w.late ρ x) ↔ M w) (hG : G.Ok) (hρ : Fitting ρ) (pay : Pay U α) (A) (s : U.σ) :
    worthLate ρ μ pay A s = avg ν fun v => worthLate ρ (μ' v) pay A s := by
  have mix (x) (z : World G × U.σ) (e : z.1.Sane ρ) :
      Mix ν (fun r => ¬ M z.1 ∧ M r.2.1) (stepLate ρ μ x z) fun v => stepLate ρ (μ' v) x z :=
    (L.mix x _ z.2 (late_sane e)).map _ fun _ h => ⟨fun m => h.1 ((blind _ _).2 m), h.2⟩
  exact val_mix ν _ (·.1.Sane ρ) (M ·.1) (fun x z e r hr => (keepsLate hG hρ μ x z e r hr).1) (fun v x z e r hr => (keepsLate hG hρ (μ' v) x z e r hr).1)
    (fun x z e m r hr => L.stay _ _ _ (late_sane e) (keepsLate hG hρ μ x z e r hr).2 ((blind _ _).2 m))
    (fun v x z e m => (mix x z e).eq (fun _ h => h.1 m) v) (fun x z e _ => (mix x z e).1)
    (fun x z e _ v v' r n => (mix x z e).2 v v' r fun h => n h.2) A _ (keeps G ρ hG hρ).1
theorem earlyLate (hG : G.Ok) (hρ : Fitting ρ) (pay : Pay U α) (A) (s : U.σ) (stop aim n k) :
    worthLate ρ (mode' ρ U stop aim n) pay A s = avg drawLaw fun ω => worthLate ρ ((mode' ρ U stop aim n).given k ω) pay A s := by
  rw [draws_worth (late_table ρ (mode' ρ U stop aim n) (fun _ => rfl) k) (fun _ _ => by rw [late_tables]) hG hρ pay A s, drawLaw_eq, avg_bind]
  refine congrArg _ (funext fun T => ?_)
  have all (D : Finset (Party G)) : worthLate ρ ((mode' ρ U stop aim n).fixT k T) pay A s =
      avg early_dithLaw fun v => worthLate ρ ((mode' ρ U stop aim n).givenOn k T D v) pay A s := by
    induction D using Finset.induction_on with
    | empty => simp only [givenOn_empty]; exact (mean_const _ _).symm
    | insert j D hj ih =>
      refine ih.trans (Eq.trans ?_ (each_redraw seatDith j _))
      exact congrArg _ (funext fun v => draws_worth (late_dith ρ (mode' ρ U stop aim n) (fun _ _ => rfl) k T hj v)
        (fun _ _ => drewAt_named) hG hρ pay A s)
  rw [all univ, Check.Post.avg_map']
  simp only [givenOn_univ]

/-! ## The posterior -/
variable (ρ k) in
def valOnLate (pay : Pay U α) (f : First U) (ω : Draw G) (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) : ℝ≥0∞ :=
  Hop.val (stepLate ρ ((withFirst ρ f).given k ω)) (fun a z => pay a z.2) A z
variable (ρ k) in
/-- The move is answered at w, whose names are already taken. -/
def atPassLate (pay : Pay U α) (f : First U) (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ) : ℝ≥0∞ :=
  ∑' ω, drawLaw ω * if w.Explains ρ k ω then
    avg (step ρ ((withFirst ρ f).given k ω) x (w.put k ω, s)) fun r => valOnLate ρ k pay f ω (g r.1) r.2 else 0
theorem agreeingLate {pay : Pay U α} {f₁ f₂ : First U} (hG : G.Ok) (hρ : Fitting ρ)
    (agree : ∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) (ω) (w : World G) (s A) (e : w.Explains ρ k ω) (hp : w.PassedAt k) :
    valOnLate ρ k pay f₁ ω A (w.put k ω, s) = valOnLate ρ k pay f₂ ω A (w.put k ω, s) := by
  have stay (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ ∧ z.1.PassedAt k) :
      ∀ r ∈ (stepLate ρ ((withFirst ρ f₂).given k ω) x z).support, r.2.1.Sane ρ ∧ r.2.1.PassedAt k := by
    intro r hr
    obtain ⟨sane, mv⟩ := keepsLate hG hρ _ x z hz.1 r hr
    refine ⟨sane, ?_⟩
    have gr := grows_move hG hρ (late_sane hz.1) mv
    obtain ⟨I, hI, hk⟩ := passedAt_named.2 hz.2
    refine ⟨I, ?_, idxOf_suffix gr.tables hk⟩
    exact List.Sublist.subset (List.IsPrefix.sublist (List.IsPrefix.map _ gr.passed)) hI
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ ∧ z.1.PassedAt k) :
      stepLate ρ ((withFirst ρ f₁).given k ω) x z = stepLate ρ ((withFirst ρ f₂).given k ω) x z := by
    have hg : FirstAgrees ((withFirst ρ f₁).given k ω) f₂ (z.1.late ρ x) := by
      intro w' a κ I hb hI hl
      obtain ⟨I₀, hI₀, hk⟩ := (passedAt_named (ρ := ρ) (x := x)).2 hz.2
      refine (agree w' a κ fun t => ?_).symm
      simp only [World.index, hI, Option.bind_some] at t
      have := idxOf_unique t (idxOf_suffix hb.2 hk)
      subst this
      exact lookup_ne_none (hb.1 ▸ hI₀) hl
    unfold stepLate step
    rw [← answer_first hg x]
    rfl
  exact Check.val_agree (fun a z => pay a z.2) (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.PassedAt k)
    (fun x z hz r hr => stay x z hz r hr) (fun x z hz => same x z hz) A (w.put k ω, s)
    ⟨(show (w.put k ω).Sane ρ from e), (passedAt_put k ω).2 hp⟩
theorem posteriorLate {pay : Pay U α} {f₁ f₂ : First U} (hG : G.Ok) (hρ : Fitting ρ) (l₁ : f₁.Local k) (l₂ : f₂.Local k)
    (agree : ∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ)
    (dead : ∀ ω (w : World G) s A, w.Explains ρ k ω → w.Dead k →
      valOnLate ρ k pay f₁ ω A (w.put k ω, s) ≤ valOnLate ρ k pay f₂ ω A (w.put k ω, s))
    (stop : ∀ x g (w : World G) s, AtPass k x w → atPassLate ρ k pay f₁ x g w s ≤ atPassLate ρ k pay f₂ x g w s) (A s) :
    avg drawLaw (fun ω => worthLate ρ ((withFirst ρ f₁).given k ω) pay A s) ≤
      avg drawLaw fun ω => worthLate ρ ((withFirst ρ f₂).given k ω) pay A s := by
  have e (ω : Draw G) : (World.empty : World G).Explains ρ k ω := by
    rw [World.Explains, put_empty]; exact (keeps G ρ hG hρ).1
  have at' (f : First U) (ω x) (z : World G × U.σ) : stepLate ρ ((withFirst ρ f).given k ω) x (z.1.put k ω, z.2) =
      step ρ ((withFirst ρ f).given k ω) x ((z.1.late ρ x).put k ω, z.2) := by rw [stepLate, late_put]
  have := Post.posterior_core (drawLaw (G := G)) (h := fun ω => stepLate ρ ((withFirst ρ f₁).given k ω))
    (h' := fun ω => stepLate ρ ((withFirst ρ f₂).given k ω)) (put := fun ω z => (z.1.put k ω, z.2)) (E := fun z ω => z.1.Explains ρ k ω)
    (fin := fun a (z : World G × U.σ) => pay a z.2) (Dead := fun z => z.1.Dead k ∨ z.1.PassedAt k)
    (Stop := fun x z => AtPass k x (z.1.late ρ x)) (fun ω ω' z => congrArg (·, z.2) (put_put z.1 k ω ω'))
    (fun x z hs hd => ?_)
    (fun ω z A ex hd => hd.elim (dead ω z.1 z.2 A ex) fun hp => (agreeingLate hG hρ agree ω z.1 z.2 A ex hp).le)
    (fun x g z hx _ => ?_) A (.empty, s)
  · simp only [Post.among, e, if_true, put_empty] at this
    exact this
  · by_cases some : ∃ ω₀, z.1.Explains ρ k ω₀
    swap
    · exact ⟨_, step ρ (withFirst ρ f₁) x z, fun _ ζ => ζ, fun ω e => absurd ⟨ω, e⟩ some, fun _ _ ω e => absurd ⟨ω, e⟩ some⟩
    obtain ⟨ω₀, e₀⟩ := some
    have ex := late_explains (x := x) hG e₀
    obtain ⟨Z, pre, post, law, next⟩ := splitting_of keeps G ρ U k f₁ f₂ hG hρ l₁ l₂ agree x (z.1.late ρ x, z.2) hs
      (by rwa [dead_named, passedAt_named])
    refine ⟨Z, pre, post, fun ω e => ?_, fun ζ hζ ω e => ?_⟩
    · exact ⟨(at' f₁ ω x z).trans (law ω ((ex ω).2 e)).1, (at' f₂ ω x z).trans (law ω ((ex ω).2 e)).2⟩
    · obtain ⟨h1, h2, h3⟩ := next ζ hζ ω ((ex ω).2 e)
      exact ⟨h1, h2, h3.imp_right fun h ω' => (h ω').trans (and_congr_left' (ex ω'))⟩
  · by_cases some : ∃ ω₀, z.1.Explains ρ k ω₀
    swap
    · exact le_of_eq (tsum_congr fun ω => by rw [if_neg fun e => some ⟨ω, e⟩, if_neg fun e => some ⟨ω, e⟩])
    obtain ⟨ω₀, e₀⟩ := some
    have ex := late_explains (x := x) hG e₀
    have one (f : First U) : Post.among drawLaw (z.1.Explains ρ k ·) (fun ω => avg (stepLate ρ ((withFirst ρ f).given k ω) x (z.1.put k ω, z.2))
        fun r => val (stepLate ρ ((withFirst ρ f).given k ω)) (fun a z => pay a z.2) (g r.1) r.2) = atPassLate ρ k pay f x g (z.1.late ρ x) z.2 :=
      Post.among_congr (fun ω => (ex ω).symm) fun ω _ => by rw [at']; rfl
    exact (one f₁).trans_le ((stop x g _ z.2 hx).trans_eq (one f₂).symm)

/-! ## After the pass -/
def AftersLate : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (pay : Pay U α) k,
  G.Ok → Fitting ρ → U.Ok pay →
  (∀ (w : World G) s A ω, w.Sane ρ → w.Dead k →
    valOnLate ρ k pay (firstOf ρ U k) ω A (w, s) = valOnLate ρ k pay (firstOf ρ U (k + 1)) ω A (w, s)) ∧
  (∀ (w : World G) s A ω n, U.Lost s → valOnLate ρ k pay (firstOf ρ U n) ω A (w, s) = 0) ∧
  ∀ (w : World G) s A ω ω' a κ I v v' n n', a ∈ w.runs → w.index a.transcript = some k → a.result = some κ → a.transcript.sid = some I →
    w.committed.lookup I = none → (w.add I v).Explains ρ k ω → n ∈ ({k, k + 1} : Set ℕ) → n' ∈ ({k, k + 1} : Set ℕ) →
    (∀ j ∈ a.transcript.task.enters, Kin a.transcript.task j (carried a.transcript.task κ j ((w.put k ω).holds a.transcript j) (v j))
      (carried a.transcript.task κ j ((w.put k ω').holds a.transcript j) (v' j))) →
    valOnLate ρ k pay (firstOf ρ U n) ω A ((w.put k ω).add I v, s) = valOnLate ρ k pay (firstOf ρ U n') ω' A ((w.put k ω').add I v', s)
theorem valOn_lostLate {pay : Pay U α} (hU : U.Ok pay) {n ω} (A : Prog (Move G) Move.Reply α) :
    ∀ (w : World G) s, U.Lost s → valOnLate ρ k pay (firstOf ρ U n) ω A (w, s) = 0 := by
  unfold valOnLate
  induction A with
  | ret a => exact fun w s h => (val_ret ..).trans (hU.lost.2.1 a s h)
  | draw q f ih => exact fun w s h => by rw [val_draw]; simp [ih _ w s h, avg]
  | ask x f ih =>
    intro w s h; rw [val_ask]
    refine le_antisymm ((avg_le_avg fun r hr => ?_).trans (avg_const _ 0).le) zero_le
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (ih _ _ _ (answer_sinks hU x _ s h y hy)).le
theorem aftersLate : AftersLate := by
  intro G α ρ U pay k hG hρ hU
  refine ⟨fun w s A ω h dead => ?_, fun w s A ω n h => valOn_lostLate hU A w s h,
    fun w s A ω ω' a κ I v v' n n' ha index kept rid new explains hn hn' kin => ?_⟩
  · refine Eq.symm (val_map id (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Dead k) (fun _ _ => rfl) (fun x z e y hy => ?_)
      (fun x z e => ?_) A (w, s) ⟨h, dead⟩)
    · obtain ⟨sane, mv⟩ := keepsLate hG hρ _ x z e.1 y hy
      exact ⟨sane, dead_grow (grows_move hG hρ (late_sane e.1) mv) (dead_named.2 e.2)⟩
    · simp only [stepLate, step, id]
      rw [answer_same (late_sane e.1).toTidy (firstOf_agree (.inr rfl) (.inl rfl)) ω x
        (not_atPass keeps passed hG hρ (late_sane e.1) (dead_named.2 e.2) x)]
      exact (PMF.map_id _).symm
  · have start : turn k I v' ω' ((w.put k ω).add I v) = (w.put k ω').add I v' := by
      have e := reset_append (I := I) (J := I) (v := v') w.committed v
      rw [if_pos rfl, reset_none new] at e
      have e' := put_put (w.add I v) k ω ω'
      have e'' := congrArg₂ (fun (z : World G) l => World.mk z.runs z.tags z.tables l) e' e
      exact e''
    rw [← start]
    have kept' : (w.putRun k ω a).result = some κ := by simpa using kept
    have rid' : (w.putRun k ω a).transcript.sid = some I := by simpa using rid
    refine Eq.symm (val_map (fun z : World G × U.σ => (turn k I v' ω' z.1, z.2))
      (fun z => Past ρ (w.putRun k ω a) k κ I v v' ω' z.1) (fun _ _ => rfl) (fun x z e y hy => ?_) (fun x z e => ?_) A
      ((w.put k ω).add I v, s) ⟨explains, ?_, ?_, ?_, ?_⟩)
    · obtain ⟨sane, mv⟩ := keepsLate hG hρ _ x z e.sane y hy
      exact (past_late hG hρ kept' e).grow passed hG hρ kept' sane (grows_move hG hρ (late_sane e.sane) mv)
    · simp only [stepLate, step]
      rw [turn_named, answer_turn passed hG hρ kept' rid' hU hn hn' (past_late hG hρ kept' e) x, StateT.run_map, PMF.map_comp,
        PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · exact put_runs w k ω ▸ List.mem_map_of_mem ha
    · rw [putRun_dg]; exact (put_index w k ω _).trans index
    · show (w.committed ++ [(I, v)]).lookup I = some v
      rw [List.lookup_append, new]; simp
    · have e : ((w.put k ω).add I v).put k ω' = (w.add I v).put k ω' := put_put (w.add I v) k ω ω'
      rw [putRun_dg, e]; exact kin
theorem pass_leLate (swaps : ∀ X : Scene G, X.Ended ∨ X.Packed → X.Swaps) (bridges : Bridges) (afters : AftersLate) (pay : Pay U α) (hG : G.Ok)
    (hρ : Fitting ρ) (hU : U.Ok pay) (k : ℕ) (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ)
    (h : AtPass k x w) : atPassLate ρ k pay (firstOf ρ U k) x g w s ≤ atPassLate ρ k pay (firstOf ρ U (k + 1)) x g w s := by
  obtain ⟨c, r, p, rfl⟩ : ∃ c r p, x = .reply c r p := let ⟨c, r, p, _, _, e, _⟩ := h; ⟨c, r, p, e⟩
  by_cases some : ∃ ω, w.Explains ρ k ω
  swap
  · exact le_of_eq (tsum_congr fun ω => by rw [if_neg fun e => some ⟨ω, e⟩, if_neg fun e => some ⟨ω, e⟩])
  obtain ⟨w₁, a, I, X, no, of, run, index, kept, dg, rid, new, seat, ended, same, all⟩ := bridges G ρ w k c r p hG hρ h some
  obtain ⟨-, lost, passed⟩ := afters G α ρ U pay k hG hρ hU
  obtain ⟨ω₀, h₀⟩ := some
  let e (o : OutputShares) : Entry G := ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, o⟩
  let Φ (o : Party G → OutputShares) : ℝ≥0∞ := avg (U.enter (e (o a.party)) s) fun z =>
    valOnLate ρ k pay (firstOf ρ U k) ω₀ (g z.1) ((w₁.put k ω₀).add I (fun j => o j - X.takes ω₀ 0 j), z.2)
  have back (o : Party G → OutputShares) (j) : X.takes ω₀ (fun j => o j - X.takes ω₀ 0 j) j = o j := by
    simp only [Scene.takes, carried, Pi.zero_apply]; abel
  have after (ω ω' v v' n n' A s') (hω : w.Explains ρ k ω) (hω' : w.Explains ρ k ω') (hn : n ∈ ({k, k + 1} : Set ℕ))
      (hn' : n' ∈ ({k, k + 1} : Set ℕ)) (kin : ∀ j ∈ X.d.task.enters, Kin X.d.task j (X.takes ω v j) (X.takes ω' v' j)) :
      valOnLate ρ k pay (firstOf ρ U n) ω A ((w₁.put k ω).add I v, s') =
        valOnLate ρ k pay (firstOf ρ U n') ω' A ((w₁.put k ω').add I v', s') :=
    passed w₁ s' A ω ω' a X.κ I v v' n n' run index kept (dg ▸ rid) new ((all ω hω).1 v) hn hn' (by
      rw [dg, (all ω hω).2.1, (all ω' hω').2.1]; exact kin)
  have kin (o o' : Party G → OutputShares) (hk : ∀ j ∈ X.d.task.enters, Kin X.d.task j (o j) (o' j)) : Φ o = Φ o' := by
    simp only [Φ]
    rw [show U.enter (e (o a.party)) s = U.enter (e (o' a.party)) s from
      hU.kin (e (o a.party)) _ s ((Later.kin_after ..).2 (hk _ seat))]
    exact congrArg _ (funext fun z => after _ _ _ _ _ _ _ _ h₀ h₀ (.inl rfl) (.inl rfl) fun j hj => by
      rw [back, back]; exact hk j hj)
  have one (n) (hn : n ∈ ({k, k + 1} : Set ℕ)) : atPassLate ρ k pay (firstOf ρ U n) (.reply c r p) g w s =
      ∑' ω, drawLaw ω * if w.Explains ρ k ω ∧ X.Sound ω then
        avg (if k < n then X.anew ω else pure 0) (fun v => Φ (X.takes ω v)) else 0 := by
    refine tsum_congr fun ω => congrArg _ ?_
    by_cases hω : w.Explains ρ k ω
    swap
    · rw [if_neg hω, if_neg fun t => hω t.1]
    rw [if_pos hω, (all ω hω).2.2 U s n, avg_bind₁]
    by_cases hs : X.Sound ω
    · rw [if_pos hs, if_pos (And.intro hω hs), avg_map₀]
      refine congrArg _ (funext fun v => ?_)
      rw [avg_map₀]
      exact congrArg _ (funext fun z => after _ _ _ _ _ _ _ _ hω h₀ hn (.inl rfl) fun j _ => by
        rw [back]; exact Kin.same ..)
    · rw [if_neg hs, if_neg fun t => hs t.2, avg_pure₀, avg_map₀]
      refine le_antisymm ((avg_le_avg fun z hz => ?_).trans (avg_const _ 0).le) zero_le
      exact (lost _ _ _ _ _ (hU.lost.2.2.1 _ _ (hU.lost.1 s) z hz)).le
  rw [one k (.inl rfl), one (k + 1) (.inr rfl)]
  simpa only [lt_irrefl, if_false, avg_pure₀, Nat.lt_succ_self, if_true] using swaps X ended _ Φ same kin
theorem redraw_step (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) (hG : G.Ok) (hρ : Fitting ρ) (hU : U.Ok pay) (k : ℕ) :
    worthLate ρ (mode' ρ U true (·.redraw ρ) k) pay A s ≤ worthLate ρ (mode' ρ U true (·.redraw ρ) (k + 1)) pay A s := by
  have swaps (X : Scene G) (h : X.Ended ∨ X.Packed) : X.Swaps := by
    rcases h with h | h
    swap
    · exact swapsPack G X h
    by_cases hn : X.d.task.receivers = ∅
    · obtain ⟨y, hy⟩ := shapes G X hG h hn
      exact swapsRun shifts padsMove G X y hG h hn hy
    · exact swapsHand shifts padsMove G X hG h hn
  rw [earlyLate hG hρ pay A s true (·.redraw ρ) k k, earlyLate hG hρ pay A s true (·.redraw ρ) (k + 1) k]
  refine posteriorLate (f₁ := firstOf ρ U k) (f₂ := firstOf ρ U (k + 1)) hG hρ (mode'_local ρ (redraw_local ρ) _ _)
    (mode'_local ρ (redraw_local ρ) _ _) (fun w a κ hi => ?_)
    (fun ω w s A h dead => ((aftersLate G α ρ U pay k hG hρ hU).1 _ s A ω h ((put_dead ..).2 dead)).le)
    (fun x g w s h => pass_leLate swaps (bridges keeps passed) aftersLate pay hG hρ hU k x g w s h) A s
  have t : (∃ m ∈ w.index a.transcript, m < k) ↔ ∃ m ∈ w.index a.transcript, m < k + 1 :=
    exists_congr fun m => and_congr_right fun h => by
      have : m ≠ k := fun t => hi (t ▸ h)
      omega
  simp only [firstOf, mode', t]
theorem worth_redraw_leLate (hG : G.Ok) (U : Above G) (k : ℕ) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay A s ≤ worthLate Task.plan (mode' Task.plan U true World.ideal k) pay A s := by
  have hρ : Fitting (G := G) Task.plan := planned G hG
  obtain ⟨h0, h1, -⟩ := keeps G Task.plan hG hρ
  set μR := mode' Task.plan U true (·.redraw Task.plan) k
  set μI := mode' Task.plan U true World.ideal k
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane Task.plan) : stepLate Task.plan μI x z = stepLate Task.plan μR x z := by
    have e : μI = { μR with firstCommit := μI.firstCommit } := rfl
    unfold stepLate step
    rw [e, answer_eq h1 μR μI.firstCommit (fun w a κ g => (first_eq programs hG U k g).symm) (late_sane hz) x]
  unfold worthLate
  refine val_le_rel (fun (z z' : World G × U.σ) => z = z' ∧ z.1.Sane Task.plan) (fun a z z' e => by rw [e.1]) (fun x z z' F F' e hF => ?_) A
    (World.empty, s) (World.empty, s) ⟨rfl, h0⟩
  obtain ⟨rfl, hz⟩ := e
  rw [same x z hz]
  exact avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, (keepsLate hG hρ μR x z hz r hr).1⟩
theorem redrawsLate : RedrawsLate := fun G g B ok => by
  let U := heldOn G g fun _ => drawWideMask
  have hρ : Fitting (G := G) Task.plan := planned G ok
  have up (k : ℕ) : worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) 0) (heldPay g) B Held.init ≤
      worthLate Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) (heldPay g) B Held.init := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraw_step (heldPay g) B _ ok hρ ((heldOk G g).1 _) k)
  have e : heldMode g 0 = mode' Task.plan U true (·.redraw Task.plan) 0 := by
    unfold heldMode mode'
    congr 1
    funext w a κ
    simp only [Nat.not_lt_zero, and_false, exists_false, if_false]
    rfl
  rw [e]
  exact (up _).trans (worth_redraw_leLate ok U G.maxRuns (heldPay g) B _)
end MoulinMajority.Adaptive.Late
