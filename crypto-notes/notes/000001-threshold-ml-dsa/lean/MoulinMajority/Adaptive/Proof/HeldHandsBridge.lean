import MoulinMajority.Adaptive.Proof.HeldHandsTurn
import MoulinMajority.Adaptive.Static.Proof.Redraw.All
/-! # The pass in session k for any rule of the first commit, and the move of a resharing read backwards -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Back
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Later
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w : World G} {a b : PrepRun G} {c k : ℕ} {κ : PrepResult G} {h : Party G}
  {ω ω' : Draw G} {r : Broadcast G} {p : Private G} {I : SessionId G} {X : Scene G} {α : Type}

/-- The draws of session k may be made first. -/
theorem early (hG : G.Ok) (hρ : Fitting ρ) (f : First U) (k : ℕ) (pay : Pay U α) (A s) :
    worth ρ (withFirst ρ f) pay A s = avg drawLaw fun ω => worth ρ ((withFirst ρ f).given k ω) pay A s := by
  rw [(late_table ρ (withFirst ρ f) (fun _ => rfl) k).worth keeps hG hρ pay A s, drawLaw_eq, avg_bind₁]
  refine congrArg _ (funext fun T => ?_)
  have all (D : Finset (Party G)) : worth ρ ((withFirst ρ f).fixT k T) pay A s =
      avg early_dithLaw fun v => worth ρ ((withFirst ρ f).givenOn k T D v) pay A s := by
    induction D using Finset.induction_on with
    | empty => simp only [givenOn_empty]; exact (mean_const _ _).symm
    | insert j D hj ih =>
      refine ih.trans (Eq.trans ?_ (each_redraw seatDith j _))
      exact congrArg _ (funext fun v => (late_dith ρ (withFirst ρ f) (fun _ _ => rfl) k T hj v).worth keeps hG hρ pay A s)
  rw [all univ, Check.Post.avg_map']
  simp only [givenOn_univ]

theorem step_pass (hG : G.Ok) (hρ : Fitting ρ) (ha : w.runs[c]? = some a) (i : w.index a.transcript = some k)
    (hI : a.transcript.sid = some I) (new : w.committed.lookup I = none) (hears : w.hears c r p = some (.inr (.done κ)))
    (two : 2 ≤ a.transcript.past.length) (hw : w.Sane ρ) (lead : a.transcript.task.IsLeader h) :
    let X := scene ρ ((shut w c a r p κ).add I 0) (closed a r p κ) κ h
    let l := w.committed.map (·.1) ++ [I]
    Shows ρ ((shut w c a r p κ).put k ω) (w.putRun k ω (closed a r p κ)) X ω ∧ ∀ (f : First U) (s : U.σ),
    step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) =
      (f ((shut w c a r p κ).put k ω) (w.putRun k ω (closed a r p κ)) κ s).bind fun y =>
        (U.enter ⟨a.party, X.d.afterCommit, l.idxOf I, madeBefore l I, κ.revealed, X.takes ω y.1 a.party⟩ y.2).map
          fun z => (z.1, ((shut w c a r p κ).put k ω).add I y.1, z.2) := by
  intro X l
  have hp := past_of_rid (Later.rid_of_index i)
  have sane := shut_sane keeps hG hρ ha i hI new hears two hw 0
  have i₁ : (shut w c a r p κ).index (closed a r p κ).transcript = some k := (index_rid (closed_rid hp)).trans i
  have e := scene_shows (ω := ω) passed hG hρ sane (closed_mem ha) rfl lead i₁
  refine ⟨⟨e.1, e.2, e.3, e.4, e.5, e.6⟩, fun f s => ?_⟩
  obtain ⟨c', -, fine⟩ := fine_of_mem sane.toTidy (closed_mem (r := r) (p := p) (κ := κ) ha)
  have own : ((shut w c a r p κ).put k ω).own (w.putRun k ω (closed a r p κ)) = X.holds ω a.party := by
    rw [← scene_holds passed hG hρ sane (closed_mem ha) rfl lead i₁]
    exact (holds_put_mate (fine.mate (List.cons_ne_nil _ _)).1).symm
  have entry (v) : (((shut w c a r p κ).put k ω).add I v).entryAt I (w.putRun k ω (closed a r p κ)) κ =
      ⟨a.party, X.d.afterCommit, l.idxOf I, madeBefore l I, κ.revealed, X.takes ω v a.party⟩ := by
    have keys : (((shut w c a r p κ).put k ω).add I v).committed.map (·.1) = l := List.map_append
    have look : (((shut w c a r p κ).put k ω).add I v).committed.lookup I = some v := by
      show (w.committed ++ [(I, v)]).lookup I = some v
      rw [List.lookup_append, new]; simp
    have own' : (((shut w c a r p κ).put k ω).add I v).own (w.putRun k ω (closed a r p κ)) = X.holds ω a.party := own
    simp only [World.entryAt, keys, look, own', putRun_seat, putRun_dg]
    congr 1
    rw [madeBefore, ← keys, ← List.map_take, List.countP_map]; rfl
  simp only [step]
  rw [reply_pass _ (a := w.putRun k ω a) (by rw [post_put_get, ha]; rfl) (by simp [i]) (by simpa using two) (by simpa using hI)
    ((Later.hears_put _ rfl rfl).trans hears), ← put_shut two, ← putRun_closed two, World.firstAt,
    if_neg (show ¬ (((shut w c a r p κ).put k ω).committed.lookup I).isSome from by
      rw [show ((shut w c a r p κ).put k ω).committed = w.committed from rfl, new]; simp), bind_map_left, StateT.run_bind]
  refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun y => ?_))
  rw [StateT.run_map, ← entry y.1, PMF.monad_map_eq_map, PMF.map_comp]
  rfl
theorem bridge (hG : G.Ok) (hρ : Fitting ρ) (pass : AtPass k (.reply c r p) w) {ω₀} (hw : w.Explains ρ k ω₀) :
    ∃ (w₁ : World G) (a : PrepRun G) (I : SessionId G) (X : Scene G) (no of : ℕ),
    a ∈ w₁.runs ∧ w₁.index a.transcript = some k ∧ a.result = some X.κ ∧ a.transcript = X.d ∧ X.d.sid = some I ∧ w₁.committed.lookup I = none ∧
    a.party ∈ X.d.task.enters ∧ (X.Ended ∨ X.Packed) ∧ (∀ ω ω', w.Explains ρ k ω → X.Same ω ω' → w.Explains ρ k ω') ∧
    ∀ ω, w.Explains ρ k ω → (∀ v, (w₁.add I v).Explains ρ k ω) ∧ (w₁.put k ω).holds X.d = X.holds ω ∧ ∃ b, b.transcript = X.d ∧
      Shows ρ (w₁.put k ω) b X ω ∧ ∀ (f : First U) (s : U.σ), step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) =
        (f (w₁.put k ω) b X.κ s).bind fun y =>
          (U.enter ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, X.takes ω y.1 a.party⟩ y.2).map fun z => (z.1, (w₁.put k ω).add I y.1, z.2) := by
  have pass' : AtPass k (.reply c r p) (w.put k ω₀) := by
    obtain ⟨c', r', p', a, κ, e, ha, i, new, take⟩ := pass
    refine ⟨c', r', p', w.putRun k ω₀ a, κ, e, by rw [post_put_get, ha]; rfl, by simpa using i, by simpa using new, ?_⟩
    simp only [put_tags, putRun_dg, put_apart, apart_putRun]
    rw [putRun_eq]; exact take
  obtain ⟨a, κ, I, ha, i, hI, new, hears, two⟩ := atPass_spec hw.toTidy pass'
  have hp := past_of_rid (Later.rid_of_index i)
  have f := hw.runs c a ha
  obtain ⟨h, lead⟩ := leads_exists hG f.task.1
  have sane := shut_sane keeps hG hρ ha i hI new hears two hw 0
  have i₁ : (shut (w.put k ω₀) c a r p κ).index (closed a r p κ).transcript = some k := (index_rid (closed_rid hp)).trans i
  have ends := scene_passes (h := h) passed hG hρ sane (closed_mem ha) rfl lead
  refine ⟨shut (w.put k ω₀) c a r p κ, closed a r p κ, I, scene ρ ((shut (w.put k ω₀) c a r p κ).add I 0) (closed a r p κ) κ h,
    (w.committed.map (·.1) ++ [I]).idxOf I, madeBefore (w.committed.map (·.1) ++ [I]) I, closed_mem ha, i₁, rfl, rfl,
    (closed_rid (p := p) (κ := κ) hp).trans hI, new, ends.1,
    ends.2, fun ω ω' e same => ?_, fun ω e => ⟨fun v => ?_, ?_, ?_⟩⟩
  · exact (put_explains ρ w k ω₀ ω').1
      (same_explains keeps passed hG hρ ha i hI new hears two hw lead ((put_explains ρ w k ω₀ ω).2 e) same)
  · exact shut_explains keeps hG hρ ha i hI new hears two ((put_explains ρ w k ω₀ ω).2 e) v
  · have := scene_holds (ω := ω) passed hG hρ sane (closed_mem ha) rfl lead i₁
    exact this
  · obtain ⟨shows, run⟩ := step_pass (U := U) (ω := ω) hG hρ ha i hI new hears two hw lead
    refine ⟨_, putRun_dg .., shows, fun f s => ?_⟩
    rw [← put_put w k ω₀ ω]
    exact run f s

omit [Bad] in
theorem balance_back {Ω B : Type} (μ : PMF Ω) (q : PMF B) (K : Ω → Prop) (Ψ : Ω × B → Ω × B) (φ : Ω → ℝ≥0∞) (ψ : Ω → B → ℝ≥0∞)
    (swap : ∀ ω b, K ω → K (Ψ (ω, b)).1 ∧ μ (Ψ (ω, b)).1 * q (Ψ (ω, b)).2 = μ ω * q b ∧
      ψ (Ψ (ω, b)).1 (Ψ (ω, b)).2 ≤ φ ω ∧ Ψ (Ψ (ω, b)) = (ω, b)) :
    ∑' ω, μ ω * (if K ω then avg q (ψ ω) else 0) ≤ ∑' ω, μ ω * if K ω then φ ω else 0 := by
  let Θ (x : Ω × B) : Ω × B := if K x.1 then Ψ x else x
  have inv : Function.Involutive Θ := fun x => by
    by_cases k : K x.1
    · obtain ⟨k', -, -, e⟩ := swap x.1 x.2 k
      simp only [Θ, if_pos k, if_pos k', e]
    · simp only [Θ, if_neg k]
  let F (x : Ω × B) : ℝ≥0∞ := if K x.1 then μ x.1 * q x.2 * ψ x.1 x.2 else 0
  calc _ = ∑' x, F x := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun ω => ?_
        by_cases k : K ω
        · simp only [F, if_pos k, avg, mul_assoc, ENNReal.tsum_mul_left]
        · simp only [F, if_neg k, mul_zero, tsum_zero]
    _ = ∑' x, F (Θ x) := (inv.toPerm.tsum_eq F).symm
    _ ≤ ∑' x : Ω × B, if K x.1 then μ x.1 * φ x.1 * q x.2 else 0 := ENNReal.tsum_le_tsum fun x => by
        by_cases k : K x.1
        · obtain ⟨k', m, le, -⟩ := swap x.1 x.2 k
          simp only [F, Θ, if_pos k, if_pos k', m]
          exact (mul_le_mul_right le _).trans_eq (mul_right_comm ..)
        · simp only [F, Θ, if_neg k, le_refl]
    _ = _ := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun ω => ?_
        by_cases k : K ω
        · simp only [if_pos k, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
        · simp only [if_neg k, mul_zero, tsum_zero]
/-- In a resharing the move of the secrets may be undone. -/
theorem swap_back (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅) (K : Draw G → Prop) (Φ : (Party G → OutputShares) → ℝ≥0∞)
    (hK : ∀ ω ω', K ω → X.Same ω ω' → K ω') (hΦ : ∀ e e', (∀ j ∈ X.d.task.enters, Kin X.d.task j (e j) (e' j)) → Φ e = Φ e') :
    ∑' ω, drawLaw ω * (if K ω then avg (X.anew ω) (fun v => Φ (X.takes ω v)) else 0) ≤
      ∑' ω, drawLaw ω * if K ω then Φ (X.takes ω 0) else 0 := by
  obtain ⟨turn, moved, back⟩ := X.handTurns shifts padsMove hG hX hn
  simp only [Scene.avg_anew_hand hn]
  refine balance_back drawLaw (pair (unif (Fin 3 → Fin 2960 → Twin)) (unif (Table G))) K
    (fun p => ((turn (X.handMove p.1 p.2.1) p.2.2 p.1.1, p.1.2), X.handBack p.1 p.2.1, -p.2.2)) (fun ω => Φ (X.takes ω 0))
    (fun ω z => Φ (X.takes ω (X.added ω (X.handAim ω z.1) z.2))) fun ω z k => ?_
  have H := moved (X.handMove ω z.1) z.2 ω.1 (X.handMove_doomed ω z.1)
  refine ⟨hK _ _ k (Scene.same_hand hn H), ?_,
    (hΦ _ _ fun j hj => Scene.kin_hand hG hX hn H (X.d.task.enters_subset hj)).ge, ?_⟩
  · obtain ⟨u, π⟩ := z
    simp only [drawLaw_table, pair_mass, PMF.uniformOfFintype_apply]
  · simp only [Scene.move_back hG hX hn H, Scene.back_back hG hX hn H, back, neg_neg]
end MoulinMajority.Adaptive.Back
