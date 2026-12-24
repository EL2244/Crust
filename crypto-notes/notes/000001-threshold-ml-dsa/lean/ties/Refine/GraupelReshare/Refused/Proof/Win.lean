import Refine.GraupelReshare.Refused.Proof.Heeds
import Refine.GraupelReshare.Main
/-! # The stricter win on the crates' calls is a stricter win in the model -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Common Common.Threshold _root_.Graupel Graupel.Reshare Refine.Graupel Finset Function MeasureTheory
open Common.Threshold.Refused
namespace Deployment
variable (D : Deployment) (W : Tables)
open Refine.Graupel.Deployment (fixed_map')
section
variable {gC : Config (D.schemeWith (D.step W))} {w : D.Record} {gM : Config D.model}
theorem agreed_heeded (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (s k new) :
    D.rules.Agreed (gM.log.heeded D.no) s k new → (D.modelWith (D.step W)).Agreed (gC.log.heeded none) s k new := by
  rintro ⟨aux, ha⟩
  refine ⟨aux, ?_⟩
  have e : ∀ c, (gM.log.Party c fun i => ∃ run, (gM.log.heeded D.no).Started i run (.reshare k new aux)) →
      (gC.log.Party c fun i => ∃ run, (gC.log.heeded none).Started i run (.reshare k new aux)) := fun c => by
    simp only [D.partyC W h, D.partyM W h]
    exact fun ⟨run, hs⟩ => ⟨run, h' _ _ _ _ _ hs⟩
  cases s
  · obtain ⟨c, hc, p⟩ := ha
    exact ⟨c, hc, e c p⟩
  · rw [if_pos rfl, Proof.enough_heeded] at ha ⊢
    exact D.enough_of W h k _ _ e ha
theorem reach_heeded (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (s k₀ k)
    (r : D.rules.Reach (gM.log.heeded D.no) s k₀ k) : (D.modelWith (D.step W)).Reach (gC.log.heeded none) s k₀ k := by
  induction r with
  | first => exact .first
  | next _ ha ih => exact .next ih (D.agreed_heeded W h h' _ _ _ ha)
theorem line_heeded (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (s k₀ k)
    (r : D.rules.Line (gM.log.heeded D.no) s k₀ k) : (D.modelWith (D.step W)).Line (gC.log.heeded none) s k₀ k := by
  induction r with
  | first => exact .first
  | next _ ha hc p ih =>
    obtain ⟨i, e, run, aux, hs, hn⟩ := p
    refine .next ih (D.agreed_heeded W h h' _ _ _ ha) hc ⟨i, e, run, aux, h' _ _ _ _ _ hs, ?_⟩
    rw [Proof.noted_heeded] at hn ⊢
    exact (h.noted _ _ _).2 hn
theorem protects_both (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (s k₀)
    (p : (D.modelWith (D.step W)).Protects (gC.log.heeded none) s k₀) : D.rules.Protects (gM.log.heeded D.no) s k₀ := by
  refine ⟨?_, fun k r => ?_⟩
  · rw [Proof.born_heeded]; exact D.born W h _ (Proof.born_heeded ▸ p.1)
  · rw [Proof.fit_heeded]; exact D.fit W h k (Proof.fit_heeded ▸ p.2 k (D.reach_heeded W h h' _ _ _ r))
theorem new_both (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (f : Forgery D.τ) (P P' : Seat D.L → Threshold.Request D.τ → Prop)
    (e : ∀ c r, P' c r → P c r) (n : (D.modelWith (D.step W)).New (gC.log.heeded none) P true 4 f) :
    D.rules.New (gM.log.heeded D.no) P' true 4 f := fun k hl ht => by
  refine n k (D.line_heeded W h h' _ _ _ hl) ?_
  rw [Proof.trivial_heeded] at ht ⊢
  exact D.trivial4 W h P P' e k f.msg ht
theorem unsigned_both (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) (moment : Moment) (f : Forgery D.τ) :
    D.Unsigned (D.step W) moment (gC.log.heeded none) f →
      Reshare.Unsigned (kem := D.M.kem) D.F moment (gM.log.heeded D.no) f := by
  cases moment
  · refine fun hn y => D.new_both W h h' f _ _ (fun c r => ?_) (hn y)
    rw [Proof.released_heeded, Proof.released_heeded]
    exact (D.released_iff W h y c r).2
  · refine fun hn y => D.new_both W h h' f _ _ (fun c r ⟨a, run, x, x', s, n, m, m'⟩ => ?_) (hn (y.1, byParty y.2.1, valuesBytes y.2.2))
    rw [Proof.noted_heeded] at n
    obtain ⟨b, run, u, u', s, n, l⟩ := D.finished_of W h y c r
      ⟨a, run, x, x', Proof.started_of_heeded s, n, (mem_heeded.1 m).1, (mem_heeded.1 m').1⟩
    refine ⟨b, run, u, u', Proof.started_sign.2 s, by rw [Proof.noted_heeded]; exact n, ?_⟩
    have := l.filter fun e => ¬ e.Refused none
    rwa [List.filter_eq_self.2 (by simp [Event.Refused])] at this
end
theorem win_heeded (moment : Moment) (f : Forgery D.τ) (gC : Config (D.schemeWith (D.step W))) (w : D.Record)
    (gM : Config D.model) (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) :
    Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed W ((D.goal (D.step W) moment).heeded none f gC))
      (Common.fixed W ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no f gM)) := by
  rw [Goal.heeded, Goal.heeded, goal, Reshare.goal, fixed_forged, fixed_forged]
  have e : (gC.log.heeded none).pub = (gM.log.heeded D.no).pub := h.pub
  dsimp only
  rw [e]
  refine Coupled.map ((Coupled.refl _).mono (fun a b e => ?_) le_rfl le_rfl)
  subst e
  exact fun ⟨⟨v, p⟩, n⟩ => ⟨⟨v, D.protects_both W h h' _ _ p⟩, D.unsigned_both W h h' moment f n⟩
theorem strict_le (h : Parties) (hR : Participants) (moment : Moment) (C : Finset (Seat D.L)) (A : D.Attacker) :
    Refused.strictAt D moment C A W ≤ D.rules.adv (.fixed W) C ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) (D.relay A) := by
  unfold Refused.strictAt Model.adv Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  suffices c : Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed W ((D.modelWith (D.step W)).game C
      ((D.goal (D.step W) moment).heeded none) fun v => (A v).via (D.pass (D.step W))))
      (Common.fixed W (D.rules.game C ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) (D.relay A))) by
    simpa using c (fun a => ind a) (fun b => ind b) (fun a => ind_le_one a) fun a b r => by
      by_cases ha : a
      · simp [ind, ha, r ha]
      · simp [ind, ha]
  let vC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.τ.Pub × (Seat D.L → Option D.Machine) :=
    (d.1, fun i => if i ∈ C then some (D.machine (d.2.1 i)) else none)
  let serveC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) := ((A (vC d)).via (D.pass (D.step W))).serve
    (D.modelWith (D.step W)).answer ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩
  let serveM (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) := (D.relay A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve
    D.rules.answer ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  have eC : Common.fixed W ((D.modelWith (D.step W)).game C ((D.goal (D.step W) moment).heeded none)
      fun v => (A v).via (D.pass (D.step W))) = (Common.fixed W D.model.setup).bind fun d =>
        (Common.fixed W (serveC d)).bind fun r => Common.fixed W (((D.goal (D.step W) moment).heeded none) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, fixed_map', PMF.bind_map, PMF.bind_bind]
    rfl
  have eM : Common.fixed W (D.rules.game C ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) (D.relay A)) =
      (Common.fixed W D.model.setup).bind fun d =>
        (Common.fixed W (serveM d)).bind fun r => Common.fixed W (((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, PMF.bind_bind]
    rfl
  rw [eC, eM]
  suffices H : ∀ d ∈ (Common.fixed W D.model.setup).support, Coupled (fun a b : Prop => a → b) 1 0
      ((Common.fixed W (serveC d)).bind fun r => Common.fixed W (((D.goal (D.step W) moment).heeded none) r.1 r.2))
      ((Common.fixed W (serveM d)).bind fun r => Common.fixed W (((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) r.1 r.2)) by
    have := (Coupled.refl_support (Common.fixed W D.model.setup)).bind (Rel₂ := fun a b : Prop => a → b)
      (k₂ := 1) (ε₂ := 0)
      (f := fun d => (Common.fixed W (serveC d)).bind fun r => Common.fixed W (((D.goal (D.step W) moment).heeded none) r.1 r.2))
      (f' := fun d => (Common.fixed W (serveM d)).bind fun r => Common.fixed W (((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) r.1 r.2))
      fun d d' hdd => hdd.1 ▸ H d hdd.2
    simpa using this
  intro d hd
  have hserve : Coupled (fun r r' => r.1 = r'.1 ∧ ∃ w, D.Link W r.2 w r'.2 ∧ D.Heeds W r.2 r'.2) 1 0
      (Common.fixed W (serveC d)) (Common.fixed W (serveM d)) := by
    have eCs : Common.fixed W (serveC d) = lawWith (D.hostC W) (A (vC d))
        ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩ := by
      simp only [serveC, serve_via]; exact Common.fixed_serve W _ _ _
    have eMs : Common.fixed W (serveM d) = (lawWith (D.hostM W) (A (vC d))
        (D.first C d,
          ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩)).map fun r => (r.1, r.2.2) := by
      simp only [serveM, relay, serve_map, serve_serve_pair]
      rw [fixed_map', fixed_map', Common.fixed_serve, PMF.map_comp]
      congr 2
      refine congrArg A (Prod.ext rfl (funext fun i => ?_))
      show Option.map _ (if i ∈ C then _ else _) = if i ∈ C then _ else _
      by_cases hi : i ∈ C
      · rw [if_pos hi, if_pos hi]; rfl
      · rw [if_neg hi, if_neg hi]; rfl
    rw [eCs, eMs, ← PMF.map_id (lawWith (D.hostC W) _ _)]
    refine Coupled.map ((D.run_heeds W h hR _ _ _ _ (D.link_first W hd C) fun _ _ _ _ _ s => by
      obtain ⟨_, _, m⟩ := s
      simpa using (mem_heeded.1 m).1).mono (fun a b x => ?_) le_rfl le_rfl)
    obtain ⟨x1, _, x2⟩ := x
    exact ⟨x1, _, x2⟩
  have := hserve.bind (Rel₂ := fun a b : Prop => a → b) (k₂ := 1) (ε₂ := 0)
    (f := fun r => Common.fixed W (((D.goal (D.step W) moment).heeded none) r.1 r.2))
    (f' := fun r => Common.fixed W (((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) r.1 r.2)) fun r r' hr => by
    obtain ⟨e1, w, hl⟩ := hr
    simp only [e1]
    exact D.win_heeded W moment r'.1 r.2 w r'.2 hl.1 hl.2
  simpa using this
end Deployment
theorem Refused.refuses : Refused.Refuses := by
  intro D W s r h new aux seed m
  have after {α ε : Type} (call : Aeneas.Std.Result (Aeneas.Std.core.result.Result α ε)) (ok : α → D.Outcome) (err : D.Outcome)
      (P : D.Outcome → Prop) (a : ∀ y, P (ok y)) (b : P err) : P (Deployment.after call ok err) := by
    unfold Deployment.after
    cases Deployment.some' _
    exacts [b, a _]
  rcases aux with x | ⟨S, d⟩
  · exact .inl rfl
  simp only [Deployment.step, Deployment.request]
  split_ifs with u
  swap
  · exact .inl rfl
  suffices e : ∀ q, D.start W s r q seed m = ((none, []), m) ∨ ∃ b, (D.start W s r q seed m).1 = (some b, []) from
    (e _).imp_right fun e => ⟨e, _, _, u⟩
  intro q
  unfold Deployment.start
  dsimp only
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact after _ _ _ (fun y => y = ((none, []), m) ∨ ∃ b, y.1 = (some b, [])) (fun _ => .inr ⟨_, rfl⟩) (.inl rfl)
attribute [local irreducible] Model.game Model.play Model.answer Model.Foretold Model.sieve Deployment.relay in
theorem Refused.behind_eq (told : Reshare.Refused.Foretold) (D : Deployment) (moment C A) (E : Env Oracles Oracles.Ans) :
    D.rules.adv E C ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) (D.relay A) =
      D.rules.adv E C (Reshare.goal (kem := D.M.kem) D.F moment) (Refused.behind D C A) :=
  Common.Threshold.Refused.exact _ _ _ _ _ (Reshare.model (kem := D.M.kem) D.F) (Reshare.Refused.refusal (kem := D.M.kem) D.F) C
    (told _ _ D.M.kem D.F C) E (Reshare.goal (kem := D.M.kem) D.F moment) (D.relay A)
theorem Refused.behind_calls {D : Deployment} {C A o n x} (u : Law.Calls o (D.relay A x) n) : Law.Calls o (Refused.behind D C A x) n :=
  sieve_law u
attribute [local irreducible] Deployment.relay Refused.behind Model.game in
theorem Refused.unforgeable_of (told : Reshare.Refused.Foretold) (hP : Parties) (hR : Participants) : Refused.Unforgeable := by
  intro D moment C ε A qH M hC hε hE hA
  obtain ⟨-, -, -, h4, h5⟩ := Main.carried D moment C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  have calls := fun x => And.intro (Refused.behind_calls (C := C) (h4 qH (fun v => (hA v).1) x).law)
    (Refused.behind_calls (C := C) (h5 M (fun v => (hA v).2) x).law)
  let G := D.rules.game C ((Reshare.goal (kem := D.M.kem) D.F moment).heeded D.no) (D.relay A)
  refine ⟨fun W => (Env.fixed W).Pr G, ?_, fun W => D.strict_le W hP hR moment C A,
    (Refine.Tables.integral_pr Oracles.dist G).le.trans ((Refused.behind_eq told D moment C A _).le.trans ?_)⟩
  · refine Integrable.of_bound (Refine.Tables.measurable_pr G).aestronglyMeasurable 1 (.of_forall fun O => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · cases moment
    · exact Reshare.unforgeable D.E D.L D.M.kem D.F C ε _ qH M hC hε hE calls
    · exact Reshare.unforgeable_at_last_message D.E D.L D.M.kem D.F C ε _ qH M hC hε hE calls
end Refine.GraupelReshare
