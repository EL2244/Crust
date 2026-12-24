import Refine.GraupelReshare.Proof.GameHost
/-! # A win on the crates' calls is a win in the model -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {gC : Config (D.schemeWith (D.step W))} {w : D.Record}
  {gM : Config D.model} (h : D.Link W gC w gM)
include h

theorem partyC (c : Seat D.L) (P : Seat D.L → Prop) : gC.log.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem partyM (c : Seat D.L) (P : Seat D.L → Prop) : gM.log.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem honest_iff (k : Holding D.τ) (c : Seat D.L) :
    (D.modelWith (D.step W)).Honest gC.log k c ↔ D.rules.Honest gM.log k c := by
  simp only [Model.Honest, D.partyC W h, D.partyM W h, h.corruptC, h.corruptM]
  simp [modelWith, Reshare.model]
theorem enough_iff (k : Holding D.τ) (P P' : Seat D.L → Prop) (e : ∀ c, P c ↔ P' c) :
    (D.modelWith (D.step W)).Enough gC.log k P ↔ D.rules.Enough gM.log k P' := by
  simp only [Model.Enough, e, D.honest_iff W h]
theorem released_iff (y : Digest) (c : Seat D.L) (r : Threshold.Request D.τ) : gC.log.Released y c r ↔ gM.log.Released y c r := by
  simp only [Log.Released, D.partyC W h, D.partyM W h]
  constructor
  · rintro ⟨run, hs, hn⟩
    rcases h.startedC c run _ hs with hs' | hn'
    · exact ⟨run, hs', (h.noted _ _ _).1 hn⟩
    · exact (hn'.1 _ hn).elim
  · rintro ⟨run, hs, hn⟩
    rcases h.startedM c run _ hs with hs' | e
    · exact ⟨run, hs', (h.noted _ _ _).2 hn⟩
    · simp [dummy] at e
theorem answered_iff (c : Seat D.L) (r : Threshold.Request D.τ) : gC.log.Answered c r ↔ gM.log.Answered c r := by
  simp only [Log.Answered, D.released_iff W h]
theorem enough_of (k : Holding D.τ) (P P' : Seat D.L → Prop) (e : ∀ c, P' c → P c) :
    D.rules.Enough gM.log k P' → (D.modelWith (D.step W)).Enough gC.log k P := by
  simp only [Model.Enough, ← D.honest_iff W h]
  refine fun hk => hk.trans (Finset.card_le_card fun c => ?_)
  simp only [Finset.mem_filter]
  exact fun ⟨hc, p⟩ => ⟨hc, p.imp (e c) id⟩
theorem startedM_of (c : Seat D.L) (run : ℕ) (k : Command D.τ) (hk : k ≠ dummy) :
    gM.log.Started c run k → gC.log.Started c run k := fun hs =>
  (h.startedM c run k hs).resolve_right hk
theorem agreed (s : Bool) (k : Holding D.τ) (new : Threshold.Committee D.τ) :
    D.rules.Agreed gM.log s k new → (D.modelWith (D.step W)).Agreed gC.log s k new := by
  rintro ⟨aux, ha⟩
  refine ⟨aux, ?_⟩
  have e : ∀ c, (gM.log.Party c fun i => ∃ run, gM.log.Started i run (.reshare k new aux)) →
      (gC.log.Party c fun i => ∃ run, gC.log.Started i run (.reshare k new aux)) := fun c => by
    simp only [D.partyC W h, D.partyM W h]
    exact fun ⟨run, hs⟩ => ⟨run, D.startedM_of W h c run _ (by simp [dummy]) hs⟩
  cases s
  · simp only [Bool.false_eq_true, if_false] at ha ⊢
    obtain ⟨c, hc, p⟩ := ha
    exact ⟨c, hc, e c p⟩
  · simp only [if_true] at ha ⊢
    exact D.enough_of W h k _ _ e ha
theorem reach (s : Bool) (k₀ k : Holding D.τ) :
    D.rules.Reach gM.log s k₀ k → (D.modelWith (D.step W)).Reach gC.log s k₀ k := by
  intro r
  induction r with
  | first => exact .first
  | next _ ha ih => exact .next ih (D.agreed W h _ _ _ ha)
theorem line (s : Bool) (k₀ k : Holding D.τ) :
    D.rules.Line gM.log s k₀ k → (D.modelWith (D.step W)).Line gC.log s k₀ k := by
  intro r
  induction r with
  | first => exact .first
  | next _ ha hc p ih =>
    refine .next ih (D.agreed W h _ _ _ ha) hc ?_
    rw [D.partyC W h]; rw [D.partyM W h] at p
    obtain ⟨run, aux, hs, hn⟩ := p
    exact ⟨run, aux, D.startedM_of W h _ run _ (by simp [dummy]) hs, (h.noted _ _ _).2 hn⟩
theorem born (k : Holding D.τ) : gC.log.Born k → gM.log.Born k := by
  rintro (g | ⟨c, hc, p⟩)
  · refine .inl ?_
    have g' : k = ⟨gC.log.pub.1.pk, Reshare.committee 0⟩ := g
    rw [h.pub] at g'
    exact g'
  · refine .inr ⟨c, hc, ?_⟩
    rw [D.partyM W h]; rw [D.partyC W h] at p
    obtain ⟨run, aux, hs, hn⟩ := p
    rcases h.startedC c run _ hs with hs' | hn'
    · exact ⟨run, aux, hs', (h.noted _ _ _).1 hn⟩
    · exact (hn'.1 _ hn).elim
theorem fit (k : Holding D.τ) : (D.modelWith (D.step W)).Fit gC.log k → D.rules.Fit gM.log k := by
  simp only [Model.Fit, D.honest_iff W h]
  exact id
theorem protects (s : Bool) (k₀ : Holding D.τ) :
    (D.modelWith (D.step W)).Protects gC.log s k₀ → D.rules.Protects gM.log s k₀ :=
  fun ⟨b, f⟩ => ⟨D.born W h _ b, fun k r => D.fit W h k (f k (D.reach W h _ _ _ r))⟩
theorem trivial4 (P P' : Seat D.L → Threshold.Request D.τ → Prop) (e : ∀ c r, P' c r → P c r) (k : Holding D.τ) (m : Bytes) :
    D.rules.Trivial gM.log P' true k m 4 → (D.modelWith (D.step W)).Trivial gC.log P true k m 4 := by
  simp only [Model.Trivial]
  rintro ⟨r, hf, he, hs, hx⟩
  refine ⟨r, hf, D.enough_of W h k _ _ (fun c p => e c r p) he,
    fun c hc hh => e c r (hs c hc ((D.honest_iff W h k c).1 hh)), fun hex c hh ha => ?_⟩
  exact ⟨(hx hex c ((D.honest_iff W h k c).1 hh) ((D.answered_iff W h c r).1 ha)).1, fun e => absurd e (by simp)⟩
theorem new4 (f : Forgery D.τ) (P P' : Seat D.L → Threshold.Request D.τ → Prop) (e : ∀ c r, P' c r → P c r) :
    (D.modelWith (D.step W)).New gC.log P true 4 f → D.rules.New gM.log P' true 4 f :=
  fun hn k hl ht => hn k (D.line W h _ _ _ hl) (D.trivial4 W h P P' e k f.msg ht)
/-- A party that has finished in the model has finished on the bytes of the same inputs. -/
theorem finished_of (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Seat D.L) (r : Threshold.Request D.τ) :
    Reshare.Finished gM.log y c r →
      D.Finished (D.step W) gC.log (y.1, byParty y.2.1, valuesBytes y.2.2) c r := by
  rintro ⟨⟨a, ha⟩, run, x, x', hs, hn, h2, h3⟩
  obtain ⟨m, m', hb⟩ := h.both c run _ x _ x' h2 h3
  refine ⟨fun e => ?_, run, m, m', D.startedM_of W h c run _ (by simp [dummy]) hs, (h.noted _ _ _).2 hn, hb⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
  have hm : v ∈ entries y.2.2 := List.mem_filterMap.2 ⟨a, List.mem_finRange a, hv⟩
  have := congrArg List.length (List.flatMap_eq_nil_iff.1 e v hm)
  rw [pack_length, List.length_singleton] at this
  revert this; decide +kernel
theorem unsigned (moment : Moment) (f : Forgery D.τ) :
    D.Unsigned (D.step W) moment gC.log f → Reshare.Unsigned (kem := D.M.kem) D.F moment gM.log f := by
  cases moment
  · exact fun hn y => D.new4 W h f _ _ (fun c r => (D.released_iff W h y c r).2) (hn y)
  · exact fun hn y => D.new4 W h f _ _ (D.finished_of W h y) (hn _)
omit h in
theorem fixed_forged {S : Scheme D.τ Oracles Oracles.Ans} (M : Model S) (P : Log S → Forgery D.τ → Prop) (f : Forgery D.τ)
    (g : Config S) : Common.fixed W (M.forged 4 P f g) =
      (Common.fixed W (S.verify g.log.pub f.origin.key f.msg f.sig)).map fun b =>
        (b ∧ M.Protects g.log (strictAt 4) f.origin) ∧ P g.log f := by
  simp only [Model.forged, Model.valid, Common.Threshold.Witness.fixed_bind, fixed_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.map]; rfl
omit h in
/-- The goal of the game on the crate's calls implies the model's, on linked states. -/
theorem win_coupled (moment : Moment) (f : Forgery D.τ) (gC : Config (D.schemeWith (D.step W))) (w : D.Record)
    (gM : Config D.model) (h : D.Link W gC w gM) :
    Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed W (D.goal (D.step W) moment f gC))
      (Common.fixed W (Reshare.goal (kem := D.M.kem) D.F moment f gM)) := by
  rw [goal, Reshare.goal, fixed_forged, fixed_forged, h.pub]
  refine Coupled.map ((Coupled.refl _).mono (fun a b e => ?_) le_rfl le_rfl)
  subst e
  exact fun ⟨⟨v, p⟩, n⟩ => ⟨⟨v, D.protects W h _ _ p⟩, D.unsigned W h moment f n⟩
end Deployment
end Refine.GraupelReshare
