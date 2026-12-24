import Refine.Graupel.Proof.GameLink
/-! # The goal of the game on the crate's calls implies the model's goal, on linked states -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function

namespace Deployment
variable (D : Deployment) (O : Table') {gC : Config (D.schemeWith (D.codeStep O))} {w : Record}
  {gM : Config (scheme D.F D.T D.N)} (h : D.Link O gC w gM)
include h

theorem partyC (c : Party) (P : Party → Prop) : gC.log.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem partyM (c : Party) (P : Party → Prop) : gM.log.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem honest_iff (k : Holding types) (c : Party) :
    (D.modelWith (D.codeStep O)).Honest gC.log k c ↔ (model D.F D.T D.N).Honest gM.log k c := by
  simp only [Model.Honest, D.partyC O h, D.partyM O h, h.corruptC, h.corruptM]
  simp [modelWith, model]
theorem enough_iff (k : Holding types) (P P' : Party → Prop) (e : ∀ c, P c ↔ P' c) :
    (D.modelWith (D.codeStep O)).Enough gC.log k P ↔ (model D.F D.T D.N).Enough gM.log k P' := by
  simp only [Model.Enough, e, D.honest_iff O h]
theorem released_iff (y : Digest) (c : Party) (r : Request types) : gC.log.Released y c r ↔ gM.log.Released y c r := by
  simp only [Log.Released, D.partyC O h, D.partyM O h]
  constructor
  · rintro ⟨run, hs, hn⟩
    rcases h.startedC c run _ hs with hs' | hn'
    · exact ⟨run, hs', (h.noted _ _ _).1 hn⟩
    · exact (hn' _ hn).elim
  · rintro ⟨run, hs, hn⟩
    rcases h.startedM c run _ hs with hs' | e
    · exact ⟨run, hs', (h.noted _ _ _).2 hn⟩
    · simp [dummy] at e
theorem answered_iff (c : Party) (r : Request types) : gC.log.Answered c r ↔ gM.log.Answered c r := by
  simp only [Log.Answered, D.released_iff O h]
theorem enough_of (k : Holding types) (P P' : Party → Prop) (e : ∀ c, P' c → P c) :
    (model D.F D.T D.N).Enough gM.log k P' → (D.modelWith (D.codeStep O)).Enough gC.log k P := by
  simp only [Model.Enough, ← D.honest_iff O h]
  refine fun hk => hk.trans (Finset.card_le_card fun c => ?_)
  simp only [Finset.mem_filter]
  exact fun ⟨hc, p⟩ => ⟨hc, p.imp (e c) id⟩
theorem startedM_of (c : Party) (run : ℕ) (k : Command types) (hk : k ≠ dummy) :
    gM.log.Started c run k → gC.log.Started c run k := fun hs =>
  (h.startedM c run k hs).resolve_right hk
theorem agreed (s : Bool) (k : Holding types) (new : Committee types) :
    (model D.F D.T D.N).Agreed gM.log s k new → (D.modelWith (D.codeStep O)).Agreed gC.log s k new := by
  rintro ⟨aux, ha⟩
  refine ⟨aux, ?_⟩
  have e : ∀ c, (gM.log.Party c fun i => ∃ run, gM.log.Started i run (.reshare k new aux)) →
      (gC.log.Party c fun i => ∃ run, gC.log.Started i run (.reshare k new aux)) := fun c => by
    simp only [D.partyC O h, D.partyM O h]
    exact fun ⟨run, hs⟩ => ⟨run, D.startedM_of O h c run _ (by simp [dummy]) hs⟩
  cases s
  · simp only [Bool.false_eq_true, if_false] at ha ⊢
    obtain ⟨c, hc, p⟩ := ha
    exact ⟨c, hc, e c p⟩
  · simp only [if_true] at ha ⊢
    exact D.enough_of O h k _ _ e ha
theorem reach (s : Bool) (k₀ k : Holding types) :
    (model D.F D.T D.N).Reach gM.log s k₀ k → (D.modelWith (D.codeStep O)).Reach gC.log s k₀ k := by
  intro r
  induction r with
  | first => exact .first
  | next _ ha ih => exact .next ih (D.agreed O h _ _ _ ha)
theorem line (s : Bool) (k₀ k : Holding types) :
    (model D.F D.T D.N).Line gM.log s k₀ k → (D.modelWith (D.codeStep O)).Line gC.log s k₀ k := by
  intro r
  induction r with
  | first => exact .first
  | next _ ha hc p ih =>
    refine .next ih (D.agreed O h _ _ _ ha) hc ?_
    rw [D.partyC O h]; rw [D.partyM O h] at p
    obtain ⟨run, aux, hs, hn⟩ := p
    exact ⟨run, aux, D.startedM_of O h _ run _ (by simp [dummy]) hs, (h.noted _ _ _).2 hn⟩
theorem born (k : Holding types) : gC.log.Born k → gM.log.Born k := by
  rintro (g | ⟨c, hc, p⟩)
  · refine .inl ?_
    have g' : k = ⟨gC.log.pub.pk, committee D.T D.N⟩ := g
    rw [h.pub] at g'
    exact g'
  · refine .inr ⟨c, hc, ?_⟩
    rw [D.partyM O h]; rw [D.partyC O h] at p
    obtain ⟨run, aux, hs, hn⟩ := p
    rcases h.startedC c run _ hs with hs' | hn'
    · exact ⟨run, aux, hs', (h.noted _ _ _).1 hn⟩
    · exact (hn' _ hn).elim
theorem fit (k : Holding types) : (D.modelWith (D.codeStep O)).Fit gC.log k → (model D.F D.T D.N).Fit gM.log k := by
  simp only [Model.Fit, D.honest_iff O h]
  exact id
theorem protects (s : Bool) (k₀ : Holding types) :
    (D.modelWith (D.codeStep O)).Protects gC.log s k₀ → (model D.F D.T D.N).Protects gM.log s k₀ :=
  fun ⟨b, f⟩ => ⟨D.born O h _ b, fun k r => D.fit O h k (f k (D.reach O h _ _ _ r))⟩
theorem trivial4 (P P' : Party → Request types → Prop) (e : ∀ c r, P' c r → P c r) (k : Holding types) (m : Bytes) :
    (model D.F D.T D.N).Trivial gM.log P' true k m 4 → (D.modelWith (D.codeStep O)).Trivial gC.log P true k m 4 := by
  simp only [Model.Trivial]
  rintro ⟨r, hf, he, hs, hx⟩
  refine ⟨r, hf, D.enough_of O h k _ _ (fun c p => e c r p) he,
    fun c hc hh => e c r (hs c hc ((D.honest_iff O h k c).1 hh)), fun hex c hh ha => ?_⟩
  exact ⟨(hx hex c ((D.honest_iff O h k c).1 hh) ((D.answered_iff O h c r).1 ha)).1, fun e => absurd e (by simp)⟩
theorem new4 (f : Forgery types) (P P' : Party → Request types → Prop) (e : ∀ c r, P' c r → P c r) :
    (D.modelWith (D.codeStep O)).New gC.log P true 4 f → (model D.F D.T D.N).New gM.log P' true 4 f :=
  fun hn k hl ht => hn k (D.line O h _ _ _ hl) (D.trivial4 O h P P' e k f.msg ht)
/-- A party that has finished in the model has finished on the bytes of the same inputs. -/
theorem finished_of (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party) (r : Request types) :
    _root_.Graupel.Finished D.F D.T D.N gM.log y c r →
      D.Finished (D.codeStep O) gC.log (y.1, byParty y.2.1, valuesBytes y.2.2) c r := by
  rintro ⟨⟨a, ha⟩, run, x, x', hs, hn, h2, h3⟩
  obtain ⟨m, m', hb⟩ := h.both c run _ x _ x' h2 h3
  refine ⟨fun e => ?_, run, m, m', D.startedM_of O h c run _ (by simp [dummy]) hs, (h.noted _ _ _).2 hn, hb⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
  have hm : v ∈ entries y.2.2 := List.mem_filterMap.2 ⟨a, List.mem_finRange a, hv⟩
  have := congrArg List.length (List.flatMap_eq_nil_iff.1 e v hm)
  rw [pack_length, List.length_singleton] at this
  revert this; decide +kernel
theorem unsigned (moment : Moment) (f : Forgery types) :
    D.Unsigned (D.codeStep O) moment gC.log f → _root_.Graupel.Unsigned D.F D.T D.N moment gM.log f := by
  cases moment
  · exact fun hn y => D.new4 O h f _ _ (fun c r => (D.released_iff O h y c r).2) (hn y)
  · exact fun hn y => D.new4 O h f _ _ (D.finished_of O h y) (hn _)
omit h in
theorem fixed_forged {S : Scheme types Oracle Oracle.Ans} (M : Model S) (P : Log S → Forgery types → Prop) (f : Forgery types)
    (g : Config S) : Common.fixed O (M.forged 4 P f g) =
      (Common.fixed O (S.verify g.log.pub f.origin.key f.msg f.sig)).map fun b =>
        (b ∧ M.Protects g.log (strictAt 4) f.origin) ∧ P g.log f := by
  simp only [Model.forged, Model.valid, Common.Threshold.Witness.fixed_bind, fixed_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.map]; rfl
omit h in
/-- The goal of the game on the crate's calls implies the model's, on linked states. -/
theorem win_coupled (moment : Moment) (f : Forgery types) (gC : Config (D.schemeWith (D.codeStep O))) (w : Record)
    (gM : Config (scheme D.F D.T D.N)) (h : D.Link O gC w gM) :
    Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed O (D.goal (D.codeStep O) moment f gC))
      (Common.fixed O (_root_.Graupel.goal D.F D.T D.N moment f gM)) := by
  rw [goal, _root_.Graupel.goal, fixed_forged, fixed_forged, h.pub]
  refine Coupled.map ((Coupled.refl _).mono (fun a b e => ?_) le_rfl le_rfl)
  subst e
  exact fun ⟨⟨v, p⟩, n⟩ => ⟨⟨v, D.protects O h _ _ p⟩, D.unsigned O h moment f n⟩
end Deployment
end Refine.Graupel
