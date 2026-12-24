import Stateless.Steps.Proof.Realizes.HopOneCoins
/-! # An honest proof under a hidden salt

The prover's chain runs in step with the simulator's for each pad, so the pad may be drawn after the points. It is then tied to
the second verifier's first value by a bijection, and the test gives the second value. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64 Stream LevelVals FinalPair dealer_nodes_injOn dealer_point_not_node)
open Nunatak.Engine.Check.Field (level pair₁ pair₂ test)
open Nunatak.Engine.Tools (replay Extends extends_refl replayRecords)

variable {P : Setup} {J : Party} {held : Held P} {Cl : Table P → B64 → Inst P → Prop}

/-! ## The pad and the second verifier's first value -/
/-- The second verifier's first value on the pad `pv`. -/
def valueAt (T₂ : Side) (pts : Fin 5 → P.F.E) (pv : P.F.E) : P.F.E := (pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 0 0 pv pts).1
theorem pair₂_value (T₂ : Side) (w : ℕ → P.F.E) (ms : Levels P) (pv : P.F.E) (pts : Fin 5 → P.F.E) :
    (pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 w ms pv pts).1 = valueAt T₂ pts pv := by
  simp only [valueAt, pair₂, Nunatak.Engine.Check.pair₂_fst]
theorem padFor_valueAt {T₂ : Side} (hF : T₂.1.sum ≤ 2 ^ 20) (pts : Fin 5 → P.F.Point) (pv : P.F.E) :
    padFor T₂ (fun i => (pts i).1) (valueAt T₂ (fun i => (pts i).1) pv) = pv := by
  have hW : 2 * Nunatak.Engine.Check.width T₂.1.sum 4 < 2 ^ 16 := (sizes_of_le hF).2.1 4 (by simp)
  have hA := Nunatak.Engine.Check.lag_zero_ne _ (dealer_nodes_injOn P.F) (b := Nunatak.Engine.Check.width T₂.1.sum 4) (by omega)
    (dealer_point_not_node P.F (pts 4))
  simp only [padFor, valueAt, pair₂, Nunatak.Engine.Check.pair₂_fst]
  field_simp
  ring
theorem unif_valueAt {T₂ : Side} (hF : T₂.1.sum ≤ 2 ^ 20) (pts : Fin 5 → P.F.Point) :
    (unif P.F.E).map (valueAt T₂ fun i => (pts i).1) = unif P.F.E :=
  unif_map_equiv (Equiv.ofBijective _ (LeftInverse.injective (padFor_valueAt hF pts)).bijective_of_finite)

/-! ## The two programs -/
/-- The hook of `ahead`. -/
abbrev plainHook (J : Party) (held : Held P) : Hook P (Plain P) (Plain.Reply P) Unit := bare (along plainRo) (plainDraw J held)
/-- The proof that the simulator keeps, from its coins and its last draw. -/
def proofOne (held : Held P) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) (c : B64 × (ℕ → P.F.E) × (Fin 5 → P.F.Point))
    (vh : P.F.E) : Proof P :=
  let pts := fun i => (c.2.2 i).1
  let a := pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 c.2.1 (held (.proofOne k₁ VP)) pts
  ⟨k₁, k₂, V₀, T₁, T₂, honest T₁ T₂ (held (.proofOne k₁ VP)) (padFor T₂ pts vh) c.2.1 pts, (c.1, pts), (vh, a.1 * vh - a.2)⟩
variable {k₁ k₂ : KeyName} {V₀ VP : B64} {T₁ T₂ : Side}
theorem simOne_eq : simOne held k₁ k₂ V₀ VP T₁ T₂ = cell (.salt (k₂, V₀)) >>= fun _ => coinsOne held VP >>= fun c =>
    proofOne held k₁ k₂ V₀ VP T₁ T₂ c <$> pt (.vh VP) := by
  have e : (each 5 fun i => (do let h ← pt (.hs VP i.succ); Subtype.val <$> pub (.point h) : OnBase P P.F.E)) =
      (fun v i => (v i).1) <$> each 5 (levOne VP) := by
    rw [← each_map (levOne VP) fun _ => Subtype.val]
    exact congrArg _ (funext fun i => (map_bind Subtype.val (pt (.hs VP i.succ)) fun h => pub (.point h)).symm)
  simp only [simOne, coinsOne, e, bind_assoc, pure_bind, ← bind_pure_comp]
  rfl
theorem proveD_eq (h₁ : k₁.HeldBy J) (h₂ : ¬ k₂.HeldBy J) : onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂) =
    plainDraw J held (.salt k₂ V₀) >>= fun s => call (R := Plain.Reply P) (.inr (.proofTwo k₂ VP)) >>= fun pv =>
      (fun z => (z.1, z.2.1)) <$> chain (plainHook J held) s VP (honest T₁ T₂ (held (.proofOne k₁ VP)) pv) := by
  simp only [onPlain, Core.run, prove, bare, plainDraw_held (x := .proofOne k₁ VP) h₁, plainDraw_hidden (x := .proofTwo k₂ VP) h₂,
    pure_bind, ← bind_pure_comp]
/-- A table that holds the salt, the pad and the chain fixes the kept proof. -/
theorem replays_one (h₁ : k₁.HeldBy J) (h₂ : ¬ k₂.HeldBy J) (hF : Fine T₁ T₂) (hH : Holds T₁ T₂) {T : PTab P} {s : B32} {pv : P.F.E}
    {c : B64 × (ℕ → P.F.E) × (Fin 5 → P.F.Point)} {ms : Levels P} (hs : T (.inr (.salt k₂ V₀)) = some s)
    (hp : T (.inr (.proofTwo k₂ VP)) = some pv)
    (hc : replay T (chain (plainHook J held) s VP (honest T₁ T₂ (held (.proofOne k₁ VP)) pv)) =
      some (ms, (c.1, fun i => (c.2.2 i).1), c.2.1)) :
    let ρ := proofOne held k₁ k₂ V₀ VP T₁ T₂ c (valueAt T₂ (fun i => (c.2.2 i).1) pv)
    ms = ρ.ms ∧ Replays J held T VP ρ := by
  intro ρ
  obtain ⟨-, again, hm, -⟩ := replay_chain (causal_honest _ _ _ _) hc
  have em : ms = ρ.ms := by
    simp only [ρ, proofOne, padFor_valueAt (hF.1 ▸ hF.2.1) c.2.2]; exact hm
  have es : replay T (plainDraw J held (.salt k₂ V₀)) = some s := by rwa [plainDraw_hidden (x := .salt k₂ V₀) h₂, replay_call]
  refine ⟨em, ?_, fun k => absurd h₁ k, fun _ => ?_⟩
  · show replay T (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) = _
    rw [proveD_eq h₁ h₂]
    refine replay_bind_some.2 ⟨s, es, replay_bind_some.2 ⟨pv, by rwa [replay_call], ?_⟩⟩
    rw [replay_map, hc, ← em]; rfl
  · rw [← em]
    refine replay_bind_some.2 ⟨s, es, replay_bind_some.2 ⟨pv, ?_, replay_bind_some.2 ⟨_, again, ?_⟩⟩⟩
    · show replay T (plainDraw J held (.proofTwo k₂ VP)) = _
      rwa [plainDraw_hidden (x := .proofTwo k₂ VP) h₂, replay_call]
    · have t := honest_test hF hH (held (.proofOne k₁ VP)) pv c.2.1 fun i => (c.2.2 i).1
      have hm' : ms = honest T₁ T₂ (held (.proofOne k₁ VP)) pv c.2.1 fun i => (c.2.2 i).1 := hm
      rw [← hm'] at t
      have v := pair₂_value T₂ c.2.1 ms pv fun i => (c.2.2 i).1
      refine congrArg some (Prod.ext (Prod.ext v ?_) rfl)
      show (pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 c.2.1 ms pv fun i => (c.2.2 i).1).2 = _ * valueAt T₂ _ pv - _
      rw [← v]
      exact eq_sub_of_add_eq' (Eq.symm t)

theorem inMem_one (g : Mem P) (nm : Salt) (ρ : Proof P) : InMem (· = .proof VP) g (kept (salted g VP nm) VP ρ) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨by simp [kept, salted], rfl⟩, fun V n => ?_⟩
  have : V ≠ VP := fun e => n (e ▸ rfl)
  simp [kept, salted, this]

/-- The end of the simulator's run, from its coins and its last draw. -/
def endOne (Cl : Table P → B64 → Inst P → Prop) (held : Held P) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side)
    (c : (B64 × (ℕ → P.F.E) × (Fin 5 → P.F.Point)) × Tabs P) (vh : P.F.E) : Proof P × Tabs P :=
  (proofOne held k₁ k₂ V₀ VP T₁ T₂ c.1 vh, after Cl c.2 (.vh VP) vh (put c.2.T (.vh VP) vh))
/-- The last draw, as the image of a pad that is drawn first. -/
theorem pad_first (hF : Fine T₁ T₂) {β : Tabs P} (hv : β.T (.vh VP) = none) :
    lawWith (base Cl) (coinsOne held VP >>= fun c => proofOne held k₁ k₂ V₀ VP T₁ T₂ c <$> pt (.vh VP)) β =
      (unif P.F.E).bind fun pv => (lawWith (base Cl) (coinsOne held VP) β).map fun c =>
        endOne Cl held k₁ k₂ V₀ VP T₁ T₂ c (valueAt T₂ (fun i => (c.1.2.2 i).1) pv) := by
  rw [lawWith_seq]
  refine Eq.trans (bind_congr_support _ fun c hc => ?_) (PMF.bind_comm _ _ fun c pv =>
    PMF.pure (endOne Cl held k₁ k₂ V₀ VP T₁ T₂ c (valueAt T₂ (fun i => (c.1.2.2 i).1) pv)))
  rw [lawWith_map, pt_new Cl rfl ((spares_coins held VP β c hc).2.trans hv), PMF.map_comp]
  show (unif P.F.E).map (endOne Cl held k₁ k₂ V₀ VP T₁ T₂ c) = (unif P.F.E).map fun pv =>
    endOne Cl held k₁ k₂ V₀ VP T₁ T₂ c (valueAt T₂ (fun i => (c.1.2.2 i).1) pv)
  conv_lhs => rw [← unif_valueAt (hF.1 ▸ hF.2.1) c.1.2.2, PMF.map_comp]
  rfl
/-- The invariant after both runs. -/
theorem tied_end (h₁ : k₁.HeldBy J) (h₂ : ¬ k₂.HeldBy J) (hF : Fine T₁ T₂) (hH : Holds T₁ T₂) {T T' : PTab P} {g : Mem P}
    {β β' : Tabs P} (h : Tied J held T (g, β)) (u : Unproved T (g, β) VP) {s : B32} (hs : T (.inr (.salt k₂ V₀)) = some s) {pv : P.F.E}
    {ms : Levels P} {c : B64 × (ℕ → P.F.E) × (Fin 5 → P.F.Point)}
    (hz : ((ms, (c.1, fun i => (c.2.2 i).1), c.2.1), T') ∈ (lawWith (ro (Plain.law P))
      (chain (plainHook J held) s VP (honest T₁ T₂ (held (.proofOne k₁ VP)) pv)) (put T (.inr (.proofTwo k₂ VP)) pv)).support)
    (hc : (c, β') ∈ (lawWith (base Cl) (coinsOne held VP) β).support)
    (hp : Pub (salted g VP (k₂, V₀)).1.names (pubOf T') β'.T β'.C) :
    let r := endOne Cl held k₁ k₂ V₀ VP T₁ T₂ (c, β') (valueAt T₂ (fun i => (c.2.2 i).1) pv)
    ms = r.1.ms ∧ Tied J held T' (kept (salted g VP (k₂, V₀)) VP r.1, r.2) := by
  intro r
  have hz' := hz
  rw [chain_via held _ s VP (causal_honest _ _ _ _)] at hz'
  have a : InPlain (· = .proof VP) (put T (.inr (.proofTwo k₂ VP)) pv) T' := plain_in _ _ _ hz'
  have a₀ : InPlain (· = .proof VP) T (put T (.inr (.proofTwo k₂ VP)) pv) := .draw (u.two k₂) (by rfl) pv
  obtain ⟨em, rp⟩ := replays_one h₁ h₂ hF hH ((a₀.trans a).ext _ _ hs) (a.ext _ _ (put_self ..))
    (replayRecords _ _ _ (noDraw_chain noDraw_plainRo _ _ (causal_honest _ _ _ _)) _ hz)
  obtain ⟨b, hv⟩ := spares_coins held VP β _ hc
  have hv' : β'.T (.vh VP) = none := hv.trans u.vh
  have b' : InTabs (· = .proof VP) β' r.2 := .pt hv' (fun _ e => (Option.some.inj e).symm) _ _
  refine ⟨em, h.one (.proof VP) (a₀.trans a) (b.trans b') (inMem_one g _ _)
    (hp.more (fun _ _ => id) b'.extT b'.extC fun x _ => ⟨rfl, put_ne β'.T (z := .vh VP) (by simp) _⟩) ⟨fun e => ?_, fun ρ e => ?_⟩⟩
  · simp [kept] at e
  · simp only [kept, update_self, Option.some.injEq] at e
    exact e ▸ rp
/-- After the salt. -/
theorem one_salted (h₁ : k₁.HeldBy J) (h₂ : ¬ k₂.HeldBy J) (hF : Fine T₁ T₂) (hH : Holds T₁ T₂) {T : PTab P} {g : Mem P}
    {β : Tabs P} (h : Tied J held T (g, β)) (hp : g.2.prf VP = none) {s : B32} (hs : T (.inr (.salt k₂ V₀)) = some s)
    (hC : β.C (.salt (k₂, V₀)) = some s) :
    Cp (fun r r' => St.Dead (kept (salted g VP (k₂, V₀)) VP r'.1, r'.2) ∨
        (r.1 = (r'.1.ms, r'.1.c) ∧ Tied J held r.2 (kept (salted g VP (k₂, V₀)) VP r'.1, r'.2)))
      (lawWith (ro (Plain.law P)) (call (R := Plain.Reply P) (.inr (.proofTwo k₂ VP)) >>= fun pv =>
        (fun z => (z.1, z.2.1)) <$> chain (plainHook J held) s VP (honest T₁ T₂ (held (.proofOne k₁ VP)) pv)) T)
      (lawWith (base Cl) (coinsOne held VP >>= fun c => proofOne held k₁ k₂ V₀ VP T₁ T₂ c <$> pt (.vh VP)) β) := by
  have u := (h.piece (.proof VP)).1 hp
  have hN : (salted g VP (k₂, V₀)).1.names (.inr VP) = some (k₂, V₀) := by simp [salted]
  have le : Salts.Le g.1.names (salted g VP (k₂, V₀)).1.names := Salts.le_update u.names _
  by_cases hit : β.T (.pub (.start s VP)) = none
  swap
  · refine Cp.right _ fun r hr _ => .inl (.inr (.inr (.inl ?_)))
    have b := base_le Cl _ β r hr
    exact ⟨s, _, b.C _ _ hC, .inr (.inl ⟨VP, ne_none_of_extends b.T hit, hN⟩)⟩
  have hU : pubOf T (.start s VP) = none := by
    refine (h.pub _ ?_).trans hit
    rintro ⟨_, _, -, ⟨_, _, _, e, -⟩ | ⟨_, e, e'⟩ | ⟨_, _, _, _, e, -⟩⟩
    · exact nomatch e
    · cases e; exact nomatch u.names.symm.trans e'
    · exact nomatch e
  have hpub := h.pub.more le (extends_refl _) (extends_refl _) fun _ _ => ⟨rfl, rfl⟩
  rw [pad_first hF u.vh, lawWith_call_seq, ro_new _ (u.two k₂), PMF.bind_map]
  refine Cp.binds _ fun pv => ?_
  rw [Function.comp_apply, lawWith_map]
  refine Coupled.map ?_
  have run := coins_run (Cl := Cl) hN hC held (causal_honest T₁ T₂ (held (.proofOne k₁ VP)) pv) hpub rfl hU u.hs
  rw [← pubOf_draw T (.proofTwo k₂ VP) pv, ← plain_pub] at run
  have run' := run.of_map_left
  rw [show along plainRo = (plainHook J held).ro from rfl, ← chain_via held _ s VP (causal_honest _ _ _ _)] at run'
  refine run'.weaken fun z hz c hc e => ?_
  rcases e with e | ⟨e, hp'⟩
  · exact .inl (.inr (.inl (.inl e)))
  obtain ⟨⟨ms, z⟩, T'⟩ := z
  obtain ⟨c, β'⟩ := c
  dsimp only at e hp' ⊢
  subst e
  have := tied_end h₁ h₂ hF hH h u hs hz hc hp'
  exact .inr ⟨Prod.ext this.1 rfl, this.2⟩

theorem oneTied : OneTied := by
  intro P J held Cl k₁ k₂ V₀ VP T₁ T₂ T₀ g β₀ h₁ h₂ hF hH h₀ hp
  rw [simOne_eq, proveD_eq h₁ h₂, lawWith_seq, lawWith_seq]
  exact (salt_tied Cl h₂ V₀ h₀).bind fun _ _ _ _ e => one_salted h₁ h₂ hF hH e.2.1 hp e.2.2.1 e.2.2.2
end Stateless.Steps.Ops.Hop
