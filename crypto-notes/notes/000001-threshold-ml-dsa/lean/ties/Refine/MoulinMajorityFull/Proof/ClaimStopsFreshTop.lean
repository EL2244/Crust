import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshNew
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshRun
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshSets
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshWorld
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def hostN (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (x : Frame (Move G) α)
    (s : (Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream)) :
    PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × ((Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream))) :=
  (lawWith FH (Common.down Point.dist ((toFresh k P src).answer x s.1) s.2.1) s.2.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2, r.2))

theorem supp_state {δ σ' : Type} (q : Prog FAll FAns γ) (g : γ → δ × σ') (st : σ') (hg : ∀ c, (g c).2 = st) (T' : Side Point.Ans)
    (T : Bytes → Option MoulinMajority.Stream) : ∀ r ∈ (lawWith FH (Common.down Point.dist (g <$> q) T') T).support, r.1.1.2 = st := by
  intro r hr
  rw [down_map, distWith_map, PMF.support_map] at hr
  obtain ⟨r0, _, e⟩ := hr
  subst e
  exact hg _

theorem hostN_ora (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (y : Move G) (s : (Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream)) (hy : y.isOra = true) :
    ∀ r ∈ (hostN k P src (.call y) s).support, r.2.1 = s.1 := by
  intro r hr
  simp only [hostN, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r0, h0, e⟩ := hr
  subst e
  obtain ⟨f, _, hf⟩ := pointwise_toFresh k P hP src (.call y) s.1 hy
  rw [hf] at h0
  exact supp_state f (fun x => (x, s.1)) s.1 (fun _ => rfl) _ _ r0 h0

theorem hostN_fin (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (a : α)
    (s : (Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream)) :
    ∀ r ∈ (hostN k P src (.finish a) s).support, r.1 = s.1.2 := by
  intro r hr
  simp only [hostN, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r0, h0, e⟩ := hr
  subst e
  change r0 ∈ (lawWith FH (Common.down Point.dist (pure (s.1.2, s.1)) s.2.1) s.2.2).support at h0
  simp only [pure, Common.down, lawWith, PMF.support_pure] at h0
  subst h0
  rfl

theorem marks_src {P : ProgFed G α} (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (y : Move G) (t : P.σ)
    (u : Fin 3 → Sixty) : ∀ w : Point,
    (isSource w && !decide (∃ x ∈ (src y t u).filterMap srcInput, w = .inr (.g (label "source") x))) = true →
      (isSource w && !decide (w ∈ src y t u)) = true := by
  intro w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hw ⊢
  refine ⟨hw.1, fun hm => hw.2 ?_⟩
  rcases w with w | ((x) | ⟨l, x⟩ | ⟨key, l, x⟩)
  all_goals simp only [isSource, reduceCtorEq, decide_eq_true_eq] at hw
  all_goals first
    | exact hw.1.elim
    | (obtain ⟨hl, -⟩ := hw
       subst hl
       exact ⟨x, List.mem_filterMap.2 ⟨_, hm, (srcInput_eq x _).2 rfl⟩, rfl⟩)

theorem hostN_msg (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (hS : P.Sourced Inv src) (y : Move G)
    (s : (Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream)) (hy : y.isOra = false)
    (hs : ∀ t, s.1.1 = some t → Inv t) (hf : s.1.2 = false) :
    (hostN k P src (.call y) s).toOuterMeasure {r | r.2.1.2 = true} ≤ (2 ^ 43 : ℕ) * ρB ∧
      ∀ r ∈ (hostN k P src (.call y) s).support, ∀ t, r.2.1.1 = some t → Inv t := by
  obtain ⟨⟨_ | t, b⟩, T', T⟩ := s
  · simp only at hf
    subst hf
    have hst : ∀ r ∈ (hostN k P src (.call y) ((none, false), T', T)).support, r.2.1 = (none, false) := by
      intro r hr
      simp only [hostN, PMF.support_map, Set.mem_image] at hr
      obtain ⟨r0, h0, e⟩ := hr
      subst e
      exact supp_state (idleF y) (fun x => (x, (none, false))) (none, false) (fun _ => rfl) _ _ r0 h0
    refine ⟨?_, fun r hr t ht => by rw [hst r hr] at ht; exact absurd ht (by simp)⟩
    have h0 : (hostN k P src (.call y) ((none, false), T', T)).toOuterMeasure {r | r.2.1.2 = true} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff]
      refine Set.disjoint_left.2 fun r hr hr' => ?_
      simp only [Set.mem_ofPred_eq, hst r hr] at hr'
      exact absurd hr' (by simp)
    rw [h0]
    exact bot_le
  · simp only at hf hs
    subst hf
    have ht : Inv t := hs t rfl
    have hsupp : ∀ z ∈ (setDist src y t).support, z.1 = (src y t z.2).filterMap srcInput := by
      intro z hz
      simp only [setDist, PMF.support_map, Set.mem_image] at hz
      obtain ⟨u, _, e⟩ := hz
      subst e
      rfl
    unfold hostN
    simp only
    rw [answer_msgF k P src false hy]
    simp only [Common.down, lawWith, FH, Quantum.freshHost, PMF.bind_map]
    constructor
    · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_pmf_le _ _ _ fun z hz => ?_
      simp only [Function.comp_apply]
      erw [down_map, distWith_map, PMF.toOuterMeasure_map_apply]
      have hS' := calls_marks (marks_src src y t z.2) _ 0 (hS.reads y z.2 t hy ht)
      rw [← hsupp z hz] at hS'
      have hfr := flag_fresh (P.step y z.2 t) (2 ^ 43) z.1 (calls_of_spends _ _ (hP.step y z.2 t hy ht)) hS' T'
        (fun x => if True ∧ x ∈ z.1 then none else T x) (fun x hx v hv => by simp only [true_and, hx, if_true, reduceCtorEq] at hv)
      refine le_of_eq_of_le ?_ hfr
      congr 1
    · intro r hr t' ht'
      simp only [PMF.support_map, PMF.support_bind, Set.mem_image, Set.mem_iUnion] at hr
      obtain ⟨r1, ⟨z, hz, h1⟩, e⟩ := hr
      subst e
      simp only [Function.comp_apply] at h1
      erw [down_map, distWith_map, PMF.support_map] at h1
      obtain ⟨r0, h0, e0⟩ := h1
      subst e0
      have hq := supp_readFlag (Q := fun b => Inv b.2) (P.step y z.2 t) (2 ^ 43) (hP.step y z.2 t hy ht) T' _ r0 h0
      simp only [Option.some.injEq] at ht'
      exact ht' ▸ hq

theorem hostN_start (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (s : (Option P.σ × Bool) × Side Point.Ans × (Bytes → Option MoulinMajority.Stream))
    (hf : s.1.2 = false) :
    ∀ r ∈ (hostN k P src .start s).support, (∀ t, r.2.1.1 = some t → Inv t) ∧ r.2.1.2 = false := by
  intro r hr
  simp only [hostN, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r1, h1, e⟩ := hr
  subst e
  change r1 ∈ (lawWith FH (Common.down Point.dist (Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun w =>
    (fun t => (fun j => (k.K.gen (w j)).1, (some t, s.1.2))) <$> readF (P.first w)) s.2.1) s.2.2).support at h1
  simp only [Common.down, lawWith] at h1
  erw [PMF.mem_support_bind_iff] at h1
  obtain ⟨w, _, h1⟩ := h1
  erw [down_map, distWith_map, PMF.mem_support_map_iff] at h1
  obtain ⟨r0, h0, e0⟩ := h1
  subst e0
  refine ⟨fun t ht => ?_, hf⟩
  have hq := supp_readF (Q := Inv) (P.first w) (2 ^ 43) (hP.first w) s.2.1 s.2.2 r0 h0
  simp only [Option.some.injEq] at ht
  exact ht ▸ hq

theorem fresh_new_le (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (hS : P.Sourced Inv src) (A : Attacker G α) (M : ℕ)
    (hM : Sends Move.isOra A M) :
    ReprogramMany.law true ((toFresh k P src).run (framed A)) (fun _ => none) true ≤ M * ((2 ^ 43 : ℕ) * ρB) := by
  rw [Quantum.fresh_eq_law, Relay.run_eq, dist_go]
  rw [PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  change (lawWith (hostN k P src) (framed A) ((none, false), fun _ => none, fun _ => none)).toOuterMeasure _ ≤ _
  change ((hostN k P src .start ((none, false), fun _ => none, fun _ => none)).bind fun r =>
    lawWith (hostN k P src) (servedQ (A r.1)) r.2).toOuterMeasure _ ≤ _
  erw [PMF.toOuterMeasure_bind_apply]
  refine tsum_pmf_le _ _ _ fun r hr => ?_
  obtain ⟨g1, g2⟩ := hostN_start k P Inv hP src _ rfl r hr
  refine le_of_eq_of_le ?_ (flag_run (hostN k P src) (fun s => s.1.2) (fun s => ∀ t, s.1.1 = some t → Inv t)
    ((2 ^ 43 : ℕ) * ρB) (fun y s hy hs r hr => by
      have e := hostN_ora k P ⟨Inv, hP⟩ src y s hy r hr
      exact ⟨fun t ht => hs t (by rw [← e]; exact ht), by rw [e]⟩) (fun y s hy hs hf => hostN_msg k P Inv hP src hS y s hy hs hf)
    (fun a s r hr => hostN_fin k P src a s r hr) (A r.1) M (hM r.1) r.2 g1 g2)
  rfl
end Refine.MoulinMajorityFull
