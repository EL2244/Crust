import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshBound
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

def rareGPs : (x : Point) → Set x.Ans
  | .inr (.g l _) => {s | l ≠ label "tie" ∧ (Spends s Moulin.P ∨ Spends s q ∨ (l = label "audit" ∧ AuditSpent s))}
  | .inr (.prf _ _ _) => {s | Spends s Moulin.P ∨ Spends s q}
  | _ => ∅

theorem okGPs : (searchOn (G := G) rareGPs).Ok fun _ => ENNReal.ofReal (spentChance Moulin.P + spentChance q + auditChance) := by
  intro _ x
  refine ⟨trivial, ?_⟩
  show (Point.dist x).toOuterMeasure (rareGPs x) ≤ _
  have n1 := spentChance_nonneg Moulin.P
  have n2 := spentChance_nonneg q
  have n3 := auditChance_nonneg
  have sum3 : ENNReal.ofReal (spentChance Moulin.P) + ENNReal.ofReal (spentChance q) + ENNReal.ofReal auditChance =
      ENNReal.ofReal (spentChance Moulin.P + spentChance q + auditChance) := by
    rw [ENNReal.ofReal_add (add_nonneg n1 n2) n3, ENNReal.ofReal_add n1 n2]
  rcases x with (_ | _ | _) | (_ | l | _)
  any_goals simp only [rareGPs, MeasureTheory.measure_empty, zero_le]
  · show (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure _ ≤ _
    have sub : {s : MoulinMajority.Stream | l ≠ label "tie" ∧ (Spends s Moulin.P ∨ Spends s q ∨ (l = label "audit" ∧ AuditSpent s))} ⊆
        {s | Spends s Moulin.P} ∪ {s | Spends s q} ∪ {s | AuditSpent s} := by
      intro s hs; rcases hs.2 with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h.2]
    refine (MeasureTheory.measure_mono sub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    refine (add_le_add (MeasureTheory.measure_union_le _ _) (le_of_eq audit_eq)).trans ?_
    rw [spent_eq, spent_eq, sum3]
  · show (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure _ ≤ _
    refine (MeasureTheory.measure_union_le {s : MoulinMajority.Stream | Spends s Moulin.P} {s | Spends s q}).trans ?_
    rw [spent_eq, spent_eq, ← sum3]
    exact le_self_add

theorem source_ne_tie : label "source" ≠ label "tie" := by decide
theorem bad_iffs (g : Tables) (z : Point) : Bad g z ↔ g.pt z ∈ rareH z ∨ g.pt z ∈ rareGPs z ∨
    ∃ y, z = .inr (.g (label "source") y) ∧ Blank (g.fn (.g (label "source") y)) := by
  rcases z with (y | _ | _) | (_ | ⟨l, y⟩ | _)
  · by_cases hy : y.length = 48
    · simp [Bad, rareH, rareGPs, Tables.pt, hy]
    · simp [Bad, rareH, rareGPs, Tables.pt, hy]
  all_goals try simp [Bad, rareH, rareGPs, Tables.pt]
  constructor
  · rintro ⟨hl, h | h | ⟨hs, hb⟩ | h⟩
    · exact Or.inl ⟨hl, Or.inl h⟩
    · exact Or.inl ⟨hl, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨hs, hs ▸ hb⟩
    · exact Or.inl ⟨hl, Or.inr (Or.inr h)⟩
  · rintro (⟨hl, h | h | h⟩ | ⟨hs, hb⟩)
    · exact ⟨hl, Or.inl h⟩
    · exact ⟨hl, Or.inr (Or.inl h)⟩
    · exact ⟨hl, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨hs ▸ source_ne_tie, Or.inr (Or.inr (Or.inl ⟨hs, hs ▸ hb⟩))⟩

theorem stop_splitS (k : Kit G) (r : Rest) (d : Drawn) :
    Stop (Tables.of k r d) = fun (x : Move G) u h l =>
      Zero x u h l ∨ (((TR d rareH x u h l ∨ TR d rareGPs x u h l) ∨ TB (Tables.of k r d) x u h l) ∨
        CT (Tables.of k r d) x u h l) := by
  have hg := pt_of k r d
  funext x u h l
  apply propext
  simp only [Stop, Zero, TR, CT, TB, bad_iffs, hg]
  constructor
  · rintro ⟨hx, h0 | ⟨z, hz, hb | hb | ⟨y, rfl, hb⟩⟩ | hc⟩
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hx, z, hz, hb⟩)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hx, z, hz, hb⟩)))
    · exact Or.inr (Or.inl (Or.inr ⟨hx, y, hz, hb⟩))
    · exact Or.inr (Or.inr ⟨hx, hc⟩)
  · rintro (⟨hx, h0⟩ | ((⟨hx, z, hz, hb⟩ | ⟨hx, z, hz, hb⟩) | ⟨hx, y, hy, hb⟩) | ⟨hx, hc⟩)
    exacts [⟨hx, Or.inl h0⟩, ⟨hx, Or.inr (Or.inl ⟨z, hz, Or.inl hb⟩)⟩, ⟨hx, Or.inr (Or.inl ⟨z, hz, Or.inr (Or.inl hb)⟩)⟩,
      ⟨hx, Or.inr (Or.inl ⟨_, hy, Or.inr (Or.inr ⟨y, rfl, hb⟩)⟩)⟩, ⟨hx, Or.inr (Or.inr hc)⟩]

theorem marked_splitS (k : Kit G) (r : Rest) (d : Drawn) (B : Fed G α) (p : Prog (Move G) Move.Reply α) (M : ℕ)
    (hp : Law.Calls (fun x => !x.isOra) p M) (t : B.σ) (hist : List Point) :
    B.marked (Tables.of k r d) (Stop (Tables.of k r d)) p t false hist ≤ M * ENNReal.ofReal (3 / 2 ^ 512) +
      (((B.marked (Tables.of k r d) (TR d rareH) p t false hist + B.marked (Tables.of k r d) (TR d rareGPs) p t false hist) +
        B.marked (Tables.of k r d) (TB (Tables.of k r d)) p t false hist) +
        B.marked (Tables.of k r d) (CT (Tables.of k r d)) p t false hist) := by
  rw [stop_splitS]
  refine (marked_or B _ Zero _ p t false false hist).trans (add_le_add (marked_zero B _ p M hp t hist) ?_)
  refine (marked_or B _ _ (CT (Tables.of k r d)) p t false false hist).trans (add_le_add ?_ le_rfl)
  refine (marked_or B _ _ (TB (Tables.of k r d)) p t false false hist).trans (add_le_add ?_ le_rfl)
  exact marked_or B _ (TR d rareH) (TR d rareGPs) p t false false hist

theorem tsum_four {X Y : Type} (p : PMF X) (q : X → PMF Y) (c : ℝ≥0∞) (a b e f : X → Y → ℝ≥0∞) :
    ∑' s, p s * ∑' t, q s t * (c + (((a s t + b s t) + e s t) + f s t)) =
      c + (((∑' s, p s * ∑' t, q s t * a s t + ∑' s, p s * ∑' t, q s t * b s t) + ∑' s, p s * ∑' t, q s t * e s t) +
        ∑' s, p s * ∑' t, q s t * f s t) := by
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem stop_boundS (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hI : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (hS : P.Sourced Inv src) (r : Rest) (A : Attacker G α)
    (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) :
    upperE (fun d => (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) ≤
      ENNReal.ofReal (stops v M + clashes k) := by
  have hP : P.Counted := ⟨Inv, hI⟩
  set z := ENNReal.ofReal (3 / 2 ^ 512)
  set Pc := (PMF.uniformOfFintype (Party G → Dig)).toOuterMeasure {s | Clash k s}
  let F (R : (x : Point) → Set x.Ans) (d : Drawn) : ℝ≥0∞ := fixed (gS d) (searchProg k P A R) true
  have hF (R : (x : Point) → Set x.Ans) : Measurable (F R) := by
    have e : F R = (fun g => fixed g (searchProg k P A R) true) ∘
        MeasurableEquiv.piCongrLeft (fun c => Search.Both Nothing Point.Ans c) toS := by
      funext d
      show fixed (gS d) _ true = fixed (MeasurableEquiv.piCongrLeft (fun c => Search.Both Nothing Point.Ans c) toS
        (d : (i : Point) → Search.Both Nothing Point.Ans (toS i))) _ true
      rw [gS_eq]
    rw [e]; exact (fixed_true_measurable _).comp (MeasurableEquiv.measurable _)
  obtain ⟨C, hCm, hC, hCi⟩ := collide_le k P hP r A v M hv hM
  obtain ⟨Bf, hBm, hB, hBi⟩ := blankB_le k P Inv hI src hS r A v M hv hM
  have point : ∀ d, (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true} ≤
      Pc + (M * z + (((F rareH d + F rareGPs d) + Bf d) + C d)) := by
    intro d
    rw [play_mark]
    calc _ ≤ ∑' s, PMF.uniformOfFintype (Party G → Dig) s * (Set.indicator {s | Clash k s} 1 s +
          ∑' t, (P.toFed.first (Tables.of k r d) s) t *
          (M * z + (((P.toFed.marked (Tables.of k r d) (TR d rareH) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 +
            P.toFed.marked (Tables.of k r d) (TR d rareGPs) (A fun j => (k.K.gen (s j)).1) t.1 false t.2) +
            P.toFed.marked (Tables.of k r d) (TB (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2) +
            P.toFed.marked (Tables.of k r d) (CT (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2))) :=
          ENNReal.tsum_le_tsum fun s => by
            gcongr
            by_cases hc : Clash k s
            · simp only [decide_eq_true hc, marked_true, mul_one, PMF.tsum_coe]
              rw [Set.indicator_of_mem (show s ∈ {s | Clash k s} from hc), Pi.one_apply]
              exact le_self_add
            · simp only [decide_eq_false hc]
              refine le_trans ?_ le_add_self
              exact ENNReal.tsum_le_tsum fun t => by gcongr; exact marked_splitS k r d _ _ M (hM _) t.1 t.2
      _ = Pc + ∑' s, PMF.uniformOfFintype (Party G → Dig) s * ∑' t, (P.toFed.first (Tables.of k r d) s) t *
          (M * z + (((P.toFed.marked (Tables.of k r d) (TR d rareH) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 +
            P.toFed.marked (Tables.of k r d) (TR d rareGPs) (A fun j => (k.K.gen (s j)).1) t.1 false t.2) +
            P.toFed.marked (Tables.of k r d) (TB (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2) +
            P.toFed.marked (Tables.of k r d) (CT (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2)) := by
          simp only [mul_add, ENNReal.tsum_add]
          refine congrArg₂ _ ?_ rfl
          show _ = (PMF.uniformOfFintype (Party G → Dig)).toOuterMeasure {s | Clash k s}
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun s => ?_
          by_cases hc : s ∈ {s | Clash k s}
          · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, Pi.one_apply, mul_one]
          · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc, mul_zero]
      _ ≤ _ := by
          rw [tsum_four, rare_at k P hP r d A rareH, rare_at k P hP r d A rareGPs]
          exact add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add le_rfl (hB d)) (hC d)))
  have u : upperE (fun d => (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) ≤
      ∫⁻ d, (Pc + (M * z + (((F rareH d + F rareGPs d) + Bf d) + C d))) ∂Drawn.dist :=
    iInf_le_of_le _ (iInf_le_of_le (measurable_const.add (measurable_const.add ((((hF rareH).add (hF rareGPs)).add hBm).add hCm)))
      (iInf_le_of_le point le_rfl))
  refine u.trans ?_
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  have hHG : Measurable fun a => F rareH a + F rareGPs a := (hF rareH).add (hF rareGPs)
  have hHGB : Measurable fun a => (F rareH a + F rareGPs a) + Bf a := hHG.add hBm
  rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
    lintegral_add_left (f := fun a => (F rareH a + F rareGPs a) + Bf a) hHGB,
    lintegral_add_left (f := fun a => F rareH a + F rareGPs a) hHG,
    lintegral_add_left (hF rareH), lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  rw [ENNReal.ofReal_add (stops_nonneg v M) (clashes_nonneg k), add_comm (ENNReal.ofReal (stops v M))]
  refine add_le_add (clash_le k) ?_
  simp only [F]
  rw [← search_mean, ← search_mean]
  have n1 := spentChance_nonneg Moulin.P
  have n2 := spentChance_nonneg q
  have n3 := auditChance_nonneg
  have n4 := ballChance_nonneg
  have sH := search_le k P hP A v M hv hM rareH ballChance n4 okH
  have sGP := search_le k P hP A v M hv hM rareGPs _ (add_nonneg (add_nonneg n1 n2) n3) okGPs
  refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add sH sGP) hBi) hCi)).trans ?_
  set n := calls (sent M)
  set eH := v.search 2 n ballChance
  set eGP := v.search 2 n (spentChance Moulin.P + spentChance q + auditChance)
  set eC := max 0 (v.collide 2 n (1 / 2 ^ 512))
  have hst : stops v M = max 0 eGP + max 0 eH + eC + M * (3 / 2 ^ 512) + blankB v M := rfl
  have hz : (M : ℝ≥0∞) * z = ENNReal.ofReal (M * (3 / 2 ^ 512)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hC0 : (0 : ℝ) ≤ eC := le_max_left _ _
  have hb0 := blankB_nonneg v M
  calc (M : ℝ≥0∞) * z + (((ENNReal.ofReal eH + ENNReal.ofReal eGP) + ENNReal.ofReal (blankB v M)) + ENNReal.ofReal eC)
      ≤ ENNReal.ofReal (M * (3 / 2 ^ 512)) + (((ENNReal.ofReal (max 0 eH) + ENNReal.ofReal (max 0 eGP)) +
          ENNReal.ofReal (blankB v M)) + ENNReal.ofReal eC) := by
        rw [hz]; gcongr <;> exact le_max_right _ _
    _ = ENNReal.ofReal (M * (3 / 2 ^ 512) + (((max 0 eH + max 0 eGP) + blankB v M) + eC)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hC0,
          ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
    _ ≤ ENNReal.ofReal (stops v M) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hst]
        linarith

def ProgFed.CountedSourced (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) : Prop :=
  ∃ Inv, P.CountedBy Inv ∧ P.Sourced Inv src
theorem stop_boundCS (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (hCS : P.CountedSourced src) (r : Rest) (A : Attacker G α) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A)
    (hM : Sends Move.isOra A M) :
    upperE (fun d => (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) ≤
      ENNReal.ofReal (stops v M + clashes k) :=
  hCS.elim fun Inv h => stop_boundS k P Inv h.1 src h.2 r A v M hv hM

def ProgFed.SourcedCounted (P : ProgFed G α) : Prop := ∃ src, P.CountedSourced src
theorem stop_boundSC (k : Kit G) (P : ProgFed G α) (hSC : P.SourcedCounted) (r : Rest) (A : Attacker G α) (v : Gains)
    (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) :
    upperE (fun d => (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) ≤
      ENNReal.ofReal (stops v M + clashes k) :=
  hSC.elim fun src h => stop_boundCS k P src h r A v M hv hM
end Refine.MoulinMajorityFull
