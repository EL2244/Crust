import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.BaseMean
import Common.OracleGames.Proof.DenseTop
import Common.Prog
/-! # Each law is near an image of a uniform law on a finite type

A program reaches countably many points inside the supports. So the errors of the laws at these points can have a small
sum, and that sum bounds the change of each chance. -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- The points that p can call, on draws and answers inside the supports. -/
def reach (μ : (x : X) → PMF (Y x)) : Prog (Bit X) (Bit.Reply Y) α → Set X
  | .ret _ => ∅
  | .draw q k => ⋃ b ∈ q.support, reach μ (k b)
  | .ask c k => insert c.1.point (⋃ y ∈ (μ c.1.point).support, reach μ (k y))
theorem reach_countable (μ : (x : X) → PMF (Y x)) (p : Prog (Bit X) (Bit.Reply Y) α) : (reach μ p).Countable := by
  induction p with
  | ret a => exact Set.countable_empty
  | draw q k ih => exact q.support_countable.biUnion fun b _ => ih b
  | ask c k ih => exact ((μ c.1.point).support_countable.biUnion fun y _ => ih y).insert _
/-- A mean of values at most 1 moves by at most the distance of the laws. -/
theorem tsum_le_far {β : Type} (p p' : PMF β) (g : β → ℝ≥0∞) (hg : ∀ b, g b ≤ 1) :
    ∑' b, p b * g b ≤ ∑' b, p' b * g b + Approx.far p p' := by
  rw [Approx.far, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  calc p b * g b ≤ (p' b + (p b - p' b)) * g b := by gcongr; exact le_add_tsub
    _ = p' b * g b + (p b - p' b) * g b := add_mul ..
    _ ≤ p' b * g b + (p b - p' b) * 1 := by gcongr; exact hg b
    _ ≤ _ := by rw [mul_one]; gcongr; exact le_self_add
theorem far_comm {β : Type} (p p' : PMF β) : Approx.far p p' = Approx.far p' p :=
  tsum_congr fun _ => add_comm _ _
theorem tsum_le_add {β : Type} (p : PMF β) (f g : β → ℝ≥0∞) (e : ℝ≥0∞) (h : ∀ b ∈ p.support, f b ≤ g b + e) :
    ∑' b, p b * f b ≤ ∑' b, p b * g b + e := by
  calc ∑' b, p b * f b ≤ ∑' b, (p b * g b + p b * e) := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ p.support
        · rw [← mul_add]; gcongr; exact h b hb
        · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- The state after the call c with the answer y. -/
def next (c : Bit X) (s : Seen Y) (y : Y c.1.point) : Seen Y :=
  (Function.update s.1 c.1.point (some y), if c.1 matches .look _ then insert ⟨c.1.point, y⟩ s.2 else s.2)
theorem mean_seen (μ : (x : X) → PMF (Y x)) (c : Bit X) (k : Bit.Reply Y c → Prog (Bit X) (Bit.Reply Y) α) (s φ) :
    Quantum.mean (seen μ) (.ask c k) s φ =
      ∑' y, (s.1 c.1.point).elim (μ c.1.point) PMF.pure y * Quantum.mean (seen μ) (k y) (next c s y) φ := by
  rw [mean_ask, seen, PMF.map, tsum_bind_mul']
  exact tsum_congr fun y => congrArg _ (tsum_pure_mul' _ _)
/-- The sum of the errors at the points of D that the table does not hold. -/
def left (δ : X → ℝ≥0∞) (D : Set X) (T : (x : X) → Option (Y x)) : ℝ≥0∞ := ∑' x, if x ∈ D ∧ T x = none then δ x else 0
theorem left_mono (δ : X → ℝ≥0∞) {D D' : Set X} (h : D ⊆ D') (T : (x : X) → Option (Y x)) : left δ D T ≤ left δ D' T :=
  ENNReal.tsum_le_tsum fun x => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd ⟨h h1.1, h1.2⟩ h2, zero_le, le_rfl]
theorem left_update (δ : X → ℝ≥0∞) {D : Set X} {x : X} (hx : x ∈ D) {T : (x : X) → Option (Y x)} (hT : T x = none)
    (y : Y x) : left δ D (Function.update T x (some y)) + δ x ≤ left δ D T := by
  rw [left, ← tsum_ite_eq x δ, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z = x
  · subst hz; simp [hx, hT]
  · simp [hz]
theorem mean_near (μ μ' : (x : X) → PMF (Y x)) (φ : α × Seen Y → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1)
    (p : Prog (Bit X) (Bit.Reply Y) α) (s : Seen Y) (hs : ∀ x y, s.1 x = some y → y ∈ (μ x).support) :
    Quantum.mean (seen μ) p s φ ≤ Quantum.mean (seen μ') p s φ + left (fun x => Approx.far (μ x) (μ' x)) (reach μ p) s.1 := by
  induction p generalizing s with
  | ret a => exact le_self_add
  | draw q k ih =>
    rw [mean_draw, mean_draw]
    exact tsum_le_add q _ _ _ fun b hb => (ih b s hs).trans
      (add_le_add le_rfl (left_mono _ (Set.subset_biUnion_of_mem (u := fun b => reach μ (k b)) hb) _))
  | ask c k ih =>
    have sub (y) (hy : y ∈ (μ c.1.point).support) : reach μ (k y) ⊆ reach μ (.ask c k) :=
      (Set.subset_biUnion_of_mem (u := fun y => reach μ (k y)) hy).trans (Set.subset_insert _ _)
    have inv (y) (hy : y ∈ (μ c.1.point).support) : ∀ x z, (next c s y).1 x = some z → z ∈ (μ x).support := by
      intro x z hz
      by_cases hx : x = c.1.point
      · subst hx
        simp only [next, Function.update_self, Option.some.injEq] at hz
        exact hz ▸ hy
      · simp only [next, Function.update_of_ne hx] at hz
        exact hs x z hz
    rw [mean_seen, mean_seen]
    cases e : s.1 c.1.point with
    | some y =>
      have same : (next c s y).1 = s.1 := by
        simp only [next]; rw [← e]; exact Function.update_eq_self _ _
      simp only [Option.elim, tsum_pure_mul']
      have := ih y (next c s y) (inv y (hs _ _ e))
      rw [same] at this
      exact this.trans (add_le_add le_rfl (left_mono _ (sub y (hs _ _ e)) _))
    | none =>
      simp only [Option.elim]
      obtain ⟨y₀, -⟩ := (μ c.1.point).support_nonempty
      have key (y : Y c.1.point) : left (fun x => Approx.far (μ x) (μ' x)) (reach μ (.ask c k)) (next c s y).1 =
          left (fun x => Approx.far (μ x) (μ' x)) (reach μ (.ask c k)) (next c s y₀).1 := by
        refine tsum_congr fun z => ?_
        by_cases hz : z = c.1.point
        · subst hz; simp [next]
        · simp [next, Function.update_of_ne hz]
      refine (tsum_le_add _ _ _ _ fun y hy => (ih y _ (inv y hy)).trans
        (add_le_add le_rfl ((left_mono _ (sub y hy) _).trans (key y).le))).trans ?_
      refine (add_le_add (tsum_le_far _ (μ' c.1.point) _ fun y => mean_le _ _ _ hφ) le_rfl).trans ?_
      rw [add_assoc, add_comm (Approx.far _ _)]
      exact add_le_add le_rfl (left_update (fun x => Approx.far (μ x) (μ' x)) (Set.mem_insert _ _) e y₀)
theorem round (μ : (x : X) → PMF (Y x)) (E : Set ((x : X) × Y x) → Prop) (p : Prog (Bit X) (Bit.Reply Y) α)
    (η : ℝ≥0∞) (hη : 0 < η) : ∃ (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x),
    (∀ x (D : Set (Y x)), ((unif _).map (r x)).toOuterMeasure D ≤ (μ x).toOuterMeasure D + η) ∧
    looked μ E p ≤ looked (fun x => (unif _).map (r x)) E p + η := by
  have := (reach_countable μ p).to_subtype
  obtain ⟨ε, pos, sum⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' (reach μ p)
  let δ (x : X) : ℝ≥0∞ := if h : x ∈ reach μ p then ε ⟨x, h⟩ else η
  have δ0 (x) : 0 < δ x := by
    simp only [δ]; split_ifs with h
    exacts [ENNReal.coe_pos.2 (pos _), hη]
  have δη (x) : δ x ≤ η := by
    simp only [δ]; split_ifs with h
    exacts [(ENNReal.le_tsum (f := fun i => (ε i : ℝ≥0∞)) ⟨x, h⟩).trans sum.le, le_rfl]
  choose M r hr using fun x => Approx.exists_coin (μ x) (δ0 x)
  refine ⟨M, r, fun x D => ?_, ?_⟩
  · have := tsum_le_far ((unif _).map (r x)) (μ x) (D.indicator 1) fun b => by
      by_cases hb : b ∈ D <;> simp [hb]
    have e (q : PMF (Y x)) : q.toOuterMeasure D = ∑' b, q b * D.indicator 1 b := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun b => by by_cases hb : b ∈ D <;> simp [hb]
    rw [e, e]
    exact this.trans (add_le_add le_rfl (far_comm _ _ ▸ (hr x).trans (δη x)))
  · refine (mean_near μ _ _ (fun a => by split_ifs <;> simp) p _ fun _ _ h => by cases h).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ sum.le
    rw [left, ← tsum_subtype_eq_of_support_subset (s := reach μ p)]
    · refine ENNReal.tsum_le_tsum fun x => ?_
      simpa [δ, x.2] using hr x
    · intro x hx
      by_contra h
      simp [h] at hx
end Common.Walk
