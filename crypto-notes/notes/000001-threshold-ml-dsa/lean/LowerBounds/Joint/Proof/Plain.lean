import LowerBounds.Joint.Proof.Transcript
import LowerBounds.Joint.Proof.Clip

/-! # Protocols of messages alone

The outcomes with one key and one transcript form a rectangle, on which the bounds for independent inputs hold. The
predictors that they give are functions of what all parties but one see. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type} (π : Protocol ι X K M A B) (U : Finset ι) (χ : K → ℕ → ι → ι → Bool)

namespace Protocol

/-- The coins outside `U` and the transcript. -/
def tag (z : K × ∀ i, X i) : (∀ i : {i // i ∉ U}, X i) × List (Entry M A B) :=
  (fun i => z.2 i, trans π.f U (χ z.1) (π.steps z.1) z.2)

open Classical in
/-- The outcomes with the key `κ` and the tag `t`. -/
noncomputable def cell (κ : K) (t : (∀ i : {i // i ∉ U}, X i) × List (Entry M A B)) :
    Finset (∀ i, X i) := univ.filter fun ω => π.tag U χ (κ, ω) = t

variable {π U χ}

theorem mem_cell {κ t ω} : ω ∈ π.cell U χ κ t ↔ π.tag U χ (κ, ω) = t := by simp [cell]

theorem cell_data {κ t ω ω'} (h : ω ∈ π.cell U χ κ t) (h' : ω' ∈ π.cell U χ κ t) :
    (∀ i ∉ U, ω i = ω' i) ∧ trans π.f U (χ κ) (π.steps κ) ω = trans π.f U (χ κ) (π.steps κ) ω' := by
  have e := (mem_cell.1 h).trans (mem_cell.1 h').symm
  exact ⟨fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩, congrArg Prod.snd e⟩

theorem rect_cell (κ t) : Rect (π.cell U χ κ t) := fun ω h ω' h' k => by
  obtain ⟨e1, e2⟩ := cell_data h h'
  rw [mem_cell, ← mem_cell.1 h]
  refine Prod.ext (funext fun i => ?_) (trans_update _ ω ω' e1 e2 k)
  by_cases e : i.1 = k
  · subst e; exact (update_self ..).trans (e1 _ i.2).symm
  · exact update_of_ne e _ _

theorem see_cell {κ t ω ω'} (h : ω ∈ π.cell U χ κ t) (h' : ω' ∈ π.cell U χ κ t) {i : ι} (e : ω i = ω' i) :
    π.see (κ, ω) i = π.see (κ, ω') i := by
  obtain ⟨e1, e2⟩ := cell_data h h'
  simp only [see, e, hist_eq _ ω ω' e1 e2 i e]

theorem wt_nonneg (z) : 0 ≤ π.wt z := mul_nonneg (π.key_nonneg _) (π.coins.wt_nonneg _)

theorem wt_sum : ∑ z, π.wt z = 1 := by
  simp only [wt, Fintype.sum_prod_type, ← mul_sum, π.coins.wt_sum, mul_one, π.key_sum]

open Classical in
theorem sum_cells (U : Finset ι) (χ : K → ℕ → ι → ι → Bool) (g : K → _ → (∀ i, X i) → ℝ) :
    ∑ z, π.wt z * g z.1 (π.tag U χ z) z.2 = ∑ κ, π.key κ * ∑ t ∈ univ.image fun ω => π.tag U χ (κ, ω),
      ∑ ω ∈ π.cell U χ κ t, pw π.coins.p ω * g κ t ω := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun ω => π.tag U χ (κ, ω)) (g := fun ω => π.tag U χ (κ, ω))
    (fun ω _ => mem_image_of_mem _ (mem_univ ω)), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr (by ext ω; simp [cell]) fun ω hω => ?_
  rw [mem_cell.1 hω]; exact mul_assoc ..

/-- Predictors for each key and tag, from a bound for independent inputs mapped into a cell. -/
theorem assemble (F R : (K × ∀ i, X i) → ℝ)
    (H : ∀ κ t (w' : ∀ i, X i → ℝ) (r : ∀ i, X i → X i), IsDist w' →
      (∀ ω : ∀ i, X i, (fun i => r i (ω i)) ∈ π.cell U χ κ t) →
      ∑ h ∈ U, ∑ ω, pw w' ω * (F (κ, fun i => r i (ω i)) - avg w' h (fun ω => F (κ, fun i => r i (ω i))) ω) ^ 2 ≤
        ∑ ω, pw w' ω * R (κ, fun i => r i (ω i))) :
    ∃ G : K → _ → ι → (∀ i, X i) → ℝ, (∀ κ t h ω x, G κ t h (update ω h x) = G κ t h ω) ∧
      ∑ h ∈ U, ∑ z, π.wt z * (F z - G z.1 (π.tag U χ z) h z.2) ^ 2 ≤ ∑ z, π.wt z * R z := by
  choose G g1 g2 using fun κ t => transfer π.coins.isDist (rect_cell (π := π) (U := U) (χ := χ) κ t) U
    (fun ω => F (κ, ω)) (fun ω => R (κ, ω)) (H κ t)
  refine ⟨G, g1, ?_⟩
  rw [sum_cells U χ fun κ _ ω => R (κ, ω),
    sum_congr rfl fun h _ => sum_cells U χ fun κ t ω => (F (κ, ω) - G κ t h ω) ^ 2, sum_comm]
  refine sum_le_sum fun κ _ => ?_
  rw [← mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => g2 κ t) (π.key_nonneg κ)

theorem others_eq {h : ι} {z z' : K × ∀ i, X i} (e : π.others h z = π.others h z') :
    z.1 = z'.1 ∧ Same π.f h (π.steps z'.1) z.2 z'.2 := by
  have e1 : z.1 = z'.1 := (Prod.mk.inj e).1
  refine ⟨e1, fun i hi => ?_⟩
  have := congrFun (congrArg Prod.snd e) ⟨i, hi⟩
  simp only [others, see, Prod.mk.injEq, e1, true_and] at this
  exact this

theorem Same.update {h : ι} {P : List (Step ι X M A B)} {ω ω' : ∀ i, X i} (e : Same π.f h P ω ω') :
    ω = update ω' h (ω h) := funext fun i => by
  by_cases c : i = h
  · subst c; simp
  · rw [update_of_ne c, (e i c).1]

/-- In a protocol of messages alone, the hidden variances are at most the errors of such predictors. -/
theorem plain_bound (hp : π.Plain) (F R : (K × ∀ i, X i) → ℝ)
    (H : ∀ κ t (w' : ∀ i, X i → ℝ) (r : ∀ i, X i → X i), IsDist w' →
      (∀ ω : ∀ i, X i, (fun i => r i (ω i)) ∈ π.cell univ (fun _ _ _ _ => true) κ t) →
      ∑ h, ∑ ω, pw w' ω * (F (κ, fun i => r i (ω i)) - avg w' h (fun ω => F (κ, fun i => r i (ω i))) ω) ^ 2 ≤
        ∑ ω, pw w' ω * R (κ, fun i => r i (ω i))) :
    ∑ h, π.hiddenVar F h ≤ ∑ z, π.wt z * R z := by
  obtain ⟨G, g1, g2⟩ := assemble F R H
  refine le_trans (sum_le_sum fun h _ => condVar_le _ wt_nonneg _ _ _ fun z z' e => ?_) g2
  obtain ⟨e1, e2⟩ := others_eq e
  have e3 : π.tag univ (fun _ _ _ _ => true) z = π.tag univ (fun _ _ _ _ => true) z' :=
    Prod.ext (funext fun i => absurd (mem_univ _) i.2) (by
      simp only [tag, e1]; exact e2.trans_eq (mem_univ h) (charged_of_no_calls (hp _ h)))
  rw [e1, e3, Same.update e2, g1]

theorem hidden_nonneg (F : (K × ∀ i, X i) → ℝ) (h : ι) : 0 ≤ π.hiddenVar F h :=
  sum_nonneg fun z _ => mul_nonneg (wt_nonneg z) (sq_nonneg _)

end Protocol

theorem exists_le_card {S : Finset ι} (hS : S.Nonempty) (V : ι → ℝ) (V0 : ∀ i, 0 ≤ V i) (C : ℝ) (h : ∑ i, V i ≤ C) :
    ∃ i ∈ S, V i ≤ C / S.card := by
  refine exists_le_of_sum_le hS ?_
  have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ this.ne']
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => V0 i).trans h

theorem claimProtocol : ClaimProtocol := by
  intro ι _ _ X _ K _ M A B π q W D Y hp ⟨a, ha⟩ ⟨φ, h1, h2, h3⟩ hq
  have : ∑ h, π.hiddenVar Y h ≤ D * π.var Y := by
    refine (Protocol.plain_bound hp Y (fun z => D * (Y z - π.mean Y) ^ 2) fun κ t w' r hw hr => ?_).trans (le_of_eq ?_)
    · refine (order_bound_avg hw D _ (orderLe_of_cong hw (q := q) (W := W) ⟨a, fun ω => ha _⟩
        ⟨fun e ω => φ e (κ, fun i => r i (ω i)), fun e ω ω' he => h1 _ _ _ fun i hi => ?_,
          fun e he => by simp only [h2 e he]; rfl, fun ω => h3 _⟩ hq) (π.mean Y)).trans (le_of_eq ?_)
      · exact Protocol.see_cell (hr ω) (hr ω') (congrArg (r i) (he i hi))
      · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · simp only [Protocol.var, Protocol.mean, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  exact ⟨this, fun S hS => exists_le_card hS _ (Protocol.hidden_nonneg Y) _ this⟩

theorem claimClipped : ClaimClipped := by
  intro ι _ _ X _ K _ M A B π q a W Y y hp hW hq hY
  classical
  set c := π.mean fun z => clip a W (Y z)
  refine (Protocol.plain_bound hp (fun z => clip a W (Y z)) (fun z => (clip a W (Y z) - c) ^ 2 +
    4 * Fintype.card ι * ind (Out a W (Y z)) * W ^ 2) fun κ t w' r hw hr => ?_).trans (le_of_eq ?_)
  · obtain ⟨b⟩ : Nonempty (∀ i, X i) := ⟨fun i => (dist_nonempty hw.sum_one i).some⟩
    have := clip_indep hw q a W hW hq (fun ω => Y (κ, fun i => r i (ω i)))
      (fun i x => y i (π.see (κ, fun j => r j (update b i x j)) i)) (fun ω => by
        refine (hY _).trans (by
          rw [sum_congr rfl fun i _ => congrArg (y i)
            (Protocol.see_cell (hr ω) (hr (update b i (ω i))) (by simp))])) c
    simp only [condVar_eq hw, form_sq] at this
    refine this.trans (le_of_eq ?_)
    simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  · simp only [Protocol.var, Protocol.mean, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    by_cases c : a ≤ Y z ∧ Y z ≤ a + W <;> simp [ind, Out, c]; ring

theorem claimStockWidth : ClaimStockWidth := by
  intro ι _ _ X _ K _ M A B π D Y hp hY hW
  have p2 : ∀ n, D ≤ n → (2 : ℝ) ^ D ≤ 2 ^ n := fun n h => pow_le_pow_right₀ (by norm_num) h
  rcases hW with ⟨hD, hW⟩ | ⟨hD, hW⟩
  · exact (claimProtocol π _ _ D Y hp hW hY (by have := p2 _ hD; norm_num at this ⊢; linarith)).2
  · exact (claimProtocol π _ _ D Y hp hW hY (by have := p2 _ hD; norm_num at this ⊢; linarith)).2

end LowerBounds.Joint
