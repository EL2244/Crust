import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Common.Threshold.Proof.Serve
import Ml87.Glaze.JointTest.Proof.Charged
-- A copy of `Glaze.Joined.Proof.Draws.Twin` at the constants of ML-DSA-87.
/-! # Two programs of one shape, whose draws differ by a budget of moments -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common Common.Threshold Common.Ladder Common.Ladder.Inter JointTest.Units Function Classical
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {a : ℝ}

/-- The programs make the same calls. The moments of order `a` of their draws multiply to at most `B`, with what `P` asks at the end. -/
inductive Twin (a : ℝ) (P : α → ℝ≥0∞ → Prop) : Prog Q R α → Prog Q R α → ℝ≥0∞ → Prop
  | ret {x B' B} : P x B' → B' ≤ B → Twin a P (.ret x) (.ret x) B
  | draw {γ : Type} {l l' : PMF γ} {k k' w B' B} : renyi a l l' ≤ w → w * B' ≤ B → (∀ b ∈ l.support, Twin a P (k b) (k' b) B') → Twin a P (.draw l k) (.draw l' k') B
  | ask {x k k' B} : (∀ r, Twin a P (k r) (k' r) B) → Twin a P (.ask x k) (.ask x k') B
namespace Twin
variable {P P' : α → ℝ≥0∞ → Prop} {E : β → ℝ≥0∞ → Prop} {p p' : Prog Q R α} {B B₂ W : ℝ≥0∞}
theorem up (h : Twin a P p p' B) (l : B ≤ B₂) : Twin a P p p' B₂ := by
  induction h generalizing B₂ with
  | ret e l' => exact .ret e (l'.trans l)
  | draw r l' k _ => exact .draw r (l'.trans l) k
  | ask _ ih => exact .ask fun r => ih r l
theorem bind {f f' : α → Prog Q R β} (h : Twin a P p p' B) (hf : ∀ x B', P x B' → Twin a E (f x) (f' x) B') : Twin a E (p >>= f) (p' >>= f') B := by
  induction h with
  | ret e l => exact (hf _ _ e).up l
  | draw r l _ ih => exact .draw r l ih
  | ask _ ih => exact .ask ih
theorem imp (h : Twin a P p p' B) (i : ∀ x B', P x B' → P' x B') : Twin a P' p p' B := by
  induction h with
  | ret e l => exact .ret (i _ _ e) l
  | draw r l _ ih => exact .draw r l ih
  | ask _ ih => exact .ask ih
theorem map {f : α → β} (h : Twin a (fun x => E (f x)) p p' B) : Twin a E (f <$> p) (f <$> p') B := h.bind fun _ _ e => .ret e le_rfl
theorem leaves (ha : 1 < a) (h : Leaves (P · B) p) : Twin a P p p B := by
  induction p with
  | ret x => exact .ret h le_rfl
  | draw l k ih => exact .draw (renyi_self ha l).le (one_mul _).le fun b _ => ih b (h b)
  | ask x k ih => exact .ask fun r => ih r (h r)
theorem same (ha : 1 < a) (p : Prog Q R α) (h : ∀ x, P x B) : Twin a P p p B := leaves ha (Witness.leaves_all _ h)
theorem sample {l l' : PMF α} (r : renyi a l l' ≤ W) (h : ∀ x, P x B) : Twin a P (sample l : Prog Q R α) (sample l') (W * B) :=
  .draw r le_rfl fun x _ => .ret (h x) le_rfl
theorem serve (ha : 1 < a) (h : Twin a P p p' B) (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Twin a (fun r => P r.1) (p.serve H s) (p'.serve H s) B := by
  induction h generalizing s with
  | ret e l => exact .ret e l
  | draw r l _ ih => exact .draw r l fun b hb => ih b hb s
  | ask _ ih => exact (same (P := fun _ B' => B' = _) ha (H _ s) fun _ => rfl).bind fun r _ e => e ▸ ih r.1 r.2
theorem via (ha : 1 < a) (h : Twin a P p p' B) (H : (x : Q) → Prog Q' R' (R x)) : Twin a P (p.via H) (p'.via H) B := by
  induction h with
  | ret e l => exact .ret e l
  | draw r l _ ih => exact .draw r l ih
  | ask _ ih => exact (same (P := fun _ B' => B' = _) ha (H _) fun _ => rfl).bind fun r _ e => e ▸ ih r
/-- One program under two handlers, which differ by `W` at each marked call. -/
theorem hosts (ha : 1 < a) (W1 : 1 ≤ W) {o : Q → Bool} {H H' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (near : ∀ x s B, Twin a (fun _ B' => B ≤ B') (H x s) (H' x s) (W ^ (o x).toNat * B)) {A : α → Prop} {c : ℕ} (calls : p.Calls o c) (l : Leaves A p) (s : σ) :
    Twin a (fun r B' => A r.1 ∧ B ≤ B') (p.serve H s) (p.serve H' s) (W ^ c * B) := by
  induction p generalizing c s with
  | ret x => exact .ret ⟨l, le_rfl⟩ (le_mul_of_one_le_left' (one_le_pow₀ W1))
  | draw d k ih => exact .draw (renyi_self ha d).le (one_mul _).le fun b _ => ih b (calls b) (l b) s
  | ask x k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le calls.1
    rw [pow_add, mul_assoc]
    exact (near x s _).bind fun r B' e => (ih r.1 (by simpa using calls.2 r.1) (l r.1) r.2).up e
theorem law (ha : 1 < a) (h : Twin a (fun _ B => 1 ≤ B) p p' B) (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) : renyi a (lawWith H p s) (lawWith H p' s) ≤ B := by
  induction h generalizing s with
  | ret e l => exact (renyi_self ha _).trans_le (e.trans l)
  | draw r l _ ih => exact (renyi_bind_le_mul ha _ _ fun b hb => ih b hb s).trans ((mul_le_mul_left r _).trans l)
  | ask _ ih => exact renyi_bind_right ha _ fun r _ => ih r.1 r.2
end Twin

variable {ι : Type} {U τ τ' : ι → Type} {V : (i : ι) → U i → Type}
  (h : (i : ι) → (x : U i) → τ i → PMF (V i x × τ i)) (h' : (i : ι) → (x : U i) → τ' i → PMF (V i x × τ' i))
  [Fintype ι] (charged : (i : ι) → (x : U i) → V i x → Prop) (X : Set α) (s₀ : (i : ι) → τ i) (s₀' : (i : ι) → τ' i)
include s₀ s₀' in
/-- The charged bound on independent units, for two such programs. -/
theorem total_twin (ha : 1 < a) {M : ℝ≥0∞} (M1 : 1 ≤ M) (Mt : M ≠ ⊤) {p p' : Prog (Σ i, U i) (fun x => V x.1 x.2) α} {B : ℝ≥0∞}
    (twin : Twin a (fun _ B => 1 ≤ B) p p' B) (Bt : B ≠ ⊤) {n : ℕ} (few : Charges (fun y r => charged y.1 y.2 r) p n)
    (μ : (i : ι) → τ i → ℝ≥0∞) (μ' : (i : ι) → τ' i → ℝ≥0∞) (fin : ∀ i, ∑' t, μ' i t ≠ ⊤)
    (hv : ∀ i, best (h i) (h' i) (fun _ _ => True) (charged i) a M (μ i) (μ' i) ≠ ⊤) :
    total h (fun _ _ _ => True) X p μ ^ a ≤ (∏ i, best (h i) (h' i) (fun _ _ => True) (charged i) a M (μ i) (μ' i)) * M ^ n * B *
      total h' (fun _ _ _ => True) X p' μ' ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  have M0 : M ≠ 0 := (zero_lt_one.trans_le M1).ne'
  induction twin generalizing μ μ' n with
  | ret e l =>
    simp only [total, chance]
    split_ifs
    · simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀']
      refine le_trans ?_ (mul_le_mul_left ((le_mul_of_one_le_right' (one_le_pow₀ M1)).trans (le_mul_of_one_le_right' (e.trans l))) _)
      rw [← ENNReal.prod_rpow_of_nonneg a0.le, ← ENNReal.prod_rpow_of_nonneg a1.le, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => pow_le_of_div ha (fin i) (hv i) (ret_le_best ..)
    · simp [ENNReal.zero_rpow_of_pos a0]
  | @draw γ l l' k k' w B' B r le _ ih =>
    have w1 : 1 ≤ w := (one_le_renyi ha ..).trans r
    have Bt' : B' ≠ ⊤ := ne_top_of_le_ne_top Bt ((le_mul_of_one_le_left' w1).trans le)
    rw [total_draw, total_draw]
    by_cases z : B' = 0
    · rw [ENNReal.tsum_eq_zero.2 fun b => ?_, ENNReal.zero_rpow_of_pos a0]
      · exact zero_le
      by_cases hb : b ∈ l.support
      · have := ih b hb Bt' (few b hb) μ μ' fin hv
        rw [z, mul_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff_of_pos a0] at this
        rw [this, mul_zero]
      · rw [(PMF.apply_eq_zero_iff l b).2 hb, zero_mul]
    have wt : renyi a l l' ≠ ⊤ := ne_top_of_le_ne_top (fun t => Bt (top_le_iff.1 (by rwa [t, ENNReal.top_mul z] at le))) r
    refine (Inter.holder ha (k := fun b => l b ^ a * l' b ^ (1 - a) * ((∏ i, best (h i) (h' i) (fun _ _ => True) (charged i) a M (μ i) (μ' i)) * M ^ n * B'))
      (y := fun b => l' b * total h' (fun _ _ _ => True) X (k' b) μ') fun b => ?_).trans ?_
    · by_cases hb : b ∈ l.support
      · have hb' : l' b ≠ 0 := support_subset_of_renyi ha wt hb
        rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.mul_rpow_of_nonneg _ _ a1.le, mul_mul_mul_comm]
        refine mul_le_mul' (le_of_eq ?_) (ih b hb Bt' (few b hb) μ μ' fin hv)
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hb' (l'.apply_ne_top b), show 1 - a + (a - 1) = 0 by ring, ENNReal.rpow_zero, mul_one]
      · rw [(PMF.apply_eq_zero_iff l b).2 hb, zero_mul, ENNReal.zero_rpow_of_pos a0]; exact zero_le
    · rw [ENNReal.tsum_mul_right, ← renyi_eq_sum, mul_left_comm]
      exact mul_le_mul_left (mul_le_mul_right ((mul_le_mul_left r _).trans le) _) _
  | @ask x k k' B _ ih =>
    obtain ⟨i, x⟩ := x
    rw [total_ask, total_ask]
    let rest := ∏ j ∈ Finset.univ.erase i, best (h j) (h' j) (fun _ _ => True) (charged j) a M (μ j) (μ' j)
    let w : V i x → ℝ≥0∞ := fun r => best (h i) (h' i) (fun _ _ => True) (charged i) a M (step (h i) (μ i) x r) (step (h' i) (μ' i) x r)
    let c : V i x → ℝ≥0∞ := fun r => if charged i x r then M⁻¹ else 1
    have hs : ∑' r, c r * w r ≤ _ := (tsum_congr fun r => (if_pos trivial).symm).trans_le (step_le_best (h i) (h' i) (fun _ _ => True) (charged i) a M (μ i) (μ' i) x)
    refine (Inter.holder ha (k := fun r => c r * w r * (rest * M ^ n * B)) (y := fun r => if True then
      total h' (fun _ _ _ => True) X (k' r) (update μ' i (step (h' i) (μ' i) x r)) else 0) fun r => ?_).trans ?_
    · rw [if_pos trivial, if_pos trivial]
      have up : ∀ j, j ≠ i → best (h j) (h' j) (fun _ _ => True) (charged j) a M (update μ i (step (h i) (μ i) x r) j)
          (update μ' i (step (h' i) (μ' i) x r) j) = best (h j) (h' j) (fun _ _ => True) (charged j) a M (μ j) (μ' j) := fun j e => by
        rw [update_of_ne e, update_of_ne e]
      obtain ⟨m, hm, cm⟩ : ∃ m, Charges (fun (y : Σ i, U i) r => charged y.1 y.2 r) (k r) m ∧ M ^ m = c r * M ^ n := by
        have f := few r
        by_cases q : charged i x r
        · rw [if_pos q] at f
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le f.1
          refine ⟨m, by simpa using f.2, ?_⟩
          rw [show c r = M⁻¹ from if_pos q, pow_add, pow_one, ← mul_assoc, ENNReal.inv_mul_cancel M0 Mt, one_mul]
        · rw [if_neg q] at f
          exact ⟨n, f, by rw [show c r = 1 from if_neg q, one_mul]⟩
      have c0 : c r ≠ 0 := by
        simp only [c]; split_ifs
        · exact ENNReal.inv_ne_zero.2 Mt
        · exact one_ne_zero
      refine (ih r Bt hm _ (update μ' i (step (h' i) (μ' i) x r)) (fun j => ?_) fun j => ?_).trans_eq ?_
      · by_cases e : j = i
        · subst e; rw [update_self]; exact ne_top_of_le_ne_top (fin j) (step_mass ..)
        · rw [update_of_ne e]; exact fin j
      · by_cases e : j = i
        · subst e; rw [update_self, update_self]
          have := ne_top_of_le_ne_top (hv j) ((ENNReal.le_tsum r).trans hs)
          exact fun t => this (by rw [show w r = ⊤ from t, ENNReal.mul_top c0])
        · rw [up j e]; exact hv j
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, update_self, cm,
          Finset.prod_congr rfl fun j hj => up j (Finset.ne_of_mem_erase hj)]
        congr 1
        simp only [w, rest]; ring
    · rw [ENNReal.tsum_mul_right, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc (best ..), mul_assoc (best ..)]
      gcongr with b
      simp only [if_true, le_refl]

end Glaze.Game.Joined.Redraw
