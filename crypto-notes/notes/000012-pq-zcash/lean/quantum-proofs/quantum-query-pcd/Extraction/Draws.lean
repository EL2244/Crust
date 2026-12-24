import Extraction.Analysis
/-! The simulator's draws: a drawn digest is fresh given everything else. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable {S} {κ : ℕ} {Non : Type} [Fintype Non] [Nonempty Non] (nn : Non → Dig) (a : S.Ask κ) (lg : Finset W)
def Ask.nu (k : Fin κ) (i : Blk) (y : Y) : ℝ := if S.Z.O.kap y = S.Z.O.kap (a.coin k i) then
  (#(univ.filter fun y => S.Z.O.kap y = S.Z.O.kap (a.coin k i)) : ℝ)⁻¹ else 0
lemma Ask.nu0 (k i y) : 0 ≤ a.nu k i y := by unfold Ask.nu; split_ifs <;> positivity
lemma Ask.cpos (k i) : (0:ℝ) < #(univ.filter fun y => S.Z.O.kap y = S.Z.O.kap (a.coin k i)) :=
  Nat.cast_pos.2 (card_pos.2 ⟨a.coin k i, by simp⟩)
lemma Ask.nu1 (k i) : ∑ y, a.nu k i y = 1 := by
  unfold Ask.nu
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ (a.cpos k i).ne']
lemma Ask.all1 : ∑ ys : Fin κ → Blk → Y, ∏ k, ∏ i, a.nu k i (ys k i) = 1 := by
  have b : ∀ k, ∑ u : Blk → Y, ∏ i, a.nu k i (u i) = 1 := fun k => by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [a.nu1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun k (u : Blk → Y) => ∏ i, a.nu k i (u i)]; simp [b]
lemma Ask.mu0 (ω) : 0 ≤ (a.req nn lg).μ ω := mul_nonneg (by positivity) (prod_nonneg fun k _ => prod_nonneg fun i _ => a.nu0 k i _)
lemma Ask.nonce (E : Non → Prop) : (a.req nn lg).pr (fun ω => E ω.1) = P E := by
  rw [Req.pr, Fintype.sum_prod_type, P_eq_sum, sum_div]
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · show ∑ ys : Fin κ → Blk → Y, _ * ∏ k, ∏ i, a.nu k i (ys k i) = _
    rw [← mul_sum, a.all1]; simp
  · simp
lemma Ask.total : ∑ ω, (a.req nn lg).μ ω = 1 := by simpa [Req.pr, P_true] using a.nonce nn lg fun _ => True
def redo (k : Fin κ) (i : Blk) (ω : Non × (Fin κ → Blk → Y)) (y : Y) : Non × (Fin κ → Blk → Y) :=
  (ω.1, Function.update ω.2 k (Function.update (ω.2 k) i y))
lemma Ask.resample (k i) (E : Non × (Fin κ → Blk → Y) → Prop) {e : ℝ}
    (h : ∀ ω, P (fun y => S.Z.O.kap y = S.Z.O.kap (a.coin k i) ∧ E (redo k i ω y)) ≤ e * P (fun y => S.Z.O.kap y = S.Z.O.kap (a.coin k i))) :
    (a.req nn lg).pr E ≤ e := by
  let s : (Non × (Fin κ → Blk → Y)) × Y ≃ (Non × (Fin κ → Blk → Y)) × Y :=
    Function.Involutive.toPerm (fun x => (redo k i x.1 x.2, x.1.2 k i)) fun x => by simp [redo]
  have sw : ∀ ω y, (a.req nn lg).μ (redo k i ω y) * a.nu k i (ω.2 k i) = (a.req nn lg).μ ω * a.nu k i y := fun ω y => by
    have : ∀ ω : Non × (Fin κ → Blk → Y), (a.req nn lg).μ ω = (Fintype.card Non : ℝ)⁻¹ * ((a.nu k i (ω.2 k i) *
        ∏ j ∈ univ.erase i, a.nu k j (ω.2 k j)) * ∏ l ∈ univ.erase k, ∏ j, a.nu l j (ω.2 l j)) := fun ω => by
      rw [mul_prod_erase _ (fun j => a.nu k j (ω.2 k j)) (mem_univ i), mul_prod_erase _ (fun l => ∏ j, a.nu l j (ω.2 l j)) (mem_univ k)]; rfl
    rw [this, this ω, prod_congr rfl fun j hj => show a.nu k j ((redo k i ω y).2 k j) = a.nu k j (ω.2 k j) by
      simp [redo, ne_of_mem_erase hj], prod_congr (s₁ := univ.erase k) rfl fun l hl => show ∏ j, a.nu l j ((redo k i ω y).2 l j) =
        ∏ j, a.nu l j (ω.2 l j) by simp [redo, ne_of_mem_erase hl]]
    simp only [redo, Function.update_self]; ring
  have b := Equiv.sum_comp s fun x => (a.req nn lg).μ x.1 * a.nu k i x.2 * if E x.1 then 1 else 0
  replace b := (Fintype.sum_prod_type _).symm.trans (b.trans (Fintype.sum_prod_type _))
  calc _ = ∑ ω, ∑ y, (a.req nn lg).μ ω * a.nu k i y * if E ω then 1 else 0 := sum_congr rfl fun ω _ => by
        rw [← sum_mul, ← mul_sum, a.nu1]; split_ifs <;> simp
    _ = ∑ ω, (a.req nn lg).μ ω * ∑ y, a.nu k i y * if E (redo k i ω y) then 1 else 0 := by
        rw [← b]
        refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [← mul_assoc, ← sw ω y]; rfl
    _ ≤ ∑ ω, (a.req nn lg).μ ω * e := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (a.mu0 nn lg ω)
    _ = e := by rw [← sum_mul, a.total, one_mul]
  have c := h ω
  have pos : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [P_eq_sum, P, ← mul_div_assoc, div_le_div_iff_of_pos_right pos, ← div_le_iff₀ (a.cpos k i), sum_div] at c
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) c
  unfold Ask.nu
  by_cases x : S.Z.O.kap y = S.Z.O.kap (a.coin k i) <;> by_cases z : E (redo k i ω y) <;> simp [x, z]
omit [Nonempty Non] in
lemma pr_mono {Ω L : Type} [Fintype Ω] (r : Req S.cl Y L Ω) (h0 : ∀ ω, 0 ≤ r.μ ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : r.pr E ≤ r.pr E' :=
  sum_le_sum fun ω _ => by
    by_cases c : E ω
    · simp [c, h ω c]
    · rw [if_neg c]; split_ifs; exacts [h0 ω, le_rfl]
omit [Nonempty Non] in
lemma pr_union {Ω L I : Type} [Fintype Ω] (r : Req S.cl Y L Ω) (h0 : ∀ ω, 0 ≤ r.μ ω) (s : Finset I) (E : I → Ω → Prop) {e : ℝ}
    (h : ∀ i ∈ s, r.pr (E i) ≤ e) : r.pr (fun ω => ∃ i ∈ s, E i ω) ≤ #s * e := by
  refine le_trans ?_ ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
  unfold Req.pr
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have n : ∀ i ∈ s, 0 ≤ if E i ω then r.μ ω else 0 := fun i _ => by split_ifs; exacts [h0 ω, le_rfl]
  split_ifs with c
  · obtain ⟨i, m, c⟩ := c
    exact le_trans (by rw [if_pos c]) (single_le_sum n m)
  · exact sum_nonneg n
end Sys
end QueryPcd
