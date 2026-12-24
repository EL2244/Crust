import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsMasks
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Common.Tools.RingSlots
-- A copy of `Glaze.Centred.Game.Proof.Sessions.AnswerShares` at the constants of ML-DSA-87.
/-! # Sessions: sums of shares and of masks -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ}

theorem share_heldBy (d : Deal Γ.ρ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : (d.heldBy i).share S i = d.share S i :=
  sum_congr rfl fun V hV => by simp only [Deal.heldBy, if_neg (mem_filter.1 hV).2]
theorem timesShare_add (c : Chal) (x y : Pair) : timesShare (Γ := Γ) c (x + y) = timesShare (Γ := Γ) c x + timesShare (Γ := Γ) c y := by
  simp only [timesShare, Prod.fst_add, modq_add, scale_add, smul_add]
/-- The shares of the hidden members sum to the piece that the open deal lacks, plus their shares in the open deal. -/
theorem shares_sum (hρ : Γ.Δ.OnRows) (Z : ℝ) (d : Deal Γ.ρ) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row B.row).T') (c : Chal) :
    ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (d.share S l) = scale c (modq d.secret.1) +
      ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (((Γ.test U Z).seen d).share S l) - scale c (modq ((Γ.test U Z).seen d).secret.1) := by
  obtain ⟨c1, c2, -⟩ := Prem.set_card (U := U) hρ hS
  set o : Deal Γ.ρ := ⟨update d.piece U 0, d.estimate⟩ with ho
  have dvd : #(S \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have D0 : (Γ.ρ.D : Fq) ≠ 0 := by
    have : ∀ ρ ∈ rows, ¬ q ∣ ρ.D := by decide +kernel
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact this (Γ.row 0) (hρ 0)
  have s : d.secret = d.piece U + o.secret := by
    rw [Deal.secret, Deal.secret, Prem.sum_update_piece (mem_univ U) (fun _ x => x) rfl, add_sub_assoc]
  have r (i) (hi : i ∈ S \ U.1) : d.share S i = (Γ.ρ.D / #(S \ U.1)) • d.piece U + o.share S i :=
    Prem.sum_update_piece (s := {V | i ∉ V.1}) (U := U) (by simpa using (mem_sdiff.1 hi).2)
      (fun V x => (Γ.ρ.D / #(S \ V.1)) • x) (by simp) d.piece
  have one : #(S \ U.1) • timesShare (Γ := Γ) c ((Γ.ρ.D / #(S \ U.1)) • d.piece U) = scale c (modq (d.piece U).1) := by
    rw [timesShare, Prod.smul_fst, ← natCast_zsmul, ← natCast_zsmul, modq_smul, scale_smul, smul_smul, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul Fq, smul_smul, Int.cast_natCast, mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' dvd,
      inv_mul_cancel₀ D0, one_smul]
  show _ = _ + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (o.share S l) - scale c (modq o.secret.1)
  rw [sum_congr rfl fun i hi => by rw [r i hi, timesShare_add], sum_add_distrib, sum_const, one, s, Prod.fst_add, modq_add, scale_add]
  abel
/-- The masks between hidden members cancel. -/
theorem masks_cancel (K : Party Γ.ρ → Party Γ.ρ → B32) (ct : Dig) (n : ℕ) (H : Finset (Party Γ.ρ)) (T : Table Γ) :
    ∑ l ∈ H, maskSum (fun l' => K (min l l') (max l l')) ct n l (H.erase l) T = 0 := by
  let A (l l' : Party Γ.ρ) : Response := if l < l' then (T (.mask (K l l') ct n)).getD 0 else 0
  have e (l) : maskSum (fun l' => K (min l l') (max l l')) ct n l (H.erase l) T = ∑ l' ∈ H, (A l l' - A l' l) := by
    rw [← sum_erase (a := l) H (sub_self _)]
    refine sum_congr rfl fun l' h => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase h) with c | c
    · simp only [A, if_pos c, if_neg c.not_gt, zero_sub]; rw [min_eq_right c.le, max_eq_left c.le]
    · simp only [A, if_pos c, if_neg c.not_gt, sub_zero]; rw [min_eq_left c.le, max_eq_right c.le]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]
/-- The key of two hidden parties names the pair. -/
theorem Lone.pair {K : Party Γ.ρ → Party Γ.ρ → B32} (h : Lone U K) {i l i' l'} (ne : i ≠ l) (hi : i ∉ U.1) (hl : l ∉ U.1)
    (e : K (min i l) (max i l) = K (min i' l') (max i' l')) : i = i' ∧ l = l' ∨ i = l' ∧ l = i' := by
  have := h _ _ _ _ (min_lt_max.2 ne) min_le_max (by rcases min_choice i l with c | c <;> rwa [c])
    (by rcases max_choice i l with c | c <;> rwa [c]) e
  rcases le_total i l with c | c <;> rcases le_total i' l' with c' | c' <;>
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, c, c'] at this <;> tauto
theorem mixed_hidden (K K' : Party Γ.ρ → Party Γ.ρ → B32) {i l} (hi : i ∉ U.1) (hl : l ∉ U.1) :
    mixed U K K' (min i l) (max i l) = K' (min i l) (max i l) :=
  if_pos ⟨by rcases min_choice i l with c | c <;> rwa [c], by rcases max_choice i l with c | c <;> rwa [c]⟩
theorem mixed_open (K K' : Party Γ.ρ → Party Γ.ρ → B32) (i) {l} (hl : l ∈ U.1) :
    mixed U K K' (min i l) (max i l) = K (min i l) (max i l) := if_neg fun c => by
  rcases le_total i l with e | e
  · exact c.2 (by rwa [max_eq_right e])
  · exact c.1 (by rwa [min_eq_right e])

end Glaze.Game.Sess
