import Aggregate.Flat.Proof.Bottom
import Aggregate.Flat.Proof.LinkProj

/-! # The last two levels and the table of bases -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.Link
export Aggregate.Bottom (leafQ leafQ_mdeg eqv_merge wSum_leaf split_sum regroup)
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open Aggregate.Iop.Fields (K E2 E4 lam)

theorem emb_dataPart (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (row rb rt : ℕ → E2) :
    algebraMap E2 E4 (dataPart nr w data row rb rt) = dataPart nr w data (emb row) (emb rb) (emb rt) := by
  simp only [dataPart, map_sum, map_mul, map_prod, emb_eqv, fac, bitTab, map_add, map_one, apply_ite (algebraMap E2 E4),
    map_zero]
  rfl

theorem join_leaves (w : ℕ) (H : ℕ → E4) (y s : ℕ → E2) : join (w + 6) H (cat 2 y s) =
    join 2 (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb s) x * H (4 * x + b)) y := by
  rw [join_eq, join_eq, show w + 6 = 2 + (w + 4) by omega, sum_eqv_add, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [eqv_congr (n := 2) (p' := emb y) fun k hk => by simp [emb, cat, hk],
    eqv_congr (n := w + 4) (p' := emb s) fun k _ => by
      simp only [emb, cat, if_neg (Nat.le_add_right 2 k).not_gt, Nat.add_sub_cancel_left], mul_assoc]
  rfl

/-- What the bottom leaves is a true claim on the bits. -/
def Bits (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (o : (ℕ → E2) × (ℕ → E2) × (ℕ → E2) × E2) : Prop :=
  BotOut.BitHolds nr w data ⟨o.1, o.2.1, o.2.2.1, o.2.2.2, 0, 0, 0, 0⟩

theorem rt_cat (w : ℕ) (r : ℕ → E2) :
    cat 4 (fun k => if k < 3 then r (w + 5 + k) else r 4) (fun k => r (5 + k)) = fun t => r (rtAt w t) := rt_eq w r

/-- The bottom is sound for any tail that keeps a doomed claim doomed, and dooms four false values of the leaves. -/
theorem bottomWith_sound {nr w : ℕ} {κ : ℚ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hκ : 4 / (Fintype.card E2 : ℚ) ≤ κ)
    (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E4) (tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits)
    (hT1 : ∀ h p k, Doomed (ENNReal.ofReal κ) (Bits nr w data) k → Doomed (ENNReal.ofReal κ) (Bits nr w data) (tail h p k))
    (hT2 : ∀ h p k, (∃ j < 2 ^ 2, point h j ≠ ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb p) x * H (4 * x + j)) →
      Doomed (ENNReal.ofReal κ) (Bits nr w data) (tail h p k)) (st : E4 × E2 × (ℕ → E2))
    (h : lam st.2.1 st.1 ≠ lam st.2.1 (ext2 nr (w + 4) (nibbles data H) (emb st.2.2))) :
    Doomed (ENNReal.ofReal κ) (Bits nr w data) (bottomWith nr w tail st) := by
  have k0 : 0 ≤ κ := le_trans (by positivity) hκ
  have k2 : ((2 : ℕ) : ℚ) / Fintype.card E2 ≤ κ := div_card_le (by norm_num) hκ
  have none : ∀ {C : Type} [Fintype C], Compressed.chance (∅ : Set C) ≤ κ := by intro C _; rwa [chance_empty]
  unfold bottomWith
  refine Doomed.bind (fun o ho => ?_)
    (over_sound plain_sound (mdeg_lam (stepQ_mdeg nr w data H (emb st.2.2) fun t => emb st.2.2 (nr + t)) st.2.1) k2
      List.nodup_range (lam st.2.1 (st.1 + 1), fun _ => 0) (by
        rw [wSum_lam wtOne_emb, wSum_step, lam_add, lam_add]
        exact fun e => h (add_right_cancel e)))
  intro d
  refine doomed_check.2 fun hc => ?_
  simp only [rt_cat]
  by_cases hd : d.1.1 = tablePart w H (fun t => emb st.2.2 (nr + t)) (emb o.2) fun t => emb o.2 (rtAt w t)
  · have hm : d.1.2 + ∏ b ∈ range 4, (1 + o.2 b) ≠
        xt nr w (fun i x => ∏ b ∈ range 4, fac data o.2 b i x) (startPt nr w st.2.2 o.2) := fun e => ho <| by
      rw [xt_start h3 h2] at e
      have e' : d.1.2 = dataPart nr w data st.2.2 o.2 (fun t => o.2 (rtAt w t)) + ∏ b ∈ range 4, (1 + o.2 b) := by
        linear_combination e - (∏ b ∈ range 4, (1 + o.2 b)) * two_zero (E := E2)
      rw [← hc, hd, e', map_add, emb_dataPart, map_prod, mul_comm]
      simp only [map_add, map_one]
      rfl
    have first := over_sound diff_sound (layerA_mdeg data o.2 h3 h2) k2 List.nodup_range
      (d.1.2 + ∏ b ∈ range 4, (1 + o.2 b), startPt nr w st.2.2 o.2) (by rwa [wSum_layerA data o.2 h3 h2])
    rw [List.range_eq_range', List.range'_succ] at first
    refine Doomed.bind (q := _) (p := overCoords eqRoundDiff (0 :: List.range' 1 (nr + w + 3))
      (d.1.2 + ∏ b ∈ range 4, (1 + o.2 b), startPt nr w st.2.2 o.2)) (fun a ha => ?_) first d.2
    refine Doomed.bind (fun e he => ?_) (end2_sound (div_card_le (by norm_num) hκ) ha)
    refine Doomed.bind (fun s hs => ?_)
      (over_sound diff_sound (layerB_mdeg data o.2 h3 h2 e.2) k2 List.nodup_range (e.1, a.2)
        (by rwa [wSum_layerB data o.2 h3 h2]))
    intro x
    refine doomed_check.2 fun hc => ?_
    have hx : x ≠ fun b : Fin 4 => xt nr w (bitTab data b) s.2 := fun e' => hs (by
      simp only [layerB, xt_fac h3 h2]
      subst e'
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at hc
      linear_combination hc + (s.1 - e.2 * ((1 + o.2 0 + o.2 0 * xt nr w (bitTab data 0) s.2) *
        (1 + o.2 1 + o.2 1 * xt nr w (bitTab data 1) s.2) +
        (1 + o.2 2 + o.2 2 * xt nr w (bitTab data 2) s.2) *
        (1 + o.2 3 + o.2 3 * xt nr w (bitTab data 3) s.2))) * two_zero (E := E2))
    refine doomed_draw_of {ν : (Fin 2 → E2) × E2 | ν.1 ∈ {y : Fin 2 → E2 | ∑ j : Fin 4, eqv 2 (point y) j * x j =
      ∑ j : Fin 4, eqv 2 (point y) j * xt nr w (bitTab data j) s.2}}
      (by rw [chance_fst]; exact (chance_join_four hx).trans (by exact_mod_cast k2))
      fun ν hν => doomed_check.2 fun _ => all_bind _ fun _ => ?_
    intro v
    refine doomed_check.2 fun _ => hT1 _ _ _ (doomed_ret.2 fun hb => hν ?_)
    exact (bitHolds_iff h3 h2 data s.2 0 0 0 ν.1 _ 0).1 hb
  · refine doomed_draw_of ∅ none fun _ _ => all_bind _ fun _ => all_bind _ fun _ => all_bind _ fun _ => ?_
    intro x
    refine doomed_check.2 fun _ => ?_
    set den := algebraMap E2 E4 (∏ k ∈ range (w + 4), (1 + drop nr st.2.2 k + o.2 (rtAt w k))) with hden
    set tab := tablePart w H (fun t => emb st.2.2 (nr + t)) (emb o.2) fun t => emb o.2 (rtAt w t)
    by_cases hp : ∀ k < w + 4, 1 + drop nr st.2.2 k + o.2 (rtAt w k) ≠ 0
    swap
    · exact doomed_draw_of ∅ none fun _ _ => doomed_check.2 fun e => absurd e hp
    have hp' : ∀ k < w + 4, 1 + emb st.2.2 (nr + k) + emb o.2 (rtAt w k) ≠ 0 := fun k hk e => hp k hk
      ((algebraMap E2 E4).injective (by rw [map_add, map_add, map_one, map_zero]; exact e))
    have eden : den = ∏ k ∈ range (w + 4), (1 + emb st.2.2 (nr + k) + emb o.2 (rtAt w k)) := by
      simp only [hden, map_prod, map_add, map_one]
      rfl
    have d0 : den ≠ 0 := eden ▸ prod_ne_zero_iff.2 fun k hk => hp' k (mem_range.1 hk)
    refine doomed_draw_of {ν : (Fin 2 → E2) × E2 | ν.2 ∈ {ρ | lam ρ (d.1.1 / den) = lam ρ (tab / den)}}
      ((chance_snd_le (fun _ => {ρ | lam ρ (d.1.1 / den) = lam ρ (tab / den)}) (by positivity) fun _ =>
        chance_lam fun e => hd ((div_left_inj' d0).1 e)).trans (div_card_le (by norm_num) hκ))
      fun ν hν => doomed_check.2 fun _ => ?_
    refine Doomed.bind (fun s hs => ?_)
      (over_sound (eq_sound 4) (mdeg_lam (leafQ_mdeg w H (emb o.2)) ν.2) (by exact_mod_cast hκ) List.nodup_range _ (by
        rw [wSum_lam wtEq_emb, show emb (fun k => drop nr st.2.2 k * o.2 (rtAt w k) / (1 + drop nr st.2.2 k + o.2 (rtAt w k))) =
          fun k => emb st.2.2 (nr + k) * emb o.2 (rtAt w k) / (1 + emb st.2.2 (nr + k) + emb o.2 (rtAt w k)) from
          funext fun k => by simp only [emb, map_div₀, map_mul, map_add, map_one, drop], wSum_leaf H _ hp', ← eden]
        exact hν))
    intro v
    refine doomed_check.2 fun hc => ?_
    obtain ⟨j, hj, hne⟩ : ∃ j < 2 ^ 2, point v j ≠ ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb s.2) x * H (4 * x + j) := by
      by_contra hn
      push Not at hn
      refine hs (hc.symm.trans (congrArg _ ?_))
      rw [leafQ, ← Fin.prod_univ_eq_prod_range
        (fun b => 1 + emb o.2 b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb s.2) x * H (4 * x + b))]
      exact prod_congr rfl fun b _ => by rw [← hn b b.2, point, dif_pos b.2]; rfl
    exact hT2 _ _ _ ⟨j, hj, hne⟩

/-- The bottom with one table of leaves. -/
theorem bottom_sound {nr w : ℕ} {κ : ℚ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hκ : 4 / (Fintype.card E2 : ℚ) ≤ κ)
    (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E4) (st : E4 × E2 × (ℕ → E2))
    (h : lam st.2.1 st.1 ≠ lam st.2.1 (ext2 nr (w + 4) (nibbles data H) (emb st.2.2))) :
    Doomed (ENNReal.ofReal κ) (Bits nr w data) (bottom nr w H st) := by
  have k0 : 0 ≤ κ := le_trans (by positivity) hκ
  have k2 : ((2 : ℕ) : ℚ) / Fintype.card E2 ≤ κ := div_card_le (by norm_num) hκ
  refine bottomWith_sound h3 h2 hκ data H _ (fun _ _ k hk => doomed_draw_of ∅ (by rwa [chance_empty])
    fun _ _ => doomed_check.2 fun _ => hk) (fun v s₂ k ⟨j, hj, hne⟩ => ?_) st h
  exact doomed_draw_of _ ((chance_join (t := fun j => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb s₂) x * H (4 * x + j))
      hj hne).trans k2) fun y hy => doomed_check.2 fun e => absurd (e.trans (join_leaves w H _ _)) hy

end Aggregate.Flat.Link
