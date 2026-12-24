import Pingo.Game.Engine.Run
import Pingo.Masks.Main
import Pingo.Squares.Main
import Pingo.Relation.Main
/-! All signers of an honest run send their roots, but for a small chance. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)} {L : Layout Γ}

/-- One masked `κ` under a fixed name misses its length with chance at most `2⁻⁵¹` over the tapes. -/
theorem kappa_rare (hr : Γ.row ∈ Coin.rows) {x : Fin 128 → ℤ} (hx : ∀ t, |x t| ≤ 2 ^ 27) (pid : Dig) (n j : Place Γ) :
    mean (unif (Tapes Γ)) (fun T => ind (∃ t, ¬ Relation.Fits (Relation.kappaSize + Γ.row.extra)
      (x t + value (without j (piecesAt T L (.kappa pid n (L.S j) t)))))) ≤ 2⁻¹ ^ 51 := by
  let B := Fin 128 × Sets Γ.row.T Γ.row.f → Fin 256 → Bool
  let read (T : Tapes Γ) : B := fun y => T (L.group y.2) (.piece (.kappa pid n (L.S j) y.1))
  let plant (b : B) (T : Tapes Γ) : Tapes Γ := fun G => fun
    | .piece (.kappa p m i t) => if h : (p, m, i) = (pid, n, L.S j) ∧ ∃ U, L.group U = G then b (t, h.2.choose) else T G (.piece (.kappa p m i t))
    | c => T G c
  have inj : Injective L.group := fun U V e => Subtype.ext (compl_injective (map_injective _ e))
  have h₁ b T : read (plant b T) = b := funext fun y => by
    have k : ∃ U, L.group U = L.group y.2 := ⟨_, rfl⟩
    simp only [read, plant]
    rw [dif_pos ⟨trivial, k⟩, inj k.choose_spec]
  have h₂ b T : plant (read T) (plant b T) = T := by
    funext G c
    rcases c with _ | (_ | _ | _) | _ | _ | _ <;> try rfl
    simp only [plant]
    split_ifs with h
    · obtain ⟨e, k⟩ := h
      cases e
      simp only [read, k.choose_spec]
    · rfl
  have := (Masks.overflowProof Γ.row hr).2 j (Fin 128) (Fin 128) 256 id (fun _ => 14) (fun _ => 0) (by simp) fun _ => by decide
  rw [← mean_ind, Masks.streams, mean_map'] at this
  refine le_trans ?_ (((mean_read read plant h₁ h₂ _).trans (congrArg (mean · _) (unif_inst ..))).trans_le this)
  exact mean_ind_mono _ fun T _ ⟨t, h⟩ => ⟨t, x t, hx t, h⟩
theorem unfit_rare (hr : Γ.row ∈ Coin.rows) {part : Party Γ → Finset (Party Γ) → Part}
    (h : ∀ n j, Γ.Active n j → (part (L.S j) (L.team n)).Passes Γ.row) (pid : Dig) :
    mean (unif (Tapes Γ)) (fun T => ind (∃ j, Unfit L T (part (L.S j)) pid j)) ≤ (Γ.row.T * Γ.row.T : ℕ) * 2⁻¹ ^ 51 := by
  let E (y : Place Γ × Place Γ) (T : Tapes Γ) := Γ.Active y.1 y.2 ∧ ∃ t, ¬ Relation.Fits (Relation.kappaSize + Γ.row.extra)
    ((part (L.S y.2) (L.team y.1)).kappa t + value (without y.2 (piecesAt T L (.kappa pid y.1 (L.S y.2) t))))
  refine (mean_ind_mono _ fun T _ ⟨j, n, t, _, a, k⟩ => (⟨(n, j), mem_univ _, a, t, k⟩ : ∃ y ∈ univ, E y T)).trans
    ((mean_ind_exists_le _ _ E).trans ((sum_le_card_nsmul _ _ (2⁻¹ ^ 51) fun y _ => ?_).trans_eq (by simp)))
  by_cases a : Γ.Active y.1 y.2
  · refine (mean_ind_mono _ fun T _ k => k.2).trans (kappa_rare hr (fun t => ?_) ..)
    exact ((Squares.room _ _ (h _ _ a)).2.2.2.1 (Relation.allTuned _ hr).deviation t).le.trans (by norm_num [Relation.kappaSize])
  · exact mean_le _ fun _ _ => (ind_neg fun k => a k.1).trans_le zero_le

/-- The value is a name that meets `P`. -/
def NameIn (P : Dig → Prop) : (z : κ.Ora) → κ.Ans z → Prop
  | .inl (.other (.digest (.pool ..))), v => P v
  | _, _ => False
theorem name_rare (P : Dig → Prop) (Q y) : mean (lawWith (ro (lawsAll κ)) (judged κ L C Q y) fun _ => none)
    (fun r => ind (∃ z v, r.2 z = some v ∧ NameIn P z v)) ≤ (Γ.row.T + 1 : ℕ) * mean (unif Dig) fun v => ind (P v) := by
  refine rare_marked (lawsAll κ) (W := NameIn P) (fun z => ?_) (judged_calls (pool_calls y) fun _ => Bool.toNat_le _)
  by_cases k : ∃ x, z = .inl (poolAt x)
  · obtain ⟨x, rfl⟩ := k
    rw [show isPool (κ := κ) (.inl (poolAt x)) = true from decide_eq_true ⟨x, rfl⟩, Bool.toNat_true, Nat.cast_one, one_mul]
    rfl
  · refine mean_le _ fun v _ => (ind_neg fun n => k ?_).trans_le zero_le
    unfold NameIn at n
    split at n
    · exact ⟨(_, _), rfl⟩
    · exact n.elim

theorem engineRoots : EngineRoots := fun Γ κ C L h pass => by
  refine (adv_eq fun r c pid => ¬ κ.Passed L r.2 c pid ∨ ∃ j, r.2 j = none).trans_le ?_
  let a : ℝ≥0∞ := (Γ.row.T * last (G := κ.own) (κ.lay L) : ℕ) * (15 / 2 ^ 256)
  let b : ℝ≥0∞ := (Γ.row.T + 1 : ℕ) * ((Γ.row.T * Γ.row.T : ℕ) * 2⁻¹ ^ 51)
  have top : b ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
  refine (ENNReal.toReal_mono (b := a + b) (ENNReal.add_ne_top.2 ⟨count_top _, top⟩) (mean_le _ fun _ _ => mean_le _ fun d hd => ?_)).trans ?_
  · refine (mean_mono _ (g' := fun T => a + (Γ.row.T + 1 : ℕ) * mean (unif Dig) fun pid => ind (∃ j, Unfit L T (d.2.2 (L.S j)) pid j))
      fun T _ => mean_le _ fun S _ => ?_).trans ?_
    · refine le_trans (mean_ind_mono _ fun ⟨b, U⟩ m k => ?_) ((mean_ind_or_le ..).trans (add_le_add (node_rare h.2.1 _ _) (name_rare _ _ _)))
      refine or_iff_not_imp_left.2 fun no => ?_
      obtain ⟨r, pid, rfl, n, z, p, q⟩ := judged_mem h.on m no
      obtain ⟨j, e⟩ := k.resolve_left (not_not.2 q)
      obtain ⟨_, q⟩ := q
      refine ⟨κ.name L r.1.1, pid, n, j, by_contra fun f => ?_⟩
      have := (q j).2.2.2.2
      rw [z, p, if_neg f, e] at this
      obtain ⟨_, _, e, -⟩ := this
      cases e
    · rw [mean_add, mean_const, mean_mul, mean_comm]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (mean_le _ fun pid _ => unfit_rare h.1 (pass d hd) pid))
  · have t : (Γ.row.T : ℝ) ≤ 17 := by exact_mod_cast few h.on
    have t0 : (0 : ℝ) ≤ Γ.row.T := Nat.cast_nonneg _
    have f := figure_le h.on
    rw [ENNReal.toReal_add (count_top _) top, count_real, Nat.cast_mul]
    simp only [b, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    have : ((Γ.row.T : ℝ) + 1) * (Γ.row.T * Γ.row.T) ≤ 18 * (17 * 17) := by gcongr; linarith
    nlinarith
end Pingo.Game.Engine
