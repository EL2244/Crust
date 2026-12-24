import Moulin.IdealSigner.Proof.Released.Commit
import Moulin.IdealSigner.Proof.Released.Rate
/-! # A verdict that was never shown, and the step from the first simulator to the second -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure val)
open Moulin.Proof.Chain (eCell swapped eMatrix)
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
set_option exponentiation.threshold 6000
variable (C : Caps) (G : Both)

theorem coin_misses (k : Size) (v : Fp) :
    .ofReal 0.393 ≤ mean ((coin (publicChance k.row v)).map (v, ·)) fun x => ind (x.2 = false) := by
  rw [mean_map, mean_ind_eq, coin, PMF.ofFintype_apply]
  refine ENNReal.le_sub_of_add_le_right (by simp) ((add_le_add le_rfl ((min_le_left ..).trans (ENNReal.ofReal_le_ofReal (rate k v)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
theorem pure_ind (E : Prop) [Decidable E] : PMF.pure (decide E) true = ind E := by
  by_cases h : E
  · rw [decide_eq_true h, PMF.pure_apply_self, ind_pos h]
  · rw [decide_eq_false h, PMF.pure_apply_of_ne _ _ (by decide), ind_neg h]
theorem carried_last (o : Output) (j : Ghost) (I : j.Inv C) : fixed (drop G) (bookLast o j.left) true ≤
    factor C j.σ.log.length * mean j.right (midFin G o) + slack C j.σ.log.length := by
  rw [bookLast, fixed_wins (read_at _ _)]
  refine pure_le fun ⟨k, hk, w⟩ => le_add_right ?_
  have main : .ofReal 0.393 ≤ mean j.right (midFin G o) := by
    have low : ENNReal.ofReal 0.393 ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
    simp only [mean_right, midFin, fixed_unwritten, Ghost.at, seen_layers, pure_ind]
    rcases w with ⟨f, hf, ok, new⟩ | w
    swap; · exact low.trans (le_mean _ fun V _ => (ind_pos ⟨k, hk, .inr w⟩).ge)
    set y := muAt (seenH (drop G) j.T) k.1 f.1 ++ w1Encode (Shared.Gauss.Core.highOf (seenH (drop G) j.T) k.1 f.2) with hy
    refine le_trans ?_ (mean_ind_mono _ (E := fun V => ¬ Armed j.own V y) fun V _ n => ⟨k, hk, .inl ⟨f, hf, ok, if_neg n⟩⟩)
    rcases e : j.own y with _ | a
    · exact low.trans (le_mean _ fun V _ => (ind_pos fun ⟨a, h, _⟩ => nomatch e.symm.trans h).ge)
    obtain ⟨m, msg, mu, r, op, len, at'⟩ := I.owned y a e
    obtain ⟨τ, -, f⟩ := I.inside a m
    rw [mean_draws_at _ I.nodup m]
    refine le_trans ?_ (mean_mono _ (g := fun x => ind (x.2 = false)) fun x _ => le_mean _ fun V _ => ind_mono fun z ⟨b, hb, t⟩ => ?_)
    swap
    · cases e.symm.trans hb; rw [update_self, z] at t; cases t
    revert f
    rcases τ.stage with _ | _ | _ | _
    · exact nofun
    · rintro (f : _ = _); rw [f, joint, mean_bind]; exact le_mean _ fun v _ => coin_misses _ v
    · rintro (f : _ = _); rw [f]; exact coin_misses ..
    · rintro ⟨⟨v, b⟩, f, rel⟩
      rw [f, mean_pure]
      cases b
      · exact low.trans (ind_pos rfl).ge
      · have : muAt (seenH (drop G) j.T) k.1 _ = mu :=
          (List.append_inj (hy.symm.trans at') (by rw [mu_eq, len]; exact Shared.Gauss.Core.length_muOf ..)).1
        exact (new (this ▸ List.mem_map_of_mem (f := Prod.snd) (rel rfl _ op))).elim
  have p : ENNReal.ofReal 0.393 ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  rw [← ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, factor]
  exact mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ one_le_swapped)) main
theorem booked_le (A : Adversary) : (booked C).chance A ≤
    (factor C 0).toReal * redrawn C true A + (slack C 0 + .ofReal eMatrix).toReal := by
  obtain ⟨p, e, hp⟩ := on_eq A bookStart (bookHost C) bookLast
  obtain ⟨p', e', hp'⟩ := redrawn_eq C true A
  rw [booked, e, e']
  refine lazy_bound (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by norm_num)).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.add_ne_top.2 ⟨by unfold slack; finiteness, ENNReal.ofReal_ne_top⟩) fun G => ?_
  rw [hp, hp', midValue, bookStart, spareStart, fixed_map, fixed_map, mean_map, mean_map, ← add_assoc, ← mean_mul, ← mean_add_const]
  have one (o s) : fixed (drop G) (bookLast o s) true ≤ 1 := PMF.coe_le_one _ _
  refine (mean_le_add_bad _ (B := fun y => ¬ Fine y.2.1.1.1.2) (fun _ => val_le_one one _ _) fun y hy f => ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨u, i, σ, T⟩ := y
    cases support_fixed (E := fun y : Unit × Held => y.2.2 = (State.empty, fun _ => none)) _ (p := simStart real) (fun _ _ _ => rfl) _ hy
    let j : Ghost := ⟨i, .empty, fun _ => none, .empty, [], fun _ => .pure (0, false), fun _ => none⟩
    have := val_defer (h := fun x s => fixed (drop G) (bookHost C x s)) (h' := mid C true G) Ghost.left Ghost.right (fun j => factor C j.σ.log.length) (fun j => slack C j.σ.log.length) (Ghost.Inv C) one
      (carried_last C G) (fun x => steps C G x) (A ()) j ⟨not_not.1 f, sound_empty .., List.nodup_nil, nofun, fun _ _ _ => nofun, nofun⟩
    have a : j.at (fun _ => (0, false)) = ((i, (State.empty, fun _ => none), fun _ => (0, false)), 0, fun _ => none) := by
      simp only [Ghost.at, j]; congr <;> funext y <;> exact ite_self _
    rwa [mean_right, draws, mean_pure, a] at this
  · simp only [simStart, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, mean_const]
    rw [mean_unif_prod]; dsimp only; rw [mean_const, mean_ind]
    exact le_of_eq_of_le (congrArg _ (Set.ext fun _ => not_forall)) Proof.Test.matrices
theorem spares : Spares := fun C A v M hQ hv hM ⟨e0, e1, x0, x1⟩ => by
  have s0 := Hop.chance_nonneg (spare C real unwritten) A
  have r0 : 0 ≤ redrawn C true A := Hop.chance_nonneg _ _
  have a := (Proof.Chain.near_le r0 (redrawn_near C A v M hv hM) (unredrawn C A)).trans
    ((pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) x0) (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl e1)) x1) 2).trans
      (Proof.Chain.root_le s0 (by positivity) le_rfl))
  have sw := Proof.Chain.swapped_nonneg
  have f : (factor C 0).toReal ≤ 2.5446 := by
    rw [factor, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal sw]
    exact (mul_le_mul_of_nonneg_left (Proof.Chain.swapped_le ((Nat.sub_le ..).trans (hQ.trans (by norm_num)))) (by norm_num)).trans (by norm_num)
  have d : (slack C 0 + .ofReal eMatrix).toReal ≤ 1 / 2 ^ 199 + 1 / 2 ^ 4000 := by
    have c0 : 0 ≤ eCell := by unfold eCell; positivity
    have m0 : 0 ≤ eMatrix := by unfold eMatrix; positivity
    have one : swapped ≤ 1.000001 := by simpa using Proof.Chain.swapped_le (k := 1) (by norm_num)
    have q : (C.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hQ
    rw [ENNReal.toReal_add (by unfold slack; finiteness) ENNReal.ofReal_ne_top, slack]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal sw, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal m0,
      Nat.sub_zero]
    have : (C.attempts : ℝ) * (swapped * ((16 * C.attempts : ℕ) * eCell)) ≤ 2 ^ 60 * (1.000001 * (16 * 2 ^ 60 * eCell)) := by
      push_cast
      exact mul_le_mul q (mul_le_mul one (mul_le_mul_of_nonneg_right (by linarith) c0) (mul_nonneg (by positivity) c0) (by norm_num))
        (mul_nonneg sw (mul_nonneg (by positivity) c0)) (by norm_num)
    exact (add_le_add this le_rfl).trans (by norm_num [eCell, eMatrix])
  have t : 2.5446 * (2 ^ 21 * (1 / 2 ^ 4996)) + (1 / 2 ^ 199 + 1 / 2 ^ 4000) ≤ (1 / 2 ^ 198 - 1 / 2 ^ 200 : ℝ) := by norm_num
  have := (booked_le C A).trans (add_le_add (mul_le_mul f a r0 (by norm_num)) d)
  unfold late
  generalize (2 ^ 21 * (1 / 2 ^ 4996) : ℝ) = u at *; generalize (1 / 2 ^ 199 + 1 / 2 ^ 4000 : ℝ) = u' at *
  generalize (1 / 2 ^ 198 : ℝ) = u'' at *; generalize (1 / 2 ^ 200 : ℝ) = u''' at *
  nlinarith
end Moulin.IdealSigner.Released
