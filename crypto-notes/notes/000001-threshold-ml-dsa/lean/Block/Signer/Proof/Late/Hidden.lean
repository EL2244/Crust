import Block.Signer.Proof.Late.Commit
/-! # A verdict that was never shown, and the step from the first simulator to the second -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure val)
open Chain (ePoint)
open Moulin.Proof.Chain (swapped)
open Moulin.Proof.Lines.Chain (eMatrix)
open Moulin.IdealSigner.Released (draws mean_draws_at val_defer val_le_one)
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing pick digest
set_option exponentiation.threshold 6000
variable [S : Setting] (G : Both)

omit S in
theorem most_lt (D : KeySet) : 0 ≤ D.most ∧ D.most ≤ 0.674 := by cases D <;> norm_num [KeySet.most]
theorem coin_misses {k : Params} (hk : k ∈ S.D.sets) (v : Fp) :
    .ofReal (1 - S.D.most) ≤ mean ((coin (publicChance k v)).map (v, ·)) fun x => ind (x.2 = false) := by
  rw [mean_map, mean_ind_eq, coin, PMF.ofFintype_apply]
  refine ENNReal.le_sub_of_add_le_right (by simp) ((add_le_add le_rfl ((min_le_left ..).trans (ENNReal.ofReal_le_ofReal (rates _ k hk v)))).trans_eq ?_)
  have := most_lt S.D
  rw [← ENNReal.ofReal_add (by linarith) this.1]; norm_num
theorem pure_ind (E : Prop) [Decidable E] : PMF.pure (decide E) true = ind E := by
  by_cases h : E
  · rw [decide_eq_true h, PMF.pure_apply_self, ind_pos h]
  · rw [decide_eq_false h, PMF.pure_apply_of_ne _ _ (by decide), ind_neg h]
theorem carried_last (o : Output) (j : Ghost) (I : j.Inv) : fixed (drop G) (bookLast o j.left) true ≤
    factor j.σ.log.length * mean j.right (midFin G o) + slack j.σ.log.length := by
  rw [bookLast, fixed_wins (read_at _ _)]
  refine pure_le fun ⟨k, hk, w⟩ => le_add_right ?_
  have m := most_lt S.D
  have main : .ofReal (1 - S.D.most) ≤ mean j.right (midFin G o) := by
    have low : ENNReal.ofReal (1 - S.D.most) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
    simp only [mean_right, midFin, fixed_unwritten, Ghost.at, seen_layers, pure_ind]
    rcases w with ⟨f, hf, ok, new⟩ | w
    swap; · exact low.trans (le_mean _ fun V _ => (ind_pos ⟨k, hk, .inr w⟩).ge)
    set y := muAt (seenH (drop G) j.T) k.1 f.1 ++ w1Encode (Shared.Gauss.Core.highOf (seenH (drop G) j.T) k.1 f.2) with hy
    refine le_trans ?_ (mean_ind_mono _ (E := fun V => ¬ Armed j.own V y) fun V _ n => ⟨k, hk, .inl ⟨f, hf, ok, if_neg n⟩⟩)
    rcases e : j.own y with _ | a
    · exact low.trans (le_mean _ fun V _ => (ind_pos fun ⟨a, h, _⟩ => nomatch e.symm.trans h).ge)
    obtain ⟨m, msg, mu, r, op, len, at'⟩ := I.owned y a e
    obtain ⟨τ, hτ, f⟩ := I.inside a m
    have adm := I.admitted.of hτ
    rw [mean_draws_at _ I.nodup m]
    refine le_trans ?_ (mean_mono _ (g := fun x => ind (x.2 = false)) fun x _ => le_mean _ fun V _ => ind_mono fun z ⟨b, hb, t⟩ => ?_)
    swap
    · cases e.symm.trans hb; rw [update_self, z] at t; cases t
    revert f
    rcases τ.stage with _ | _ | _ | _
    · exact nofun
    · rintro (f : _ = _); rw [f, joint, mean_bind]; exact le_mean _ fun v _ => coin_misses adm v
    · rintro (f : _ = _); rw [f]; exact coin_misses adm _
    · rintro ⟨⟨v, b⟩, f, rel⟩
      rw [f, mean_pure]
      cases b
      · exact low.trans (ind_pos rfl).ge
      · have : muAt (seenH (drop G) j.T) k.1 _ = mu :=
          (List.append_inj (hy.symm.trans at') (by rw [mu_eq, len]; exact Shared.Gauss.Core.length_muOf ..)).1
        exact (new (this ▸ List.mem_map_of_mem (f := Prod.snd) (rel rfl _ op))).elim
  have p : ENNReal.ofReal (1 - S.D.most) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [← ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, factor]
  exact mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ one_le_swapped)) main
theorem booked_le (A : Adversary) : (booked).chance A ≤
    (factor 0).toReal * redrawn true A + (slack 0 + .ofReal eMatrix).toReal := by
  obtain ⟨p, e, hp⟩ := on_eq A bookStart (bookHost) bookLast
  obtain ⟨p', e', hp'⟩ := redrawn_eq true A
  rw [booked, e, e']
  refine lazy_bound (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith [(most_lt S.D).2])).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.add_ne_top.2 ⟨by unfold slack; finiteness, ENNReal.ofReal_ne_top⟩) fun G => ?_
  rw [hp, hp', midValue, bookStart, spareStart, fixed_map, fixed_map, mean_map, mean_map, ← add_assoc, ← mean_mul, ← mean_add_const]
  have one (o s) : fixed (drop G) (bookLast o s) true ≤ 1 := PMF.coe_le_one _ _
  refine (mean_le_add_bad _ (B := fun y => ¬ Chain.Good y.2.1.1.1.2) (fun _ => val_le_one one _ _) fun y hy f => ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨u, i, σ, T⟩ := y
    cases support_fixed (E := fun y : Unit × Held => y.2.2 = (State.empty, fun _ => none)) _ (p := simStart real) (fun _ _ _ => rfl) _ hy
    let j : Ghost := ⟨i, .empty, fun _ => none, .empty, [], fun _ => .pure (0, false), fun _ => none⟩
    have := val_defer (h := fun x s => fixed (drop G) (bookHost x s)) (h' := mid true G) Ghost.left Ghost.right (fun j => factor j.σ.log.length) (fun j => slack j.σ.log.length) (Ghost.Inv) one
      (carried_last G) (fun x => steps G x) (A ()) j ⟨not_not.1 f, ⟨nofun, nofun⟩, sound_empty .., List.nodup_nil, nofun, fun _ _ _ => nofun, nofun⟩
    have a : j.at (fun _ => (0, false)) = ((i, (State.empty, fun _ => none), fun _ => (0, false)), 0, fun _ => none) := by
      simp only [Ghost.at, j]; congr <;> funext y <;> exact ite_self _
    rwa [mean_right, draws, mean_pure, a] at this
  · simp only [simStart, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, mean_const]
    rw [mean_unif_prod]; dsimp only; rw [mean_const, mean_ind]
    exact matrices
theorem spares (A : Adversary) (v : Gains) (M : ℕ) (hQ : S.C.attempts ≤ 2 ^ 60) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M)
    (small : Chain.Small v (34 * (M + 2)) S.C.attempts) :
    booked.chance A ≤ Form.late.price S.D ((spare real unwritten).chance A) - 1 / 2 ^ 200 := by
  obtain ⟨e0, e1, x0, x1⟩ := small
  have s0 := Hop.chance_nonneg (spare real unwritten) A
  have r0 : 0 ≤ redrawn true A := Hop.chance_nonneg _ _
  have a := (Proof.Chain.near_le r0 (redrawn_near A v M hv hM) (unredrawn A)).trans
    ((pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) x0) (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl e1)) x1) 2).trans
      (Proof.Chain.root_le s0 (by positivity) le_rfl))
  have sw := Proof.Chain.swapped_nonneg
  have m := most_lt S.D
  have k0 : 0 ≤ (1 - S.D.most)⁻¹ := inv_nonneg.2 (by linarith)
  have k1 : (1 - S.D.most)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have f : (factor 0).toReal ≤ (1 - S.D.most)⁻¹ * 1.000001 := by
    rw [factor, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal sw]
    exact mul_le_mul_of_nonneg_left (Proof.Chain.swapped_le ((Nat.sub_le ..).trans (hQ.trans (by norm_num)))) k0
  have d : (slack 0 + .ofReal eMatrix).toReal ≤ 1 / 2 ^ 199 + 1 / 2 ^ 4000 := by
    have c0 : 0 ≤ ePoint := by unfold ePoint; positivity
    have m0 : 0 ≤ eMatrix := by unfold eMatrix; positivity
    have one : swapped ≤ 1.000001 := by simpa using Proof.Chain.swapped_le (k := 1) (by norm_num)
    have q : (S.C.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hQ
    rw [ENNReal.toReal_add (by unfold slack; finiteness) ENNReal.ofReal_ne_top, slack]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal sw, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal m0,
      Nat.sub_zero]
    have : (S.C.attempts : ℝ) * (swapped * ((16 * S.C.attempts : ℕ) * ePoint)) ≤ 2 ^ 60 * (1.000001 * (16 * 2 ^ 60 * ePoint)) := by
      push_cast
      exact mul_le_mul q (mul_le_mul one (mul_le_mul_of_nonneg_right (by linarith) c0) (mul_nonneg (by positivity) c0) (by norm_num))
        (mul_nonneg sw (mul_nonneg (by positivity) c0)) (by norm_num)
    exact (add_le_add this le_rfl).trans (by norm_num [ePoint, eMatrix])
  have t : 4.1 * (2 ^ 21 * (1 / 2 ^ 4100)) + (1 / 2 ^ 199 + 1 / 2 ^ 4000) ≤ (1 / 2 ^ 198 - 1 / 2 ^ 200 : ℝ) := by norm_num
  have := (booked_le A).trans (add_le_add (mul_le_mul f a r0 (by positivity)) d)
  have u0 : (0 : ℝ) ≤ 2 ^ 21 * (1 / 2 ^ 4100) := by positivity
  simp only [Form.price, Form.factor, div_eq_mul_inv (1.0001 : ℝ)]
  generalize (2 ^ 21 * (1 / 2 ^ 4100) : ℝ) = u at *; generalize (1 / 2 ^ 199 + 1 / 2 ^ 4000 : ℝ) = u' at *
  generalize (1 / 2 ^ 198 : ℝ) = u'' at *; generalize (1 / 2 ^ 200 : ℝ) = u''' at *
  generalize (1 - S.D.most)⁻¹ = k at *; generalize (spare real unwritten).chance A = X at *
  nlinarith [mul_nonneg k0 s0, mul_le_mul_of_nonneg_right k1 u0]
end BlockSigner.Late
