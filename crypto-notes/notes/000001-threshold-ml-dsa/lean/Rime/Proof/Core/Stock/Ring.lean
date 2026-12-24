import Common.Tools.Challenge
import Common.Tools.Rounding
import Rime.Proof.Core.Stock.Plan
open Common
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function
open Common.Negacyclic (ev elt ext_ev ev_sum ev_scale ev_ringMul divNat_pair modNat_pair sum_abs_update foldl_inv)
open Common (size_le_iff)

theorem elt_app (A : Big) (v : Vec 7 Fq) (r : Fin 8) : elt (app A v) r = fun k => ∑ j, ringMul (A r j) v j k := by
  funext k; simp only [elt, app, divNat_pair, modNat_pair]
theorem app_scale (A : Big) (c : Fin 256 → ℤ) (v : Vec 7 Fq) : app A (scale c v) = scale c (app A v) := by
  refine ext_ev fun r => ?_
  rw [elt_app, ev_sum, ev_scale, elt_app, ev_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_ringMul, ev_ringMul, ev_scale]; ring
theorem app_add (A : Big) (v v' : Vec 7 Fq) : app A (v + v') = app A v + app A v' := by
  funext i; simp only [app, ringMul, Pi.add_apply, mul_add, sum_add_distrib]

def Light (s : (ℕ → ℤ) × ℕ) : Prop :=
  s.2 ≤ 256 ∧ (∀ k, s.2 ≤ k → s.1 k = 0) ∧ ∑ k ∈ range 256, |s.1 k| ≤ (s.2 : ℤ) - 196
theorem Light.step {c : ℕ → ℤ} {i j : ℕ} {x : ℤ} (h : Light (c, i)) (hi : i < 256) (hj : j ≤ i) (hx : |x| = 1) :
    Light (update (update c i (c j)) j x, i + 1) := by
  obtain ⟨-, h3, h4⟩ := h
  simp only at h3 h4
  refine ⟨by simp only; omega, fun k hk => ?_, ?_⟩
  · simp only at hk ⊢
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    exact h3 k (by omega)
  · have hc : update c i (c j) j = c j := by
      by_cases hji : j = i
      · subst hji; exact update_self ..
      · exact update_of_ne hji ..
    simp only
    rw [sum_abs_update _ (by omega), sum_abs_update _ hi, hc, h3 i le_rfl, hx]
    push_cast
    simp only [abs_zero]
    omega
def ballStep (o : Out) : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ := fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j (if (o (.ofNat _ ((i - 196) / 8))).val.testBit
    ((i - 196) % 8) then -1 else 1), i + 1) else (c, i)
theorem ball_eq (o : Out) (k : Fin 256) : Groups.Stock.ball o k =
    (((List.ofFn o).drop 8).foldl (ballStep o) (fun _ => 0, 196)).1 k := by
  unfold Groups.Stock.ball
  generalize (List.ofFn o).drop 8 = l
  rfl
theorem ballStep_light (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (hs : Light s) : Light (ballStep o s j) := by
  obtain ⟨c, i⟩ := s
  simp only [ballStep]
  split_ifs with h1 h2
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs
theorem ball_sum (o : Out) : ∑ k : Fin 256, |Groups.Stock.ball o k| ≤ 60 := by
  obtain ⟨h2, -, h4⟩ := foldl_inv Light (ballStep o) (ballStep_light o) ((List.ofFn o).drop 8)
    (fun _ => 0, 196) ⟨by simp, fun _ _ => rfl, by simp⟩
  rw [sum_range] at h4
  simp only [ball_eq]
  generalize List.foldl (ballStep o) _ _ = s at h2 h4 ⊢
  exact h4.trans (by omega)
theorem scale_small {n : ℕ} {c : Fin 256 → ℤ} (hc : ∑ k, |c k| ≤ 60) {s : Vec n ℤ} (hs : ∀ i, |s i| ≤ 2) (i) :
    |scale c s i| ≤ 120 := by
  simp only [scale, ringMul, Int.cast_id]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ e, |(if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)) *
      s (finProdFinEquiv (i.divNat, e))| ≤ |c (i.modNat - e)| * 2 := by
    intro e
    have : |if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)| = |c (i.modNat - e)| := by
      split_ifs <;> simp
    rw [abs_mul, this]
    exact mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)
  refine (sum_le_sum fun e _ => h1 e).trans ?_
  rw [← sum_mul, show (∑ e, |c (i.modNat - e)|) = ∑ e, |c e| from (Equiv.subLeft i.modNat).sum_comp fun e => |c e|]
  omega

theorem high_low (w : Fq) : w = 523776 * ((useHint false w).val : Fq) + ((decompose w).2 : ℤ) := by
  have hlt : (w.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt w
  have h0 : (0 : ℤ) ≤ w.val := Int.natCast_nonneg _
  have key : ∀ j r : ℤ, 523776 * (j % 16) + r = w.val ∨ 523776 * (j % 16) + r + 8380417 = w.val →
      w = 523776 * (((j : ZMod 16)).val : Fq) + r := by
    intro j r h
    have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
    rw [← hj] at h
    have hw : w = ((w.val : ℤ) : Fq) := by simp
    rcases h with h | h <;> rw [hw, ← h] <;> push_cast <;> simp [q_zero]
  refine key (decompose w).1 _ ?_
  (rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [q, Nat.cast_ofNat]
  split_ifs <;> simp only at * <;> omega
theorem high_near {r : Fq} {w : ZMod 16} {e : ℤ} (hr : r = 523776 * (w.val : Fq) + e)
    (e0 : -261888 < e) (e1 : e < 261888) : useHint false r = w := by
  have hw : w.val < 16 := ZMod.val_lt w
  have hv : (r.val : ℤ) = 523776 * w.val + e ∨ ((r.val : ℤ) = 523776 * w.val + e + 8380417 ∧ 523776 * (w.val : ℤ) + e < 0) := by
    by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
    · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
    · refine .inr ⟨val_of_int ?_ (by omega) (by omega), by omega⟩
      push_cast; rw [q_zero, add_zero]; exact hr
  have h0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
    rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [q, Bool.false_eq_true, if_false, cast, Nat.cast_ofNat]
  split_ifs <;> simp only at * <;> omega
theorem power2 (t : Fq) :
    (((Fin.ofNat 1024 ((t.val - modpm t.val 8192) / 8192).toNat).val : Fq) * 2 ^ 13) = t - (modpm t.val 8192 : ℤ) := by
  have hlt : (t.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt t
  have h0 : (0 : ℤ) ≤ t.val := Int.natCast_nonneg _
  have e : (((Fin.ofNat 1024 ((t.val - modpm t.val 8192) / 8192).toNat).val : ℤ) * 2 ^ 13) = t.val - modpm t.val 8192 := by
    simp only [Fin.val_ofNat]
    unfold modpm
    split_ifs <;> omega
  have := congrArg (Int.cast (R := Fq)) e
  push_cast at this
  rwa [ZMod.natCast_zmod_val] at this

theorem highs : Highs := by
  intro A s1 y s2 o hs t t0 t1 w c u ct0 hu hc i
  have e1 : (fun i => ((t1 i).val * 2 ^ 13 : Fq)) = t - modq t0 := funext fun i => power2 (t i)
  have e2 : app A (modq y + scale c (modq s1)) - scale c (t - modq t0) = u + ct0 := by
    rw [app_add, app_scale, scale_sub, scale_add]
    simp only [u, ct0, w]
    abel
  rw [e1, e2, Pi.add_apply]
  have lo : ((decompose (u i)).2).natAbs ≤ 261767 :=
    (size_le_iff (v := fun i => (decompose (u i)).2)).1 (Nat.le_of_lt_succ hu) i
  have lc : (centred ct0 i).natAbs ≤ 261887 := size_le_iff.1 (Nat.le_of_lt_succ hc) i
  have ls : |scale c s2 i| ≤ 120 := scale_small (ball_sum o) hs i
  rw [abs_le] at ls
  have hd := high_low (u i)
  have back : useHint (decide (useHint false (u i + ct0 i) ≠ useHint false (u i))) (u i + ct0 i) = useHint false (u i) :=
    useHint_back (e := (decompose (u i)).2 + centred ct0 i)
      (by push_cast; rw [← add_assoc, ← hd, centred, ZMod.coe_valMinAbs]) (by omega) (by omega) (by simp)
  rw [back]
  refine (high_near (e := (decompose (u i)).2 + scale c s2 i) ?_ (by omega) (by omega)).symm
  have : ((scale c s2 i : ℤ) : Fq) = scale c (modq s2) i := congrFun (modq_scale c s2) i
  push_cast
  rw [← add_assoc, ← hd, this]
  simp only [u, Pi.sub_apply, sub_add_cancel]
end Shared.Games.Roster.Core.Stock
