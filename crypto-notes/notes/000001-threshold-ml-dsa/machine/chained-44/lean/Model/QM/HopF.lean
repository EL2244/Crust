import Model.QM.GameF
import Model.QM.Bridge
import Model.PF2.Low
import Model.Lighter.StUniq
namespace E2E.QM
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab fkey envLaw reL cb4
set_option exponentiation.threshold 3000
variable {R : HReg}

theorem fullY : Full (univ Y) := ⟨nodup_univ, mem_univ⟩
theorem rootY : (((univ Y).length : Nat) : Rat) * ((1 / 2 ^ 256 : Rat) * (1 / 2 ^ 256)) = 1 := by
  have c : card Y = 2 ^ 512 := by rw [card_fun, card_fin, card_fin]
  rw [show (univ Y).length = 2 ^ 512 from c]
  decide +kernel
theorem ar1 {x a b c u r : Rat} (h1 : x ≤ a + c) (h2 : a ≤ b + (u + r)) {d : Rat} (h3 : c ≤ d) : x ≤ b + (u + (r + d)) := by grind
theorem ar2 {a s o r u : Rat} (h1 : a ≤ s + r) (h2 : s ≤ o) (hu : 0 ≤ u) : a ≤ o + (u + r) := by grind
theorem ar3 {a o r : Rat} (h1 : a ≤ 1) (h2 : 0 ≤ o) (hr : 0 ≤ r) : a ≤ o + (1 + r) := by grind
theorem ar4 {w x u v l d : Rat} (h1 : w ≤ x + (u + l)) (h2 : u ≤ v) (h3 : d + (v + l) ≤ w) :
    d ≤ x ∧ 0 ≤ w - (d + (v + l)) ∧ w - (d + (v + l)) ≤ x - d := by grind
theorem reL_nonneg (n m : Nat) : 0 ≤ reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 n m := by
  unfold reL
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  exact Rat.mul_nonneg (z _) (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (z _) (by decide +kernel))
    (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (by decide) (z _)))) (Rat.mul_nonneg (z _) (by decide +kernel)))
theorem cb4_nn (q : Nat) : 0 ≤ cb4 q * (1 / 2 ^ 512) := by
  unfold cb4; exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (by decide +kernel)
theorem winO_nonneg (E k w n A) : 0 ≤ winO E k w n A := E_nonneg _ fun _ => (KL.fin_test ..).1

theorem pts_len {K : Lighter.Layer} (hK : K.Fit) (A : Mat) (μ : Y) (w : Lighter.Vq) (d : Y) : (K.pointsAt A μ w d).length ≤ 32 := by
  unfold Lighter.Layer.pointsAt Lighter.Layer.points; rw [List.length_map]; exact (hK.2 _ _).1
attribute [local irreducible] Lighter.Layer.pointsAt Lighter.Layer.Uniq Lighter.Level.matLaw Dist.unif
theorem uniq65 : Lighter.level44.matLaw.E (fun M => ind (decide (¬ KL.Uniq M))) ≤ 1 / 2 ^ 2800 := by
  have := Lighter.Layer.uniq_rare LF.KL_ok LF.KL_full.1
  unfold Dist.Pr at this
  exact this

theorem at_key (hR : StmtRe) (hB : StBlocksQ) (hO : StOut) (hc : StmtColl cb4) (E : Env) (k : FKey) (n q m : Nat) (T : QF R) (b : Bud T q m) :
    val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) ≤ (draws Lighter.wideN 0 2097).E (fun w => winO E k w n (flatT T)) +
      (ind (decide (¬ KL.Uniq (cutA (E.xa k.rho)))) +
        (reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 (q + 98 * m + 3) (3 * m) + cb4 (q + 99 * m + 2) * (1 / 2 ^ 512))) := by
  obtain ⟨⟨C, c1, c2⟩, g⟩ := hB R E k n q m T b
  have c := hc Bytes Y R (univ Y) (1 / 2 ^ 256) fullY rootY C _ c1
  rw [show (1 / 2 ^ 256 : Rat) * (1 / 2 ^ 256) = 1 / 2 ^ 512 by decide +kernel] at c
  refine ar1 c2 ?_ c
  have r0 := reL_nonneg (q + 98 * m + 3) (3 * m)
  refine Rat.le_trans (E_mono _ (g := fun w => winO E k w n (flatT T) + (ind (decide (¬ KL.Uniq (cutA (E.xa k.rho)))) +
    reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 (q + 98 * m + 3) (3 * m))) fun w => ?_) ?_
  · by_cases u : KL.Uniq (cutA (E.xa k.rho))
    · refine ar2 (hR Bytes Y RQ Y R (reOf (cutA (E.xa k.rho))) (univ Y) _ _ 32 (by decide +kernel) (by decide +kernel) fullY
        (fun x d => ?_) (fun x p => ?_) _ _ _ (g w).1 (g w).2) (hO R E k w n T) (ind_nonneg _)
      · exact pts_len LF.KL_fit _ x.1 x.2 d
      · have o := Lighter.Layer.Sp.one_point LF.KL_fit LF.KL_ok u x.1 x.2 p
        unfold Dist.Pr
        exact Rat.le_trans (le_of_eq' (E_congr (Dist.unif (univ Y)) fun d => congrArg ind (decide_eq_decide.2 Iff.rfl))) o
    · rw [decide_eq_true u, ind_true]; exact ar3 (val_le_one ..) (winO_nonneg ..) r0
  · rw [E_add]
    exact Rat.add_le_add_left.2 (E_le_const _ (Rat.add_nonneg (ind_nonneg _) r0) fun _ _ => Rat.le_refl)

theorem hopFQ (hR : StmtRe) (hB : StBlocksQ) (hO : StOut) (hb : StOutBud) (hL : StLowQ) (hc : StmtColl cb4) : StmtFQ := by
  intro R H hH n q m T b hδ
  have l := hL hb R H hH n m T fun E => (b E).2
  dsimp only at l
  have l0 := Rat.add_nonneg (reL_nonneg (q + 98 * m + 3) (3 * m)) (cb4_nn (q + 99 * m + 2))
  unfold δQ restQ at hδ ⊢
  have a : envLaw.E (fun E => win2 E n (T E)) ≤ envLaw.E fun E => fkey.E fun k =>
      (if k.pass then (draws Lighter.wideN 0 2097).E fun w => winO E k w n (flatT (T E)) else 0) +
        (ind (decide (¬ KL.Uniq (cutA (E.xa k.rho)))) +
          (reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 (q + 98 * m + 3) (3 * m) + cb4 (q + 99 * m + 2) * (1 / 2 ^ 512))) :=
    E_mono _ fun E => by
      unfold win2
      refine E_mono _ fun k => ?_
      split
      · exact at_key hR hB hO hc E k n q m (T E) (b E)
      · rw [Rat.zero_add]; exact Rat.add_nonneg (ind_nonneg _) l0
  generalize reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 (q + 98 * m + 3) (3 * m) + cb4 (q + 99 * m + 2) * (1 / 2 ^ 512) = L at l0 hδ a ⊢
  simp only [E_add] at a
  have c : envLaw.E (fun _ => fkey.E fun _ => L) ≤ L := E_le_const _ l0 fun _ _ => E_le_const _ l0 fun _ _ => Rat.le_refl
  have u : (envLaw.E fun E => fkey.E fun k => ind (decide (¬ KL.Uniq (cutA (E.xa k.rho))))) ≤ 1 / 2 ^ 2800 := by
    rw [Lw.env_ix fun E k => ind (decide (¬ KL.Uniq (cutA (E.xa k.rho))))]
    simp only [Lw.Ix.mat]
    exact Lw.mat_part (fun M => ind (decide (¬ KL.Uniq M))) (fun _ => ind_nonneg _) uniq65
  obtain ⟨d1, d2, d3⟩ := ar4 (Rat.le_trans a (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 c))) u hδ
  exact Rat.le_trans (pow_le_pow_left d2 d3 _) (l d1)

end E2E.QM
