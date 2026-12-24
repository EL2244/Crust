import Moulin.Proof.Engine.Tail
import MoulinUnaided.Proof.EngineWitness.DeclSix
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
open MoulinUnaided.Engine.Witness.Decl
open Moulin.Engine.Sound (Narrow narrow_chance)

theorem Decl.pow2_le {e : ℝ} (he : 100 ≤ e) : 3 * pow2 (-e) ≤ nano 1 := by
  rw [pow2, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Tail.two_rpow_le he) (by norm_num)).trans (by norm_num))
theorem Decl.narrow_congr {G : Setup} {D D' : Scene G} (h : D.s = D'.s) (x : FirstDraws G) : Narrow D x = Narrow D' x := by
  obtain ⟨_, _, _, _, _, _, _⟩ := D
  obtain ⟨_, _, _, _, _, _, _⟩ := D'
  obtain rfl := h
  rfl
theorem Decl.miss_five (N A B C D : Prop) :
    miss (A ∧ B ∧ C ∧ D) ≤ miss (N → A) + (miss (N → B) + miss C) + miss D + miss N :=
  (miss_mono (P' := (((N → A) ∧ (N → B) ∧ C) ∧ D) ∧ N) fun h => ⟨h.1.1.1 h.2, h.1.1.2.1 h.2, h.1.1.2.2, h.1.2⟩).trans
    ((miss_and _ _).trans (add_le_add ((miss_and _ _).trans (add_le_add ((miss_and _ _).trans
      (add_le_add le_rfl (miss_and _ _))) le_rfl)) le_rfl))
theorem declinesOn {G : Setup} {s : Crs G} {t : Moulin.Engine.Task G} {L : Layout G} (j : Party G) {sc : Tape G → Coins G → Scene G}
    (hL : L.Fits t) (hs : Scenes s t L sc) (f : Coins G → Coin3) :
    mean (lawD false (taped j)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
      if τ.Goes (sc τ c) j (challenge (f c)) then 0 else 1) ≤ 1963 / 10000000 + long false s := by
  let U := PMF.uniformOfFintype (Coins G)
  let p := lawD false (taped j)
  have h1 : mean p (fun τ => mean U fun c => miss (Narrow (sc τ c) τ.x)) = long false s := by
    let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
    refine (Moulin.Base.mean_congr _ fun τ _ => (Moulin.Base.mean_congr _ fun c _ => congrArg miss (narrow_congr (D' := D) (hs τ c).1 τ.x)).trans
      (Moulin.Base.mean_const _ _)).trans ((mean_taped_x false j fun x => miss (Narrow D x)).trans ?_)
    exact (Moulin.Base.mean_congr _ fun x _ => ite_miss.symm).trans (narrow_chance false D j)
  have h2 := t16_out j hs
  have h3 : mean p (fun τ => mean U fun c => miss (Narrow (sc τ c) τ.x → τ.E3 (sc τ c))) ≤ nano 152588 :=
    (Moulin.Base.mean_comm _ _ _).trans_le (Moulin.Base.mean_le _ fun c _ => t15_out j hL hs c)
  have h4 : mean p (fun τ => mean U fun c => miss (τ.E4 (challenge (f c)))) ≤ nano 43234 + nano 1 :=
    (Moulin.Base.mean_comm _ _ _).trans_le (Moulin.Base.mean_le _ fun c _ => (t17_out j (f c)).trans (add_le_add le_rfl
      ((mul_le_mul' (ENNReal.ofReal_le_of_le_toReal (by norm_num)) ((Tail.tails G).2 (f c))).trans (pow2_le (by norm_num)))))
  have h5 : mean p (fun τ => mean U fun c => miss ((sc τ c).Binds {j} 1 (challenge (f c))
      (τ.sent (sc τ c) j (challenge (f c))) (τ.z (challenge (f c))))) ≤ nano 5 :=
    (Moulin.Base.mean_comm _ _ _).trans_le (Moulin.Base.mean_le _ fun c _ => own18_out j (sc · c) (f c))
  refine le_trans (Moulin.Base.mean_mono _ fun τ _ => Moulin.Base.mean_mono _ fun c _ =>
    ite_miss.trans_le (miss_five (Narrow (sc τ c) τ.x) _ _ _ _)) ?_
  simp only [Moulin.Base.mean_add]
  refine (add_le_add (add_le_add (add_le_add h2 (add_le_add h3 h4)) h5) h1.le).trans (add_le_add ?_ le_rfl)
  rw [nano_add (by norm_num) (by norm_num), nano_add (by norm_num) (by norm_num), nano_add (by norm_num) (by norm_num),
    nano_add (by norm_num) (by norm_num), show (1963 / 10000000 : ℝ≥0∞) = (1963 : ℕ) / (10000000 : ℕ) by norm_num,
    frac_eq _ (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem declinesAt : DeclinesAt := fun _ _ _ _ j _ _ _ hL _ hs => declinesOn j hL hs (·.2.2)
theorem declines : Declines := fun G t L j sc hG ht hL hj hs => by
  refine (Moulin.Base.mean_mono _ fun s _ => declinesAt G s t L j (sc s) hG ht hL hj (hs s)).trans ?_
  rw [Moulin.Base.mean_add, Moulin.Base.mean_const]
  refine (add_le_add le_rfl (((Tail.tails G).1 false).trans (pow2_le (by norm_num)))).trans ?_
  rw [show (1963 / 10000000 : ℝ≥0∞) = (1963 : ℕ) / (10000000 : ℕ) by norm_num, frac_eq _ (by norm_num),
    show (197 / 1000000 : ℝ≥0∞) = (197 : ℕ) / (1000000 : ℕ) by norm_num, frac_eq _ (by norm_num), nano,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinUnaided.Engine.Witness
