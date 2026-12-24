import Ml87.Glaze.Moulin.Proof.Engine.HopAgree
import Ml87.Glaze.Moulin.Proof.Engine.HopView
-- A copy of `Moulin.Proof.Engine.HopCk`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Ψ : (Field G → O) → ℝ≥0∞}

def ckOn (b : Fin 3 → O) : Field G → O
  | .line .ca => b 0 | .cm g => low (b 1) g | .line (.cb g) => low (b 2 + Θ • b 1) g | _ => 0
def ckPut (a : O) (m b : Fin 42 → O) : Field G → O | .line .ca => a | .cm g => m g | .line (.cb g) => b g | _ => 0
theorem agree_ckPut {a a' : O} {m m' b b' : Fin 42 → O} (ha : Cong Q0 a a') (hm : ∀ g, Cong Q (m g) (m' g))
    (hb : ∀ g, Cong Q0 (b g) (b' g)) : Agree (G := G) (ckPut a m b) (ckPut a' m' b') := fun f => by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp only [ckPut, modOf, Relation.mod, Cong.refl, ha, hm, hb]
theorem ckOn_eq (b : Fin 3 → O) : ckOn (G := G) b = ckPut (b 0) (low (b 1)) (low (b 2 + Θ • b 1)) := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp only [ckOn, ckPut]
theorem low_add (x y : O) (g : Fin 42) : low (x + y) g = low x g + low y g := strand_add ..
theorem low_smul (a : ℤ) (x : O) (g : Fin 42) : low (a • x) g = a • low x g := strand_smul ..
theorem mean_covers (φ : O → O → (Fin 42 → O) → (Fin 42 → O) → ℝ≥0∞) :
    mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128))
      (fun v => φ (v 0) (v 1) (fun g => nth v (2 + g)) fun g => nth v (44 + g)) =
    mean (bell 1) fun c => mean (bell 1) fun e => mean (Subgaussian.pi fun _ => bell 128) fun n => mean (Subgaussian.pi fun _ => bell 128) (φ c e n) := by
  have h := mean_pi_two (fun i : Fin (2 + (42 + 42)) => bell (if i.val < 2 then 1 else 128)) (Fin.castAdd_injective _ _)
    (Fin.natAdd_injective _ _) (fun k k' h => by have := congrArg Fin.val h; simp at this; omega)
    fun a b => φ (a 0) (a 1) (fun g => b (g.castAdd 42)) fun g => b (g.natAdd 42)
  simp only [Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, (show ∀ k, ¬ 2 + k < 2 by omega), if_false,
    mean_pi_append] at h
  refine .trans (mean_ext _ fun v => ?_) (h.trans ?_)
  · congr 1 <;> exact funext fun g => (dif_pos (by omega)).trans (congrArg v (Fin.ext (by simp; try omega)))
  · rw [mean_pi_update _ 0]
    refine mean_ext _ fun c => ?_
    simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact mean_pi_eval (fun _ => bell 1) 1 fun e => mean (Subgaussian.pi fun _ => bell 128) fun n => mean (Subgaussian.pi fun _ => bell 128) (φ c e n)
theorem ck_real (hΨ : Fair Ψ) (A : Fin 3 → Fin 1 → O) {s : Crs G} (ha : s.ca = pos Q0 (A 0 0)) (hm : s.cm = A 1 0)
    (hb : s.cb = pos Q0 (A 2 0 + Θ • A 1 0)) :
    mean (Subgaussian.pi fun _ : Fin 1 => bell 1) (fun k => mean (Subgaussian.pi fun _ : Fin 3 => bell 1) fun e =>
      Ψ (ckOn fun i => pos Q (∑ j, A i j * k j + e i))) =
    mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128)) fun v => Ψ (coverReal s v) := by
  let φ (c e : O) (n n' : Fin 42 → O) := Ψ (ckPut (s.ca * c + e) (fun g => low (s.cm * c) g + n g)
    fun g => low (s.cb * c) g + Θ • n g + n' g)
  have hv (v : Fin 86 → O) : Ψ (coverReal s v) = φ (v 0) (v 1) (fun g => nth v (2 + g)) fun g => nth v (44 + g) := by
    refine congrArg Ψ (funext fun f => ?_)
    rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp only [coverReal, ckPut]
  have hk (c : O) (e : Fin 3 → O) : Ψ (ckOn fun i => pos Q (A i 0 * c + e i)) = φ c (e 0) (low (e 1)) (low (e 2)) := by
    rw [ckOn_eq]
    refine hΨ _ _ (agree_ckPut ?_ (fun g => ?_) fun g => ?_)
    · rw [ha]
      exact ((cong_pos _ _).of_dvd Q0_dvd).trans (((cong_pos _ _).mul (.refl _ _)).add (.refl _ _)).symm
    · rw [hm, ← low_add]
      exact cong_low (cong_pos _ _) g
    · rw [hb, ← low_smul, ← low_add, ← low_add]
      refine cong_low ((((cong_pos _ _).add ((cong_pos _ _).smul _)).of_dvd Q0_dvd).trans (.symm ?_)) g
      rw [show A 2 0 * c + e 2 + Θ • (A 1 0 * c + e 1) = (A 2 0 + Θ • A 1 0) * c + Θ • e 1 + e 2 by
        rw [smul_add, add_mul, smul_mul_assoc]; abel]
      exact (((cong_pos _ _).mul (.refl _ _)).add (.refl _ _)).add (.refl _ _)
  simp only [Fin.sum_univ_one, hv, hk]
  rw [mean_covers φ]
  refine (mean_pi_eval _ 0 fun c => mean (Subgaussian.pi fun _ => bell 1) fun e => φ c (e 0) (low (e 1)) (low (e 2))).trans
    (mean_ext _ fun c => (mean_pi_three _ fun a b b' => φ c a (low b) (low b')).trans (mean_ext _ fun a => ?_))
  exact (mean_ext _ fun b => mean_low _ (φ c a (low b))).trans (mean_low _ fun n => mean (Subgaussian.pi fun _ => bell 128) (φ c a n))
theorem ck_flat (hΨ : Fair Ψ) :
    mean (Subgaussian.pi fun _ : Fin 3 => even 1 Q) (fun b => Ψ (ckOn b)) = mean flatLaw fun u => Ψ (coverFlat u) := by
  have hu (u : Field G → O) : coverFlat u = ckPut (u (.line .ca)) (fun g => u (.cm g)) fun g => u (.line (.cb g)) := by
    funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp only [coverFlat, ckPut]
  simp only [hu, ckOn_eq, flatLaw, Base.mean_map, Field.merged, Relation.merged]
  rw [mean_pi_three _ fun a b c => Ψ (ckPut a (low b) (low (c + Θ • b))), mean_pi_update _ (Field.line .ca)]
  simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, Field.line.injEq]
  refine .trans ?_ (mean_of_map (even_pos (one_dvd _) Q_pos Q0_dvd) _)
  refine mean_ext _ fun a => .trans ?_ (mean_pi_two _ (e := Field.cm) (e' := fun g => Field.line (.cb g))
    (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) (by simp) fun m b => Ψ (ckPut (pos Q0 a) m b)).symm
  refine .trans (mean_ext _ fun b => ?_) (mean_low _ fun m => mean (Subgaussian.pi fun _ => even 128 Q0) fun b => Ψ (ckPut (pos Q0 a) m b))
  refine .trans ?_ (mean_pi_map (fun _ => even 128 Q) (fun _ => pos Q0) (fun _ => even_pos (by norm_num) Q_pos Q0_dvd)
    fun b' => Ψ (ckPut (pos Q0 a) (low b) b'))
  refine .trans ?_ (mean_low _ fun n => Ψ (ckPut (pos Q0 a) (low b) fun g => pos Q0 (n g)))
  refine .trans (mean_ext _ fun c => ?_) (mean_of_map (even_shift (one_dvd _) Q_pos dvd_rfl (In_any (Θ • b)))
    fun c => Ψ (ckPut (pos Q0 a) (low b) fun g => pos Q0 (low c g)))
  exact hΨ _ _ (agree_ckPut (cong_pos _ _).symm (fun _ => .refl _ _) fun g =>
    ((cong_pos _ _).trans ((cong_low (cong_pos _ _) g).of_dvd Q0_dvd)).symm)
end Moulin.Engine.Hop
