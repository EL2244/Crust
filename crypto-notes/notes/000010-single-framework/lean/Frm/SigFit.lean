import Frm.MacAcc
import Frm.SigInst
namespace Frm.Sig
open Skel Skel.Dist Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

theorem shift_all {u : List X} (hn : u.Nodup) (hu : ∀ x, x ∈ u) (t : X) (G : X → Rat) : (unif u).E (fun z => G (z + t)) = (unif u).E G := by
  rw [E_unif, E_unif]; congr 1
  have one : ∀ z, G (z + t) = lsum u fun w => if z + t = w then G w else 0 := fun z => (lsum_ite_eq hn (hu _) G).symm
  rw [lsum_congr fun z _ => one z, lsum_comm]
  refine lsum_congr fun w _ => ?_
  have back : w + smul (-1 : K) t + t = w := by have := Mac.mac_true (K := K) w t 1; rwa [Mod.one_smul] at this
  rw [lsum_congr (g := fun z => if w + smul (-1 : K) t = z then G w else 0) fun z _ => ?_]
  · exact lsum_ite_eq hn (hu _) fun _ => G w
  · by_cases c : z + t = w
    · have := add_neg (K := K) z t 1
      rw [Mod.one_smul, c] at this
      rw [if_pos c, if_pos this]
    · rw [if_neg c, if_neg fun d => c (by rw [← d, back])]
/-- **Fit** for nonces uniform on all of X and an injective φ, with p = 1 / |X|. -/
theorem fit_all (hn : S.uX.Nodup) (hu : ∀ x, x ∈ S.uX) (hφ : ∀ a b, S.φ a = S.φ b → a = b)
    (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') : S.Fit (S.uX.length : Rat)⁻¹ where
  ne h := by have := hu 0; rw [h] at this; cases this
  shift := shift_all (K := K) hn hu
  spread r := by
    have nn : (0 : Rat) ≤ (S.uX.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
    unfold Pr
    by_cases c : ∃ d0, S.φ d0 = r
    · obtain ⟨d0, rfl⟩ := c
      rw [E_unif, lsum_congr (g := fun d => if d0 = d then 1 else 0) fun d _ => ?_, lsum_ite_eq hn (hu d0) fun _ => 1, Rat.mul_one]
      · exact Rat.le_refl
      · by_cases e : d0 = d
        · subst e; simp [ind]
        · rw [if_neg e]; exact congrArg ind (decide_eq_false fun v => e (hφ _ _ v).symm)
    · exact E_le_const _ nn fun d _ => Rat.le_trans (le_of_eq' (congrArg ind (decide_eq_false fun v => c ⟨d, v⟩))) nn
  inj := he

/-- Why a slot serves one input: two responses on one nonce reveal (c − c') x. -/
theorem reuse (x k : X) (c c' : K) : k + smul c x + smul (-1 : K) (k + smul c' x) = smul (c - c') x := by
  rw [Mod.smul_add, Lss.add4 (K := K), ← Mod.mul_smul, ← Mod.add_smul, show c + -1 * c' = c - c' by grind]
  have := add_neg (K := K) 0 k 1
  rw [Mod.one_smul, Mod.zero_add (K := K)] at this
  rw [this, Mod.zero_add (K := K)]

theorem lin_seed (a : Nat) : Lin K [0, 2 * a + 1, 2 * a + 2] fun v : Nat → X => ((0, v (2 * a + 2)) : Y × X) :=
  ⟨fun _ _ r => Prod.ext (zero_lin r) rfl, fun _ _ h => by rw [h (2 * a + 2) (by simp)]⟩
theorem lin_resp' (a : Nat) (c : K) :
    Lin K [0, 2 * a + 1, 2 * a + 2] fun v : Nat → X => ((0, v (2 * a + 1) + v (2 * a + 2) + smul c (v 0)) : Y × X) :=
  ⟨fun u v r => Prod.ext (zero_lin r) (by
    show _ + _ + (_ + _) + smul c (_ + _) = _ + _ + _ + smul r (_ + _ + _)
    rw [Mod.smul_add, Mod.smul_add, Mod.smul_add, Lss.add4 (K := K) (u (2 * a + 1)), Lss.add4 (K := K), ← Mod.mul_smul, ← Mod.mul_smul,
      show c * r = r * c by grind]),
   fun _ _ h => by rw [h (2 * a + 1) (by simp), h (2 * a + 2) (by simp), h 0 (by simp)]⟩

end Frm.Sig
