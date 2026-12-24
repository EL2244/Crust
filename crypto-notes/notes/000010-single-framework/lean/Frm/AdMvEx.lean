import Frm.AdMvMain
import Frm.AdWMain
import Frm.AdEngInst
namespace Frm.Ad.Mv
open Skel Skel.Dist Classical Lean.Grind
open Frm.Mod (smul)
section
variable {K Pt : Type}
noncomputable def keys (u : Dist K) (z : K) : List Pt → Dist (Pt → K)
  | [] => .pure fun _ => z
  | i :: l => (keys u z l).bind fun α => u.map (put α i)
theorem keys_fresh {u : Dist K} (hu : u.mass = 1) (z : K) : ∀ (l : List Pt) k, k ∈ l → ∀ F : (Pt → K) → Rat,
    (keys u z l).E F = (keys u z l).E fun α => u.E fun a => F (put α k a)
  | i :: l, k, h, F => by
    simp only [keys, E_bind, E_map]
    by_cases e : k = i
    · subst e; simp only [put_twice, E_const, hu, Rat.one_mul]
    · rw [keys_fresh hu z l k ((List.mem_cons.1 h).resolve_left e)]
      conv => rhs; rw [keys_fresh hu z l k ((List.mem_cons.1 h).resolve_left e)]
      refine E_congr _ fun α => ?_
      simp only [put_comm _ e, put_twice, E_const, hu, Rat.one_mul]
      rw [E_comm]
end
theorem guess_field {K O : Type} [Field K] [Mod K O] {u : List K} (hn : u.Nodup) : Guess O (unif u) (u.length : Rat)⁻¹ := by
  have nn : (0 : Rat) ≤ (u.length : Rat)⁻¹ := by
    by_cases h : u.length = 0
    · rw [h]; simp
    · exact Rat.le_of_lt (Rat.inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero h))
  refine ⟨nn, fun y y' t w ne => ?_⟩
  have one : ∀ a b : K, t = smul a y + (w + smul (-a) y') → t = smul b y + (w + smul (-b) y') → a = b := fun a b h1 h2 =>
    Classical.byContradiction fun n => ne (by
      have f : ∀ c : K, smul c y + (w + smul (-c) y') = w + smul c (y + smul (-1 : K) y') := fun c => by
        rw [Mod.smul_add, ← Mod.mul_smul, show c * -1 = -c by grind, ← Mod.add_assoc (K := K), ← Mod.add_assoc (K := K),
          Mod.add_comm (K := K) w]
      rw [f] at h1 h2
      have can : ∀ p q r : O, p + q = p + r → q = r := fun p q r h => by
        have := congrArg (smul (-1 : K) p + ·) h
        simp only [← Mod.add_assoc (K := K), Mod.add_comm (K := K) (smul (-1 : K) p) p, Lss.add_neg, Mod.zero_add (K := K)] at this
        exact this
      have e := can _ _ _ (h1.symm.trans h2)
      have z : smul (a - b) (y + smul (-1 : K) y') = 0 := by
        rw [show a - b = a + -1 * b by grind, Mod.add_smul, Mod.mul_smul, e, Lss.add_neg]
      have z' := congrArg (smul (a - b)⁻¹) z
      rw [← Mod.mul_smul, show (a - b)⁻¹ * (a - b) = 1 by have : a - b ≠ 0 := by grind
                                                          grind, Mod.one_smul, Lss.smul_zero] at z'
      exact can (smul (-1 : K) y') _ _ (by rw [Mod.add_comm (K := K), z', Mod.add_comm (K := K), Lss.add_neg]))
  have cnt : ∀ l : List K, l.Nodup → lsum l (fun a => ind (decide (t = smul a y + (w + smul (-a) y')))) ≤ 1 := fun l hl => by
    induction l with
    | nil => simp [lsum]
    | cons a l ih =>
      rw [lsum_cons]
      by_cases c : t = smul a y + (w + smul (-a) y')
      · have : lsum l (fun b => ind (decide (t = smul b y + (w + smul (-b) y')))) = lsum l fun _ => 0 := lsum_congr fun b hb => by
          rw [decide_eq_false fun x => (List.nodup_cons.1 hl).1 (one a b c x ▸ hb)]; rfl
        rw [this, lsum_zero]; have := ind_le_one (decide (t = smul a y + (w + smul (-a) y'))); grind
      · rw [decide_eq_false c]; have := ih (List.nodup_cons.1 hl).2; simp only [ind] at this ⊢; grind
  unfold Pr; rw [E_unif]
  have := Rat.mul_le_mul_of_nonneg_left (cnt u hn) nn
  rwa [Rat.mul_one] at this

end Frm.Ad.Mv
