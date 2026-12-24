import Frm.SigInv
import Frm.ConOffDef
namespace Frm.Con.Off
open Skel Skel.Dist Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

theorem sub_add {M : Type} [Mod K M] (a y : M) : a + y + smul (-1 : K) y = a := by
  have := Sig.add_neg a y (1 : K); rwa [Mod.one_smul] at this

variable {S} {p : Rat} (F : S.Fit p)
include F
theorem p_nonneg : 0 ≤ p := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (F.spread 0)
theorem hit_one (y d : Y) (m : In) (x : HX) : (unif S.uX).E (fun k => ind (decide (x = S.enc y (S.φ k + d) m))) ≤ p := by
  by_cases c : ∃ k, x = S.enc y (S.φ k + d) m
  · obtain ⟨k₀, rfl⟩ := c
    refine Rat.le_trans (E_mono _ fun k => ?_) (F.spread (S.φ k₀))
    by_cases e : S.enc y (S.φ k₀ + d) m = S.enc y (S.φ k + d) m
    · have := congrArg (· + smul (-1 : K) d) (F.inj _ _ _ _ _ e).1
      simp only [sub_add] at this
      simp [e, this]
    · simp only [e, decide_false, ind_false]; exact ind_nonneg _
  · refine Rat.le_trans (le_of_eq' ((E_congr _ fun k => ?_).trans (E_zero _))) (p_nonneg F)
    simp [show ¬ x = S.enc y (S.φ k + d) m from fun e => c ⟨k, e⟩]
/-- **A fresh image.** The point (y, φ k + d, m) has a value in τ with probability at most |τ| p. -/
theorem fresh_image (y d : Y) (m : In) (τ : Table HX HY) :
    (unif S.uX).E (fun k => ind (decide (look τ (S.enc y (S.φ k + d) m) ≠ none))) ≤ τ.length * p := by
  induction τ with
  | nil => exact le_of_eq' (((E_congr _ fun k => by simp [look]).trans (E_zero _)).trans (by simp))
  | cons e τ ih =>
    have a := hit_one F y d m e.1
    refine Rat.le_trans (E_mono _ (g := fun k => ind (decide (e.1 = S.enc y (S.φ k + d) m)) +
      ind (decide (look τ (S.enc y (S.φ k + d) m) ≠ none))) fun k => ?_) ?_
    · have n1 := ind_nonneg (decide (e.1 = S.enc y (S.φ k + d) m))
      have n2 := ind_nonneg (decide (look τ (S.enc y (S.φ k + d) m) ≠ none))
      by_cases c : e.1 = S.enc y (S.φ k + d) m
      · have := ind_le_one (decide (look (e :: τ) (S.enc y (S.φ k + d) m) ≠ none))
        simp only [c, decide_true, ind_true] at n2 ⊢; grind
      · have : look (e :: τ) (S.enc y (S.φ k + d) m) = look τ (S.enc y (S.φ k + d) m) := by
          obtain ⟨e1, e2⟩ := e; simp only [look]; rw [if_neg c]
        rw [this]; grind
    · rw [E_add, List.length_cons, Rat.natCast_add]; grind

end Frm.Con.Off
