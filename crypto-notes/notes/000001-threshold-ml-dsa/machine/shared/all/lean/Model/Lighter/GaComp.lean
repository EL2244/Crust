import Model.Lighter.GaSmp
import Model.Lighter.GaCompA
/-! Composition over all calls. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
theorem hop_renyi {H : Ana} (hK : K.Fit) (hH : H.Holds K) (hA : H.bad A = false) (hs : K.Short s) (hk : ∀ R ∈ K.rows, R.KeyTest s)
    (sd tt : Nat → Nat) (ζ : Int) {T : Prog Call Ans Sol} {Q : Nat} (h2 : Prog.Budget Call.isSample T Q)
    (hδ : Q * (H.F ^ 32 * H.δ) ≤ K.winR sb A s sd tt (K.realLaws sb A s) ζ T) :
    (K.winR sb A s sd tt (K.realLaws sb A s) ζ T - Q * (H.F ^ 32 * H.δ)) ^ (H.b + 1)
      ≤ H.C Q * K.winR sb A s sd tt (K.simLaws sb A H.toSims (K.abar A s)) ζ T ^ H.b := by
  obtain ⟨_, p1, p2, p3, _, _, p4, p5⟩ := hH.pos
  have hF := one_le_pow p3 32
  have hc : ∀ p : Row × Nat × (Nat → Nat → Int) × (Nat → Bool), ∃ C, p.1 ∈ K.rows → 1 ≤ p.2.1 → p.2.1 ≤ 63 →
      Close (H.F ^ 32 * H.δ) (K.realSmp sb A s p.1 p.2.1 p.2.2.1 p.2.2.2) C ∧
      RenyiLe H.b C ((K.simLaws sb A H.toSims (K.abar A s)).smp p.1 p.2.1 p.2.2.1 p.2.2.2) ((H.F ^ 32) ^ (H.b + 1) * H.ρ) := fun p => by
    by_cases h : p.1 ∈ K.rows ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 63
    · obtain ⟨C, hC⟩ := smp_cut (sb := sb) hK hH hA hs hk h.1 h.2.1 h.2.2 p.2.2.1 p.2.2.2
      exact ⟨C, fun _ _ _ => hC⟩
    · exact ⟨.zero, fun a b c => absurd ⟨a, b, c⟩ h⟩
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice hc
  have hg : Test fun r : Sol × Flat Rec => K.fin sb A ζ (K.abar A s) r.1 r.2.tbl r.2.used := fun r => K.fin_test sb A ζ _ _ _ _
  have a := close_run (K := K) (sb := sb) (A := A) (sd := sd) (tt := tt) (D := K.realLaws sb A s) (smp := fun R f xa void => C (R, f, xa, void))
    (Rat.mul_nonneg (Rat.le_trans (by decide) hF) p1) (fun R hR f a b xa void => (hC (R, f, xa, void) hR a b).1) h2 (.init .done) _ hg
  have b := (renyi_run (K := K) (sb := sb) (A := A) (sd := sd) (tt := tt)
    (D := ⟨(K.realLaws sb A s).key, (K.realLaws sb A s).conv, fun R f xa void => C (R, f, xa, void)⟩)
    (D' := K.simLaws sb A H.toSims (K.abar A s)) p4 p5 (one_le_mul' (one_le_pow hF (H.b + 1)) p2) (hH.key s hs)
    (fun V => hH.blind _ fun r _ => blind_le hs V r) (fun R hR f a b xa void => (hC (R, f, xa, void) hR a b).2) h2 (.init .done)).preserve hg
  refine Rat.le_trans (pow_le_pow_left ?_ ?_ _) b
  · exact (Rat.le_iff_sub_nonneg _ _).1 hδ
  · unfold winR winOf
    generalize Dist.E _ _ = u at a ⊢
    generalize Dist.E _ _ = w at a ⊢
    grind
end Lighter.Layer
