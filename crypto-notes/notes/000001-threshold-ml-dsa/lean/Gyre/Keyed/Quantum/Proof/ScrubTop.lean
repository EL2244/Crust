import Gyre.Keyed.Quantum.Proof.ScrubDefs
import Gyre.Keyed.Quantum.Proof.RedrawTop
import Gyre.Keyed.Quantum.Proof.KeptDeal
import Gyre.Late.Proof.ChainLaw
/-! # Scrubs, from its two halves -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Scrub
open Common Gyre.Circuit Gyre.Engine Classical Finset Function Prog
open scoped ENNReal
variable {p : Setup} {π : Primitives} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc mat Γ H E} (NG N : ℕ)

theorem dead (g : Stage) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (s : Mem p π × Log p π) (U)
    (hs : Clash s.2) : val law₂ (A.serve (host g z ω enc mat Γ H E) s) (fun y => Common.ind (Wins H E NG N y.1 y.2)) U = 0 := by
  rw [val, mean_lawWith_serve]
  exact le_antisymm (mean_le _ fun r hr => (ind_neg fun w => w.1
    (lawWith_inv (Inv := fun u : (Mem p π × Log p π) × Part p π => Clash u.1.2) (fun x u hu => clash_stays x u hu) A hs r hr)).le) zero_le
theorem run (hn : NearStep) (hc : CleanStep) (he : Injective enc) (hω : Injective ω.2)
    {A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)} {a : ℕ} (hA : Law.Calls Sum.isRight A a)
    (s : Mem p π × Log p π) (U) (g : Good 2 z ω enc s U) (h : Clash s.2 ∨ Clean s.1 U) :
    val law₂ (A.serve (host 1 z ω enc mat Γ H E) s) (fun y => Common.ind (Wins H E NG N y.1 y.2)) U ≤
      val law₂ (A.serve (host 2 z ω enc mat Γ H E) s) (fun y => Common.ind (Wins H E NG N y.1 y.2)) U + a * (p.N * (2 ^ 256)⁻¹) := by
  induction A generalizing a s U with
  | ret y => exact le_self_add
  | draw l k ih =>
    show mean (PMF.bind _ _) _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, mean_bind, ← mean_const l (a * _), ← mean_add]
    exact mean_mono _ fun b hb => ih b (hA b hb) s U g h
  | ask x k ih =>
    rcases h with h | h
    · rw [dead NG N 1 _ s U h]; exact zero_le
    refine (hn p π z ω enc mat Γ H E x s.1 s.2 U g h _ (fun r => (k r.1).serve (host 1 z ω enc mat Γ H E) r.2) _ (fun _ => ind_le_one _)
      fun a m l l' U e => run_logEq _ _ _ _ _ _ _ _ NG N _ m e U).trans ?_
    show _ ≤ val _ (_ >>= _) _ _ + _
    rw [val_seq, val_seq, ← Nat.sub_add_cancel hA.1, Nat.cast_add, add_mul, ← add_assoc]
    gcongr
    rw [← mean_const (lawWith _ _ U) (_ * _), ← mean_add]
    exact mean_mono _ fun r hr => ih r.1.1 (hA.2 _) r.1.2 r.2 (good_step kept he hω x g r hr) (hc p π z ω enc mat Γ H E x s.1 s.2 U h r hr)
theorem _root_.Gyre.Keyed.Typed.Lifted.scrubs_of (hn : NearStep) (hc : CleanStep) : Scrubs := by
  intro p π enc mat Γ _ H E 𝒜 NG N a _ _ _ he ha
  have fin (g) : (mean (Env.closed.law (seeds (n := p.N) π)) fun z => mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (winsAt_le_one ..)
  have all : (mean (Env.closed.law (seeds (n := p.N) π)) fun z => mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Injective ω.2) * winsAt 1 z ω enc mat Γ H E NG N 𝒜) ≤ (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
        mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Injective ω.2) * winsAt 2 z ω enc mat Γ H E NG N 𝒜) + a * (p.N * (2 ^ 256)⁻¹) := by
    rw [← mean_const (Env.closed.law (seeds π)) (a * _), ← mean_add]
    refine mean_mono _ fun z _ => ?_
    rw [← mean_const (unif (Late.Draws (kinds p π))) (a * _), ← mean_add]
    refine mean_mono _ fun ω _ => ?_
    by_cases hω : Injective ω.2
    · simp only [ind_pos hω, one_mul, winsAt, Late.Chain.lazy_ro, mean_map]
      exact run NG N hn hc he hω (ha _) _ _ (good_empty ..) (.inr ⟨by simp [Mem.empty], fun _ _ _ _ h => (h rfl).elim⟩)
    · simp [ind_neg hω]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin 2, by finiteness⟩) all).trans ?_
  rw [ENNReal.toReal_add (fin 2) (by finiteness)]
  refine add_le_add le_rfl ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [div_eq_mul_inv]
  have : (0 : ℝ) ≤ a * (p.N * (2 ^ 256)⁻¹) := by positivity
  linarith
end Gyre.Keyed.Typed.Lifted.Scrub
