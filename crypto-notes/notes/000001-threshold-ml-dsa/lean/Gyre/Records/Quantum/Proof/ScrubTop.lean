import Gyre.Records.Quantum.Proof.ScrubDefs
import Gyre.Records.Quantum.Proof.ScrubTouch
import Gyre.Records.Quantum.Proof.KeptDeal
/-! # Scrubs, from its two halves and the bound on a touch -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Function Prog
open Finset hiding val
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted.Scrub (val val_seq val_le_one Close close_read close_guess close_each fills)
open scoped ENNReal
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc mat Γ H E} (NG N : ℕ)

theorem dead (g : Stage) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (s : Mem p π × Log p π) (U)
    (hs : Stop z s) : val law₂ (A.serve (host g z ω enc mat Γ H E) s) (fun y => Common.ind (Wins 2 z H E NG N y.1 y.2)) U = 0 := by
  rw [val, mean_lawWith_serve]
  refine le_antisymm (mean_le _ fun r hr => (ind_neg fun w => ?_).le) zero_le
  have : Stop z r.2.1 := lawWith_inv (Inv := fun u : (Mem p π × Log p π) × Known p π => Stop z u.1)
    (fun x u hu r hr => stop_stays g z ω enc mat Γ H E x u hu r hr ▸ hu) A hs r hr
  exact this.elim w.1 fun t => by have := w.2; rw [if_pos t] at this; exact absurd this (by decide)
theorem run (hn : NearStep) (hc : CleanStep) (he : Injective enc) (hω : Injective ω.2) (hz : Apart z)
    {A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)} {a : ℕ} (hA : Law.Calls Sum.isRight A a)
    (s : Mem p π × Log p π) (U) (g : Good 2 z ω enc s U) (h : Stop z s ∨ Clean s.1 U) :
    val law₂ (A.serve (host 1 z ω enc mat Γ H E) s) (fun y => Common.ind (Wins 2 z H E NG N y.1 y.2)) U ≤
      val law₂ (A.serve (host 2 z ω enc mat Γ H E) s) (fun y => Common.ind (Wins 2 z H E NG N y.1 y.2)) U + a * (p.N * (2 ^ 256)⁻¹) := by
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
      fun a m l l' U e => run_logEq _ _ _ _ _ _ _ _ 2 NG N _ m e U).trans ?_
    show _ ≤ val _ (_ >>= _) _ _ + _
    rw [val_seq, val_seq, ← Nat.sub_add_cancel hA.1, Nat.cast_add, add_mul, ← add_assoc]
    gcongr
    rw [← mean_const (lawWith _ _ U) (_ * _), ← mean_add]
    exact mean_mono _ fun r hr => ih r.1.1 (hA.2 _) r.1.2 r.2 (good_step kept he hω hz x g r hr) (hc p π z ω enc mat Γ H E x s.1 s.2 U g h r hr)
/-- On given seeds and draws, a win in game 1 is a win by the rule of game 2, or a touch. -/
theorem winsAt_le (hn : NearStep) (hc : CleanStep) (he : Injective enc) (hω : Injective ω.2) (hz : Apart z) {𝒜 : Adversary p π} {a : ℕ}
    (hA : Law.Calls Sum.isRight (𝒜 z.public) a) : winsAt 1 z ω enc mat Γ H E NG N 𝒜 ≤ winsAt 2 z ω enc mat Γ H E NG N 𝒜 + a * (p.N * (2 ^ 256)⁻¹) +
      mean (ends z ω enc mat Γ H E (𝒜 z.public)) fun r => Common.ind (Touch z r.2.1.1.book) := by
  have := run (mat := mat) (Γ := Γ) (H := H) (E := E) NG N hn hc he hω hz hA _ _ (good_empty ..)
    (.inr ⟨by simp [Mem.empty], fun _ _ _ _ h => (h rfl).elim⟩)
  simp only [winsAt, Gyre.Late.Chain.lazy_ro, mean_map]
  refine le_trans ?_ (add_le_add this le_rfl)
  rw [val, mean_lawWith_serve, mean_lawWith_serve, ends, ← mean_add]
  refine mean_mono _ fun r _ => (ind_mono fun w => ?_).trans (ind_or_le ..)
  refine (Classical.em _).symm.imp (fun t => ⟨w.1, ?_⟩) id
  have := w.2
  rwa [if_neg t] at this ⊢
theorem _root_.Gyre.Records.Typed.Lifted.scrubs_of (hn : NearStep) (hc : CleanStep) : Scrubs := by
  intro p π _ enc mat Γ _ H E 𝒜 NG N a fair ha
  let W (g z) := mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Apart z ∧ Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜
  have fin (g) : mean (Env.closed.law (seeds (n := p.N) π)) (W g) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)
  have again (F : Seeds p.N π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
      mean (Env.closed.law (seeds π)) fun z => mean (unif (Tag π.seats → Slot π → Key)) fun u => F (keyed z u) := by
    simp only [Env.mean_law, seeds, keyed, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]
  have all : mean (Env.closed.law (seeds π)) (W 1) ≤ mean (Env.closed.law (seeds π)) (W 2) +
      (a * (p.N * (2 ^ 256)⁻¹) + (2 * p.N * a + linked π * π.slots : ℕ) * (2 ^ 256)⁻¹) := by
    rw [again (W 1), again (W 2), ← mean_add_const]
    refine mean_mono _ fun z _ => ?_
    unfold W
    rw [mean_comm, mean_comm (unif (Tag π.seats → Slot π → Key)), ← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    by_cases h : Apart z ∧ Injective ω.2
    · have h' (u) : Apart (keyed z u) ∧ Injective ω.2 := h
      simp only [ind_pos (h' _), one_mul]
      refine (mean_mono _ fun u _ => winsAt_le NG N hn hc fair.2.2.2 h.2 (h' u).1 (ha _)).trans ?_
      rw [mean_add, mean_add_const, add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl (touch_le ω enc mat Γ H E h.1 (ha z.public)))
    · have h' (u) : ¬ (Apart (keyed z u) ∧ Injective ω.2) := h
      simp [ind_neg (h' _)]
  refine (toReal_le_add (fin 2) (by finiteness) all).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  push_cast; ring
end Gyre.Records.Typed.Lifted.Scrub
