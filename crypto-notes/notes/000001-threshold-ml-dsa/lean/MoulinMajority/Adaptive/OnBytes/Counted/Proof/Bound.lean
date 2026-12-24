import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Main
import MoulinMajority.Adaptive.Counted.Proof.Bound
/-! # The bounds from the laws of the programs -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
open Common Moulin.Proof MoulinMajority.Counted.Below
open Adaptive.Code (near loss_le)
variable {G : Setup} {α : Type}

/-- Each call of the adversary is one call of the same sort on the wire. -/
theorem calls_onWire {A : Counted.Adversary G α} (f : Bool → Bool) {n} (h : ∀ i, Law.Calls (fun z => f z.isOra) (A i) n) (i) :
    Law.Calls (fun z => f z.isOra) (Counted.onWire A i) n :=
  Law.calls_mono (Hop.calls_via (k := 1) (h i) fun z => by cases z <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) (one_mul n).le
theorem bounded : Bounded := by
  intro G k x y η E c F A pre S ok hA f hs n hn hq
  have z (j) : (0 : ℝ) ≤ x.ε * Counted.spent k x y η (c j) := by positivity
  have e (j) : (x.ε * Counted.spent k x y η (c j) : ENNReal) = .ofReal (x.ε * Counted.spent k x y η (c j)) := by
    rw [ENNReal.ofReal_mul x.ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  simp only [Counted.Follows, e] at f
  have fit : Fits k (Counted.onWire A) n x.M := ⟨ok, hs, hn, calls_onWire id hq, calls_onWire (!·) hA.1⟩
  have join {w a b c d a' : ℝ} (h : w ≤ a + b + c + d) (l : a ≤ a') : w ≤ a' + (b + c + d) := by linarith
  have U (a') := join (a' := a') (unforgeable G k _ n x.M fit)
  set B := reduced (k := k) (Counted.onWire A)
  have one (all κ) (h : κ < G.maxKeys) := nma_le (z 0) fun i => near ((f κ h i).1 all)
  have nn (F) : 0 ≤ World.rom.nma65 true F := ENNReal.toReal_nonneg
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3
  refine ⟨U _ (loss_le (first_nonneg · B _ _) fun κ h => add_le_add (by linarith [one false κ h]) le_rfl),
    join (secret G k _ n x.M pre fit) (loss_le
      (fun κ => add_nonneg (add_nonneg (nn _) (add_nonneg (nn _) (by positivity))) (by unfold fixedPoint; positivity))
      fun κ h => add_le_add (by linarith [one true κ h, nma_le z1 fun i => near (f κ h i).2.1]) le_rfl),
    fun L l l' => U _ (loss_le (first_nonneg · B _ _) fun κ h => add_le_add ?_ le_rfl),
    U _ (loss_le (first_nonneg · B _ _) fun κ h => add_le_add ?_ le_rfl)⟩
  · exact ((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l l').1 pre S (2 ^ 38) _).1).trans
      (add_le_add ((euf_le z2 fun i => near (f κ h i).2.2.1).trans (add_le_add le_rfl (by linarith))) LowBits.Main.total)
  · have := mlwe_le z3 fun a t => near (f κ h (a, t)).2.2.2.1
    have := stmsis_le z3 fun a t => near (f κ h (a, t)).2.2.2.2
    have := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forgerFalls G false κ B)).1 Ladder.Main.worlds.1.1
    linarith
end MoulinMajority.Adaptive.OnBytes.Code
