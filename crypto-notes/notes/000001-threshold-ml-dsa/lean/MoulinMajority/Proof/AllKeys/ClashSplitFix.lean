import MoulinMajority.Proof.AllKeys.ClashFace
import MoulinMajority.Proof.AllKeys.ClashNest
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open scoped ENNReal

theorem fixed_bind_true {β : Type} (g : (z : Ora) → z.Ans) (p : X β) (f : β → X Bool) :
    fixed g (p >>= f) true = avg (fixed g p) fun b => fixed g (f b) true := by
  rw [Hop.fixed_bind, PMF.bind_apply]; rfl
theorem fixed_pure_true (g : (z : Ora) → z.Ans) (b : Bool) : fixed g (pure b : X Bool) true = if b then 1 else 0 := by
  show (PMF.pure b) true = _
  cases b <;> simp

theorem split_fixed (g : (z : Ora) → z.Ans) (o : Box.Output) (l : List KeyState) :
    fixed g (verdict o l) true ≤ fixed g (clashLast o l) true + fixed g (strict false o l) true := by
  rcases o with ⟨_ | ⟨κ, m, σ⟩, gs⟩
  · simp only [verdict, clashLast, strict, pure_bind, fixed_pure_true]
    split_ifs <;> simp_all
  · rcases e : l[κ]? with _ | ⟨cls, s, runs, shown, _ | ⟨pk, T⟩, t⟩
    · simp only [verdict, clashLast, strict, e, pure_bind, fixed_pure_true]
      split_ifs <;> simp_all
    · simp only [verdict, clashLast, strict, e, pure_bind, fixed_pure_true]
      split_ifs <;> simp_all
    · simp only [verdict, clashLast, strict, e, forges, apart, LawfulMonad.bind_assoc, fixed_bind_true,
        fixed_pure_true, pure_bind]
      rw [← avg_add']
      refine avg_mono' _ fun ok => ?_
      rw [← avg_add']
      refine avg_mono' _ fun mu => ?_
      rw [← avg_add', ← avg_const' (fixed g (take 64 <$> call (Ora.h pk.encode)))
        (if (decide (ok ∧ mu ∉ t.mus) || decide (∃ g ∈ gs, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2)) = true
          then 1 else 0)]
      refine avg_mono' _ fun tr => ?_
      generalize decide (ok ∧ mu ∉ t.mus) = A
      generalize decide (ok ∧ mu ∉ musOf (List.map KeyState.tries l) ∧ tr ∉ musOf (List.map KeyState.tries l)) = B
      generalize decide (∃ g ∈ gs, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2) = G
      cases A <;> cases B <;> cases G <;> simp
end MoulinMajority.AllKeys
