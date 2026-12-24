import Rime.Estimates.Proof.ShownJoinRun
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W}
def start' : Prog (Rest.Dealt.Ora (Low ρ W)) Rest.Dealt.Ora.Ans (Rest.Dealt.Input (Gs ρ W) × Lower ρ W) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
def finish' (c : Win) (o : Rest.Dealt.Output) (t : Lower ρ W) : Prog (Rest.Dealt.Ora (Low ρ W)) Rest.Dealt.Ora.Ans Bool :=
  if t.lost then pure false else t.group.elim (pure false) fun g =>
    Rest.verdict (Low ρ W) c (fun y => call (Rest.Dealt.Ora.f y)) g.pk t.log o.1 o.2.1 o.2.2.1 o.2.2.2
theorem fixed_false {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure false) true = 0 := by simp [Hop.fixed_pure]
end Rime.Estimates.Shown
