import Block.Engine.Proof.HintPaid
import Moulin.Proof.Engine.HintStep
open Common.Coin Common.Subgaussian
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hint.fromReal Hint.masked)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
open _root_.Common (gauss)
variable {G : Setup} {α σ ι : Type} [Fintype ι] {d : ι → ℕ} (h : Network G σ) (g : α → σ → ℝ≥0∞)

omit [Fintype ι] in
theorem worth_on (x : ι → O) (p : Prog (Asked G ι) Asked.Reply (Option α)) (s : σ) :
    worth true h (hintsOn x p) s g = paid h g (masked x) p s :=
  worth_served h g _ _ (fun _ => rfl) (fun _ l _ d' f => by
    simpa only [masked, PMF.map_comp, Function.comp_def] using (gives_list d' l).map fun y => (f x + y, ())) p s
theorem worth_from (H : Hidden d) (p : Prog (Asked G ι) Asked.Reply (Option α)) (s : σ) :
    worth true h (hintsFrom H p) s g = paid h g (fun j => fromReal d H.a H.μ (H.χ j) j) p s :=
  worth_served h g _ _ (fun _ => rfl) (fun j l _ d' f => by
    simpa only [fromReal, PMF.map_comp, Function.comp_def, Option.getD_some] using
      (gives_hint H j l d' f).map fun y => (y.getD 0, ())) p s

end MoulinBlock.Engine.Hint
