import Gyre.Own.Statement
import Gyre.Online.Proof.RateAsk
/-! # The widening step moved out of the solvers -/
noncomputable section
namespace Gyre.Own
open Common Classical Gyre.Online
open Common.Ladder (Same widenM)

theorem width_eq : width = conv Stock.key widening := by
  rw [widening_eq, Ladder.key_eq, ← Ladder.indep₂_conv]
  simp only [← Ladder.interval_nine]
  unfold width indep₂
  rw [Ladder.boxInt_eq, Ladder.boxInt_eq]
theorem reads : Reads := fun A => by
  rw [width_eq, ← masks_flip, PMF.map_comp]; rfl
/-- A solver that draws a key and then widens its sample. -/
theorem widened (W : World) (F : Rho × Mat → Pair → Vec 6 Fq → W.Prog Prop) :
    W.mlwe65 (fun a b => sample Stock.key >>= fun s => sample widening >>= fun e => F a s (b + image a.2 e)) =
      W.mlwe width fun a b => sample Stock.key >>= fun s => F a s b := by
  rw [width_eq, Ladder.mlwe_conv]
  have swap (a : Rho × Mat) (b : Vec 6 Fq) :
      Same (sample Stock.key >>= fun s => sample widening >>= fun e => F a s (b + image a.2 e))
        (widenM (W := W) widening (fun a b => sample Stock.key >>= fun s => F a s b) a b) :=
    Same.sample_comm Stock.key (sample widening) fun s e => F a s (b + image a.2 e)
  unfold World.mlwe65 World.mlwe lwe
  rw [(Same.right W.matrix fun a => Same.right (sample Stock.key) fun x => swap a (image a.2 x)).pr W.env,
    (Same.right W.matrix fun a => Same.right (sample (unif (Vec 6 Fq))) fun x => swap a x).pr W.env]
theorem terms : Terms := fun W =>
  ⟨fun strong L B τ => widened W fun a s b => play W strong B a s fun j d m mu =>
      if j < τ then simulated W.hash L a.2 (image a.2 s) (Stock.sign W.hash 55 L a s m) mu
      else if j = τ then do
        let (v, _, c) ← view W.hash a.2 s b d mu
        pure ((← if Passes (image a.2 s) c v then failing W.hash (image a.2 s) mu 127 else pure v, none), none)
      else attempt W.hash a.2 s d mu,
    fun B τ => widened W fun a s b => do
      let ((_, σ), es) ← Released.run W B a s fun j d mu =>
        if j = τ then (fun x => ((x.1, none), none)) <$> view W.hash a.2 s b d mu else attempt W.hash a.2 s d mu
      pure (∃ x ∈ es[τ]?, ¬ x.opened ∧ Released.Near a.2 b (Released.implied x.shown.1 σ.z))⟩
end Gyre.Own
