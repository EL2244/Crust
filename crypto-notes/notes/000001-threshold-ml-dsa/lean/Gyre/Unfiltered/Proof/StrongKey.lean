import Gyre.Unfiltered.Proof.Key
import Gyre.Unfiltered.Proof.RingKernel
import Gyre.Unfiltered.Proof.RingShort
import Gyre.Unfiltered.Proof.StrongPlan
import Gyre.Unfiltered.Proof.View
import Gyre.Unfiltered.Proof.ViewKey
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Gyre.Unfiltered.Views
attribute [local irreducible] Coin.unif box setup play draw

theorem StrongTop.coupling_free (A : Mat) {s1 : Vec 5 Fq} {s2 : Vec 6 Fq} (h1 : infNorm s1 ≤ 4) (h2 : infNorm s2 ≤ 4)
    (s : St) (r : Ready Fq) (mu : Bytes) :
    Eqv (drawFree A s1 s2 0 (fun _ => none) (fun _ => True) s r mu)
      (drawFree A 0 0 (A.app s1 + s2) (fun _ => none) (fun _ => True) s r mu) :=
  (coupling appScale scaleShort A s1 s2 s r mu h1 h2).bind_left _

attribute [local irreducible] drawFree

theorem strongKey : StrongKey := by
  intro 𝒜
  refine Eqv.Pr (Eqv.bind_right fun A _ => ?_)
  simp only [toKey', game_eq, keyless']
  refine key_first _ (keyLaw A) false
    (fun rho seen key => play (𝒜 rho A key.2 seen) A rho key.2
      (drawFree A key.1 (key.2 - A.app key.1) 0 (fun _ => none) fun _ => True) (passesFree A rho key.2))
    (fun s1 s2 rho seen => play (𝒜 rho A (A.app s1 + s2) seen) A rho (A.app s1 + s2)
      (drawFree A 0 0 (A.app s1 + s2) (fun _ => none) fun _ => True) (passesFree A rho (A.app s1 + s2)))
    fun rho seen s1 s2 h1 h2 => ?_
  simp only [add_sub_cancel_left]
  exact play_congr (StrongTop.coupling_free A (infNorm_box h1) (infNorm_box h2)) _ _ _ _ _

end Gyre.Unfiltered
