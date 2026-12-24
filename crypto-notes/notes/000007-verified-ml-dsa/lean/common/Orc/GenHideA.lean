import Orc.GenBase
/-! Resampling one seed of a product of independent seeds. -/
namespace MlDsa.Cover.Hid
open Skel Skel.Prog Skel.Dist MlDsa.Orc Classical
variable {Q A C B O X Y S α β I : Type}

theorem resample [DecidableEq I] {d : Dist α} (hd : d.mass = 1) (e₀ : I → α) {u : List I} (hn : u.Nodup) {i : I} (hi : i ∈ u)
    (g : (I → α) → Rat) :
    (prodF (fun _ => d) e₀ u).E g = d.E fun s => (prodF (fun _ => d) e₀ u).E fun σ => g (setAt σ i s) := by
  rw [prodF_extract _ _ hn hi (e₀ i) g]
  refine E_congr _ fun s => ?_
  rw [prodF_extract (fun _ => d) _ hn hi (e₀ i) fun σ => g (setAt σ i s)]
  simp only [setAt_setAt]
  rw [E_const, hd, Rat.one_mul]

end MlDsa.Cover.Hid
