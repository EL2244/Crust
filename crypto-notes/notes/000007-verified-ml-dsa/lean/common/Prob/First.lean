import Prob.Vec
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog

section prod
variable {J Ev Cv : Type} [DecidableEq J]

theorem prodF_bind (k : J → Dist Cv) (p : J → Cv → Dist Ev) (c₀ : J → Cv) (e₀ : J → Ev)
    {u : List J} (hn : u.Nodup) :
    Eqv (prodF (fun j => (k j).bind (p j)) e₀ u)
      ((prodF k c₀ u).bind (fun c => prodF (fun j => p j (c j)) e₀ u)) := by
  induction u with
  | nil => intro G; simp [prodF]
  | cons j u ih =>
    have hn' := List.nodup_cons.mp hn
    intro G
    simp only [prodF, E_bind, E_map, setAt_self]
    apply E_congr; intro x
    rw [E_congr _ (fun y => ih hn'.2 _)]
    simp only [E_bind]
    rw [E_comm]
    apply E_congr; intro c
    apply E_congr; intro y
    exact prodF_congr e₀ (fun i hi => by
      rw [setAt_ne _ _ (fun e : i = j => hn'.1 (e ▸ hi))]; exact Eqv.refl _) _

end prod
end Skel
