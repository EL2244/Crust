import Frm.SumSplit
import Frm.ArrTrace
namespace Frm.Sig
open Skel Lean.Grind Classical Frm.Sum Frm.Arr
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y]

/-- **Masks for a claim in Y give a linear map from Y to X.** If masks for claims serve the three steps of split, then for each y ≠ 0
there is a record g whose product of mask and gap is a linear map from Y to X, and is 0 at y for at most half of the masks. -/
theorem split_logs (S : Sigma K X Y In HX HY) (n : Nat) {a : Arr} {pad} (G : Gate a K In Nat (X × X) (Y × X) pad) (hk : G.kind = twoSums)
    {q : Call (Fin a.N) (Pub (Fin a.N) Y) In Nat (Y × X)} (hd : q.d = 3) (h : Masks G (split S n) q) {y : Y} (hy : y ≠ 0)
    {δ : X} (hδ : δ ≠ 0) : ∃ g, let f := fun u (y : Y) => (G.V.mul (G.V.cov u g) [(y, 0), (0, 0)]).2
      (∀ u, Hom K (f u)) ∧ G.D.Pr (fun u => decide (f u y = 0)) ≤ 1 / 2 := by
  letI := G.mod
  have z : ∀ v : Y × X, v + neg K 0 = v := fun v => by unfold neg; rw [Lss.smul_zero, Lss.madd_zero (K := K)]
  have fit := (h [(fun _ => (y, 0), 0), (fun _ => (0, 0), 0)] (fun _ => 0) (by simp [hd]) (by simp [req, hk, twoSums])).2.1 fun _ => 0
  simp only [errs, req, List.map, z] at fit
  generalize G.at' _ = g at fit
  have lin : ∀ c, Hom K fun y : Y => (G.V.mul c [(y, 0), (0, 0)]).2 := fun c s t r => by
    let c₁ : Claim (X × X) (Y × X) := (fun _ => 0, (y, 0))
    let E : Y → Claim (X × X) (Y × X) → Y × X := fun s c => if c = c₁ then (s, 0) else (0, 0)
    have ne : (fun _ => 0, 0) ≠ c₁ := fun e => hy (congrArg (·.2.1) e).symm
    have m : ∀ s, [c₁, (fun _ => 0, 0)].map (E s) = [(s, 0), (0, 0)] := fun s => by simp [E, ne]
    have e : E (s + Mod.smul r t) = fun c => E s c + Mod.smul r (E t c) := funext fun c => by
      simp only [E]; split
      · exact Prod.ext rfl (zero_lin r)
      · exact Prod.ext (zero_lin r) (zero_lin r)
    show (G.V.mul c _).2 = (G.V.mul c _).2 + Mod.smul r (G.V.mul c _).2
    rw [← m, ← m s, ← m t, e]; exact congrArg Prod.snd (G.bil.2 _ c (E s) (E t) r)
  refine ⟨g, fun _ => lin _, ?_⟩
  let f := fun u => (G.V.mul (G.V.cov u g) [(y, 0), (0, 0)]).2
  have a : G.D.E (fun u => ind (decide (f u + δ = 0))) = G.D.E fun u => ind (decide (f u = 0)) :=
    Eq.trans (Dist.E_congr _ fun u => by
      rw [show f u + δ = f (G.V.sh g [(y, 0), (0, 0)] (0, δ) u) from (congrArg Prod.snd
        (G.V.own g _ (0, δ) u fit ⟨(y, 0), by simp, fun e => hy (congrArg Prod.fst e)⟩)).symm]) (G.V.pres g _ (0, δ) _)
  have b : G.D.E (fun u => ind (decide (f u + δ = 0)) + ind (decide (f u = 0))) ≤ 1 := Dist.E_le_const _ (by decide) fun u _ => by
    by_cases c : f u = 0
    · have : f u + δ ≠ 0 := by rw [c, Mod.zero_add (K := K)]; exact hδ
      simp [c, this, c ▸ this]
    · by_cases d : f u + δ = 0 <;> simp [c, d]
  rw [Dist.E_add, a] at b
  show G.D.E (fun u => ind (decide (f u = 0))) ≤ _
  grind
end Frm.Sig
