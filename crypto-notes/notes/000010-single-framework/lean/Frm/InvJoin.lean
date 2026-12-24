import Frm.AbbInst
namespace Frm.Inv
open Skel.Dist Lean.Grind
variable {In HX HY : Type}

variable {K G : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
/-- R = k g is public. The slot holds (δ, ρ, ρ k, ρ x): δ opens after the message, then ρ (k + δ) and ρ (h + r x) for
r = conv (R + δ g). -/
noncomputable def ecdsaSeed : Cls K G G In (V K) (W K G) HX HY where
  gen := unif (nz u)
  pk x := x •• g
  kval x := (x, 0, 0, 0)
  slot x := (unif u).bind fun k => (unif u).bind fun δ => (unif u).map fun ρ => (k •• g, (δ, ρ, ρ * k, ρ * x))
  s0 := 0
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ R _ h vs := match vs with
    | [] => some (form (1, 0, 0, 0) z4 z4 0)
    | [v] => some (form (0, v.1, 1, 0) (0, hs h, 0, conv (R + v.1 •• g)) z4 0)
    | _ => none
  d := 2
  stop _ _ _ _ vs h := by match vs, h with | _ :: _ :: _, _ => rfl
theorem seed_go (x k δ ρ : K) (m h) : (ecdsaSeed u g conv pt hs).go x (k •• g, (δ, ρ, ρ * k, ρ * x)) m h 2 [] =
    [(δ, 0, 0), (ρ * (k + δ), ρ * (hs h + conv ((k + δ) •• g) * x), 0)] := by
  have a : form (G := G) (1, 0, 0, 0) z4 z4 0 (x, 0, 0, 0) (δ, ρ, ρ * k, ρ * x) = (δ, 0, 0) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
  have b : ∀ r, form (G := G) (0, δ, 1, 0) (0, hs h, 0, r) z4 0 (x, 0, 0, 0) (δ, ρ, ρ * k, ρ * x) =
      (ρ * (k + δ), ρ * (hs h + r * x), 0) := fun r => w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
  simp only [Cls.go, ecdsaSeed, List.nil_append, a, b, Mod.add_smul]

end Frm.Inv
