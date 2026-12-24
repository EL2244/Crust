import Frm.InvMain
namespace Frm.Inv
open Skel Skel.Dist Lean.Grind
variable {K G G₂ In HX HY : Type} [Field K] [Mod K G] [Mod K G₂]
variable (u : List K) (g₂ : G₂) (pt : In → HX)

/-- On the slot (e, s, w, w s): the values e, s and w B + (w s) H. -/
def oneMap (B H : G) : V K → V K → W K G := fun _ v => (v.1, v.2.1, v.2.2.1 •• B + v.2.2.2 •• H)
theorem oneMap_lin (B H : G) (a : Nat) : Lin K [0, a + 1] fun v : Nat → V K => oneMap B H (v 0) (v (a + 1)) where
  lin x y r := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (_ + r * _) •• B + (_ + r * _) •• H = (_ •• B + _ •• H) + r •• (_ •• B + _ •• H)
    rw [Mod.add_smul, Mod.add_smul, Mod.smul_add, Mod.mul_smul, Mod.mul_smul]
    generalize (x (a + 1)).2.2.1 •• B = p, (x (a + 1)).2.2.2 •• H = q, r •• (y (a + 1)).2.2.1 •• B = p', r •• (y (a + 1)).2.2.2 •• H = q'
    rw [Mod.add_assoc (K := K), Mod.add_assoc (K := K), ← Mod.add_assoc (K := K) p' q, Mod.add_comm (K := K) p' q, Mod.add_assoc (K := K)]
  reads x y h := by show oneMap _ _ (x 0) (x (a + 1)) = oneMap _ _ (y 0) (y (a + 1)); rw [h 0 (by simp), h (a + 1) (by simp)]

/-- The slot holds (e, s, w, w s) with w = (x + e)⁻¹, and one request opens the signature. -/
noncomputable def bbsOne (B : In → HY → G) (H : G) : Cls K G₂ Unit In (V K) (W K G) HX HY where
  gen := unif u
  pk x := x •• g₂
  kval x := (x, 0, 0, 0)
  slot x := (unif u).bind fun e => (unif u).map fun s => ((), (e, s, (x + e)⁻¹, (x + e)⁻¹ * s))
  s0 := ()
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ _ m h vs := match vs with | [] => some (oneMap (B m h) H) | _ => none
  d := 1
  stop _ _ _ _ vs h := by match vs, h with | _ :: _, _ => rfl
/-- The signer of BBS+: A = (x + e)⁻¹ (B + s H). BBS is the case H = 0. -/
noncomputable def bbsPlus (B : In → HY → G) (H : G) : Plain (bbsOne u g₂ pt B H) (G × K × K) where
  ev x m h := (unif u).bind fun e => (unif u).map fun s => ((x + e)⁻¹ •• (B m h + s •• H), e, s)
  fake _ _ _ o := .pure [(o.2.1, o.2.2, o.1)]
theorem bbsPlus_hides (B : In → HY → G) (H : G) : (bbsPlus u g₂ pt B H).Hides 0 := fun x _ m h => Close.of_eqv fun F => by
  simp only [bbsPlus, bbsOne, E_map, E_bind, E_pure]
  refine E_congr _ fun e => E_congr _ fun s => congrArg F ?_
  simp only [Cls.go, oneMap, Mod.smul_add, Mod.mul_smul]

noncomputable def bbFullCls (g : G) (sc : In → HY → K) : Cls (K × K) (G₂ × G₂) Unit In (V K) (W K G) HX HY where
  gen := (unif u).bind fun x => (unif u).map fun y => (x, y)
  pk k := (k.1 •• g₂, k.2 •• g₂)
  kval k := (k.1, k.2, 0, 0)
  slot k := (unif u).bind fun t => (unif u).map fun r => ((), (t, r, r * (k.1 + t * k.2), 0))
  s0 := ()
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ _ m h vs := match vs with | [] => some (form (1, 0, 0, 0) (0, sc m h, 1, 0) (0, 1, 0, 0) g) | _ => none
  d := 1
  stop _ _ _ _ vs h := by match vs, h with | _ :: _, _ => rfl
noncomputable def bbFull (g : G) (sc : In → HY → K) : Plain (bbFullCls u g₂ pt g sc) (G × K) where
  ev k m h := (unif u).map fun t => ((k.1 + t * k.2 + sc m h)⁻¹ •• g, t)
  fake y m h o := (fakeInv u (y.1 + o.2 •• y.2 + sc m h •• g₂ = 0) g o.1).map fun v => [(o.2, v.1, v.2.2)]
theorem bbFull_hides (hu : All u) (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) : (bbFull u g₂ pt g sc).Hides 0 :=
  fun k _ m h => Close.of_eqv fun F => by
  simp only [bbFull, bbFullCls, E_map, E_bind]
  refine E_congr _ fun t => ?_
  have z : k.1 •• g₂ + t •• k.2 •• g₂ + sc m h •• g₂ = 0 ↔ k.1 + t * k.2 + sc m h = 0 := by
    rw [← Mod.mul_smul, ← Mod.add_smul]; exact zero_test hg _ _
  rw [← inv_law hu (k.1 + t * k.2 + sc m h) g _ z fun v => F [(t, v.1, v.2.2)]]
  refine E_congr _ fun r => congrArg F ?_
  have : form (1, 0, 0, 0) (0, sc m h, 1, 0) (0, 1, 0, 0) g (k.1, k.2, 0, 0) (t, r, r * (k.1 + t * k.2), 0) =
      (t, r * (k.1 + t * k.2 + sc m h), r •• g) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
  simp only [Cls.go, this]
theorem bbFull_forms (g : G) (sc : In → HY → K) : Forms (bbFullCls u g₂ pt g sc) := fun _ _ _ _ vs _ h => by
  match vs, h with | [], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩

end Frm.Inv
