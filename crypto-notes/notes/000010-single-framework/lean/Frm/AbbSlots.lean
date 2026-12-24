import Frm.AbbRuns
import Frm.AbbBorn
import Frm.InvPin
namespace Frm.Inv
open Skel Skel.Dist Comp Classical Lean.Grind

section
variable {Ky Pk In X O HX HY Ω Z : Type} {D : Cls Ky Pk Unit In X O HX HY}
/-- The same round under another distribution of keys. -/
def Round.keys (B : Round D Ω Z) (gen : Dist Ky) : Round (D.keys gen) Ω Z := ⟨B.draw, B.w0, B.z0, B.sh, B.test, B.out, B.sim⟩
theorem Round.Couples.keys {B : Round D Ω Z} (h : B.Couples) (gen : Dist Ky) : (B.keys gen).Couples := h
end

variable {Pt K G G₂ In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] (u : List K) (g₂ : G₂) (pt : In → HX)
/-- Uniform θ, ρ, μ. The product ρ x − μ opens, and the outputs are ρ, ρ x and θ. -/
noncomputable def bbsRound (B : In → HY → G) : Round (bbsTwoCls u g₂ pt B) (K × K × K) K where
  draw := (unif u).bind fun e => (unif u).bind fun ρ => (unif u).map fun μ => (e, ρ, μ)
  w0 := (0, 0, 0)
  z0 := 0
  sh x w := w.2.1 * x - w.2.2
  test _ := True
  out w d := (w.2.1, w.2.2 + d, w.1, 0)
  sim := unif u
/-- The same with a second uniform exponent s. -/
noncomputable def bbsPlusRound (B : In → HY → K → G) : Round (bbsCls u g₂ pt B) (K × K × K × K) K where
  draw := (unif u).bind fun e => (unif u).bind fun s => (unif u).bind fun ρ => (unif u).map fun μ => (e, s, ρ, μ)
  w0 := (0, 0, 0, 0)
  z0 := 0
  sh x w := w.2.2.1 * x - w.2.2.2
  test _ := True
  out w d := (w.2.2.1, w.2.2.2 + d, w.1, w.2.1)
  sim := unif u
/-- Uniform θ, ρ, ν, μ on the key (x, y). Two products open, θ y − ν and ρ (x + θ y) − μ, and the outputs are θ, ρ and ρ (x + θ y). -/
noncomputable def bbFullRound (g : G) (sc : In → HY → K) : Round (bbFullCls u g₂ pt g sc) (K × K × K × K) (K × K) where
  draw := (unif u).bind fun t => (unif u).bind fun ρ => (unif u).bind fun ν => (unif u).map fun μ => (t, ρ, ν, μ)
  w0 := (0, 0, 0, 0)
  z0 := (0, 0)
  sh k w := (w.1 * k.2 - w.2.2.1, w.2.1 * (k.1 + w.1 * k.2) - w.2.2.2)
  test _ := True
  out w d := (w.1, w.2.1, w.2.2.2 + d.2, 0)
  sim := (unif u).bind fun c => (unif u).map fun d => (c, d)
variable {u} (hu : All u)
include hu

theorem bbs_couples (B : In → HY → G) : (bbsRound u g₂ pt B).Couples := fun x f f' _ hf => by
  simp only [bbsRound, bbsTwoCls, E_bind, E_map]
  rw [E_comm (unif u) (unif u) fun z e => (unif u).E fun ρ => f' z ((), (ρ, ρ * x, e, 0))]; refine E_mono _ fun e => ?_
  rw [E_comm (unif u) (unif u) fun z ρ => f' z ((), (ρ, ρ * x, e, 0))]; refine E_mono _ fun ρ => ?_
  rw [← unif_sub hu (ρ * x) fun z => f' z ((), (ρ, ρ * x, e, 0))]
  exact E_mono _ fun μ => hf _ _ _ ⟨rfl, fun _ => v_ext ⟨rfl, by show ρ * x = μ + (ρ * x - μ); grind, rfl, rfl⟩⟩
theorem bbsPlus_couples (B : In → HY → K → G) : (bbsPlusRound u g₂ pt B).Couples := fun x f f' _ hf => by
  simp only [bbsPlusRound, bbsCls, E_bind, E_map]
  rw [E_comm (unif u) (unif u) fun z e => (unif u).E fun s => (unif u).E fun ρ => f' z ((), (ρ, ρ * x, e, s))]
  refine E_mono _ fun e => ?_
  rw [E_comm (unif u) (unif u) fun z s => (unif u).E fun ρ => f' z ((), (ρ, ρ * x, e, s))]; refine E_mono _ fun s => ?_
  rw [E_comm (unif u) (unif u) fun z ρ => f' z ((), (ρ, ρ * x, e, s))]; refine E_mono _ fun ρ => ?_
  rw [← unif_sub hu (ρ * x) fun z => f' z ((), (ρ, ρ * x, e, s))]
  exact E_mono _ fun μ => hf _ _ _ ⟨rfl, fun _ => v_ext ⟨rfl, by show ρ * x = μ + (ρ * x - μ); grind, rfl, rfl⟩⟩
theorem bbFull_couples (g : G) (sc : In → HY → K) : (bbFullRound u g₂ pt g sc).Couples := fun k f f' _ hf => by
  have e := E_comm ((unif u).bind fun c => (unif u).map fun d => (c, d)) ((bbFullCls u g₂ pt g sc).slot k) f'
  refine Rat.le_trans ?_ (le_of_eq' e.symm)
  simp only [bbFullRound, bbFullCls, E_bind, E_map]
  refine E_mono _ fun t => E_mono _ fun ρ => ?_
  rw [← unif_sub hu (t * k.2) fun c => (unif u).E fun d => f' (c, d) ((), (t, ρ, ρ * (k.1 + t * k.2), 0))]
  refine E_mono _ fun ν => ?_
  rw [← unif_sub hu (ρ * (k.1 + t * k.2)) fun d => f' (t * k.2 - ν, d) ((), (t, ρ, ρ * (k.1 + t * k.2), 0))]
  exact E_mono _ fun μ => hf _ _ _ ⟨rfl, fun _ => v_ext ⟨rfl, rfl,
    by show ρ * (k.1 + t * k.2) = μ + (ρ * (k.1 + t * k.2) - μ); grind, rfl⟩⟩

/-- **The masked slots of Boneh-Boyen, BBS and BBS+ signatures from the arithmetic black box**, for each distribution of keys:
(ρ, ρ x), (ρ, ρ x, θ), (ρ, ρ x, θ, s) and (θ, ρ, ρ (x + θ y)). -/
theorem masked_couple (gen : Dist K) (gen₂ : Dist (K × K)) (g : G) (sc : In → HY → K) (B : In → HY → G) (B' : In → HY → K → G) :
    ((bbRound u g₂ pt g sc).keys gen).Couples ∧ ((bbsRound u g₂ pt B).keys gen).Couples ∧
      ((bbsPlusRound u g₂ pt B').keys gen).Couples ∧ ((bbFullRound u g₂ pt g sc).keys gen₂).Couples :=
  ⟨(bb_couples hu g₂ pt g sc).keys _, (bbs_couples g₂ pt hu B).keys _, (bbsPlus_couples g₂ pt hu B').keys _,
    (bbFull_couples g₂ pt hu g sc).keys _⟩
/-- **The box gives the sources that the theorems on schemes assume**: those of bb_weak (x ≠ 0), of bbs_secure and bbsPlus_secure
at depth two, and of bbStd_secure and bbStar_secure (x, y ≠ 0). -/
theorem masked_sources (n : Nat) (g : G) (sc : In → HY → K) (B : In → HY → G) (B' : In → HY → K → G) :
    let R₁ := (bbRound u g₂ pt g sc).keys (unif (nz u))
    let R₂ := bbsRound u g₂ pt B
    let R₃ := bbsPlusRound u g₂ pt B'
    let R₄ := (bbFullRound u g₂ pt g sc).keys (bbStdCls u g₂ pt g sc).gen
    Realizes 0 (R₁.box (Pt := Pt) n) ((R₁.simu n).comp (toStd Pt G₂)) (((bbCls u g₂ pt g sc).keys (unif (nz u))).stdSrc (·.1) n) ∧
    Realizes 0 (R₂.box (Pt := Pt) n) (R₂.simu n) ((bbsTwoCls u g₂ pt B).src n) ∧
    Realizes 0 (R₃.box (Pt := Pt) n) (R₃.simu n) ((bbsCls u g₂ pt B').src n) ∧
    Realizes 0 (R₄.box (Pt := Pt) n) (R₄.simu n) ((bbStdCls u g₂ pt g sc).src n) :=
  ⟨box_std (fun _ => rfl) n ((bb_couples hu g₂ pt g sc).keys _), box_realizes _ n (bbs_couples g₂ pt hu B),
    box_realizes _ n (bbsPlus_couples g₂ pt hu B'), box_realizes _ n ((bbFull_couples g₂ pt hu g sc).keys _)⟩
/-- **These runs hand out slots.** If the adversary returns the true values, a party obtains the slot with probability 1, and the
exponent θ in it is uniform. -/
theorem masked_hand {n : Nat} (hn : 0 < n) (i : Pt) {gen : Dist K} (hg : gen.mass = 1) {gen₂ : Dist (K × K)} (hg₂ : gen₂.mass = 1)
    (g : G) (sc : In → HY → K) (B : In → HY → G) (B' : In → HY → K → G) (p : K → Bool) :
    ((probe i (fetch i 0 id) fun _ x v => decide (v.2.1 = v.1 * x.1)).out (((bbRound u g₂ pt g sc).keys gen).box n).sys).Pr id = 1 ∧
    ((probe i (fetch i 0 id) fun _ x v => decide (v.2.1 = v.1 * x.1) && p v.2.2.1).out
      (((bbsRound u g₂ pt B).keys gen).box n).sys).Pr id = (unif u).Pr p ∧
    ((probe i (fetch i 0 id) fun _ x v => decide (v.2.1 = v.1 * x.1) && p v.2.2.1).out
      (((bbsPlusRound u g₂ pt B').keys gen).box n).sys).Pr id = (unif u).Pr p ∧
    ((probe i (fetch i (0, 0) id) fun _ x v => decide (v.2.2.1 = v.2.1 * (x.1 + v.1 * x.2.1)) && p v.1).out
      (((bbFullRound u g₂ pt g sc).keys gen₂).box n).sys).Pr id = (unif u).Pr p := by
  have a := mass_all hu
  have ne := List.ne_nil_of_mem (hu.mem 0)
  have s : ∀ a b : K, b + (a - b) = a := fun a b => by grind
  refine ⟨(box_probe hn ((bbRound u g₂ pt g sc).keys gen) ?_ (fun _ => trivial) i _).trans ?_,
    (box_probe hn ((bbsRound u g₂ pt B).keys gen) ?_ (fun _ => trivial) i _).trans ?_,
    (box_probe hn ((bbsPlusRound u g₂ pt B').keys gen) ?_ (fun _ => trivial) i _).trans ?_,
    (box_probe hn ((bbFullRound u g₂ pt g sc).keys gen₂) ?_ (fun _ => trivial) i _).trans ?_⟩ <;>
  simp only [Dist.mass, Pr, Round.keys, Cls.keys, bbRound, bbsRound, bbsPlusRound, bbFullRound, bbCls, bbsTwoCls, bbsCls, bbFullCls,
    E_bind, E_map, s, decide_true, Bool.true_and, ind_true, E_one ne] <;>
  rw [E_const] <;> simp only [hg, hg₂, Rat.one_mul]

end Frm.Inv
