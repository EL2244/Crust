import Frm.InvPin
import Frm.CmaWeak
namespace Frm.Inv
open Skel.Dist Comp Lean.Grind
variable {Pt K G G₂ Gt In HX HY A C : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (E : Pairing K G G₂ Gt)

/-- **Weak Boneh-Boyen signatures under a weak attack**, the game in which they are secure under q-SDH if the generators are
drawn with the key (weak_drawn). On any MPC layer for the standard source, with keys x ≠ 0, a forgery outside ms by an adversary
that has only messages of ms approved is one in the weak game against σ = (x + m)⁻¹ g, up to δ. -/
theorem bb_weak {u : List K} (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX) (g : G) (sc : In → K) (P : Pol Pt)
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (n : Nat) {uY : List HY} (hY : uY ≠ []) (Q : BoxPar Pt (V K) (W K G))
    (hc : Q.cor = P.cor) (hr : Q.Reads) {δ : Rat} {R : Res _ _ A C} {σ} (ms : List In) :
    let D := (bbCls u g₂ pt g fun m (_ : HY) => sc m).keys (unif (nz u))
    let L := (bb u g₂ pt g fun m (_ : HY) => sc m).keys (unif (nz u))
    let vf := bbVf E g₂ pt g (fun m (_ : HY) => sc m) Pt
    Realizes δ R σ ((box Q).on (D.stdSrc (·.1) n)) → ∀ T, Ev.Only ms T →
      forge P true (Ev.outside ms vf) (scheme D.std P uY R) T ≤
        Ev.weak (unif (nz u)) (fun x => .key (x •• g₂)) (fun x m => (x + sc m)⁻¹ •• g) vf uY ms (Ev.toWeak pt
          (((((σ.left HX HY).right _ _).comp (simRun D.std P Q _ _)).comp (Std.simStd D.std P mkSlot some n L.sim)).absorb T)) + δ := by
  intro D L vf h T hT
  have a := master D.std P Q hc hr uY h (std_plain L (key := (·.1)) (fun _ => rfl) Nat.one_pos Rat.le_refl
    ((bb_hides u g₂ pt hu hg g _).keys fun k _ => supp_any hu k) P n hY Q.x0)
  rw [Rat.mul_zero, Rat.add_zero] at a
  exact Ev.realizes_weak L.alg P true uY vf hP (fun k m τ G => by
    simp only [L, Plain.alg, Plain.keys, bb, E_ask, E_coin, E_pure, E_ret]; rfl) a hT
end Frm.Inv
namespace Frm.Ev
open Skel Skel.Dist
variable {Pb In HX HY K Out Z : Type} (d : Dist Z) (uY : List HY)
/-- **Generators drawn with the key**: the mean of the weak games over the parameters z is the weak game in which z is drawn
with the key, after the list ms, and is part of the public key. -/
theorem weak_drawn (gen : Dist K) (pub : Z → K → Pb) (sg : Z → K → In → Out) (vf : Z → Pb → In → Out → Prog HX HY Bool)
    (ms : List In) (B : Z → Pb → Table In Out → Prog HX HY (In × Out)) :
    d.E (fun z => weak gen (pub z) (sg z) (vf z) uY ms (B z)) = weak (d.bind fun z => gen.map (z, ·)) (fun k => (k.1, pub k.1 k.2))
      (fun k => sg k.1 k.2) (fun p => vf p.1 p.2) uY ms fun p => B p.1 p.2 := by
  simp only [weak, E_bind, E_map]
/-- The same for EUF-CMA. -/
theorem cma_drawn (F : Z → Alg K Pb In Out HX HY) (vf : Z → Pb → In → Out → Prog HX HY Bool)
    (B : Z → Pb → Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)) :
    d.E (fun z => cma (F z) (vf z) uY (B z)) = cma ⟨d.bind fun z => (F z).gen.map (z, ·), fun k => (k.1, (F k.1).pub k.2),
      fun k => (F k.1).eval k.2⟩ (fun p => vf p.1 p.2) uY fun p => B p.1 p.2 := by
  simp only [cma, E_bind, E_map]
end Frm.Ev
