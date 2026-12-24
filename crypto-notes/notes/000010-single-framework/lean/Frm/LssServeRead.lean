import Frm.LssServeBase
namespace Frm.Lss
open Skel.Prog Classical Lean.Grind
variable {Pt R K Pb X A C : Type} [CommRing K] [Mod K X] {S : Par Pt R K} {cor : Pt → Bool} {x0 : X} {Z : Src Pt Pb X A C}
  {Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)} (D : Deals S cor x0 Z Y)
  {sh : Pt → Cache Pb (R → X)} {c : Cache Pb X} {v sv : Vis X} {s : Z.σ} {y : Y.σ}

theorem Deals.read (j : D.J ((c, v), s) y) (h : Core S x0 sh c v sv) (i : Pt) (g : Nat)
    (f : (Option Pb × Cache Pb X) × Z.σ → Rat) (f' : (Option Pb × Cache Pb (R → X)) × Y.σ → Rat)
    (hf : ∀ o a c' v' s' y', D.J ((c', v'), s') y' → Core S x0 (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a →
      f ((o, c'), s') ≤ f' ((o, a), y')) (h0 : ∀ r, 0 ≤ f' r) :
    ((read1 c i g).run Z.hon s).E f ≤ ((read1 (sh i) i g).run Y.hon y).E f' := by
  let p : (Option Pb × Cache Pb (R → X)) × ((Cache Pb X × Vis X) × Z.σ) → Prop := fun r =>
    Core S x0 (put sh i r.1.2) r.2.1.1 r.2.1.2 sv ∧ Ext c r.2.1.1 ∧ Ext (sh i) r.1.2
  refine Rat.le_trans (neg_le (read_sim cor Z.hon h s i g (fun r => -1 * if p r then f ((r.1.1, r.2.1.1), r.2.2) else 0)
    (fun r => -1 * f r) fun o a c' v' s' h1 h2 h3 _ => by rw [if_pos ⟨h1, h2, h3⟩]; exact Rat.le_refl))
    (run_sim D.J (fun t y q j f f' => D.hon t y q j f f') _ _ y j _ _ (fun x t y' j' => ?_) h0)
  split
  · next k => exact hf _ _ _ _ _ _ j' k.1 k.2.1 k.2.2
  · exact h0 _
theorem Deals.readAll (j : D.J ((c, v), s) y) (h : Core S x0 sh c v sv) (i : Pt) (l : List Nat)
    (f : (Bool × Cache Pb X) × Z.σ → Rat) (f' : (Bool × Cache Pb (R → X)) × Y.σ → Rat)
    (hf : ∀ b a c' v' s' y', D.J ((c', v'), s') y' → Core S x0 (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a →
      (b = true → ∀ g ∈ l, (a g).isSome) → f ((b, c'), s') ≤ f' ((b, a), y')) (h0 : ∀ r, 0 ≤ f' r) :
    ((readAll i l c).run Z.hon s).E f ≤ ((readAll i l (sh i)).run Y.hon y).E f' := by
  let p : (Bool × Cache Pb (R → X)) × ((Cache Pb X × Vis X) × Z.σ) → Prop := fun r =>
    Core S x0 (put sh i r.1.2) r.2.1.1 r.2.1.2 sv ∧ Ext c r.2.1.1 ∧ Ext (sh i) r.1.2 ∧ (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome)
  refine Rat.le_trans (neg_le (readAll_sim cor Z.hon i l h s (fun r => -1 * if p r then f ((r.1.1, r.2.1.1), r.2.2) else 0)
    (fun r => -1 * f r) fun o a c' v' s' h1 h2 h3 h4 => by rw [if_pos ⟨h1, h2, h3, h4⟩]; exact Rat.le_refl))
    (run_sim D.J (fun t y q j f f' => D.hon t y q j f f') _ _ y j _ _ (fun x t y' j' => ?_) h0)
  split
  · next k => exact hf _ _ _ _ _ _ j' k.1 k.2.1 k.2.2.1 k.2.2.2
  · exact h0 _
end Frm.Lss
