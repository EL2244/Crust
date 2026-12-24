import Frm.SigPre
import Frm.RunMore
namespace Frm.Sig
open Skel.Prog Skel.Dist Comp Lean.Grind
variable {K X Y In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt)
  (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0) (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat}
  {R : Res (BH Pt (Lab Nat In) X (Y × X)) (BB (Pub Pt Y) (Y × X)) A C}

theorem seeded_calls : (seeded (Pt := Pt) S).Calls 1 := fun a p m vs => by
  simp only [seeded]; split
  · trivial
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial

/-- Calls of H, and activations of parties. -/
def tH : SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ (A ⊕ HX)) → Nat
  | .inl (.hash _) => 1 | .inr (.inr (.inr _)) => 1 | .inr (.inl _) => 1 | _ => 0
def tA : SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ (A ⊕ HX)) → Nat | .inr (.inl _) => 1 | _ => 0

include hc hB h0 hY
/-- **Echo, commitment, response on any MPC layer**: as unforgeable as the single-party scheme, up to the error of the MPC layer. -/
theorem late_engine {σ} (h : Realizes δ R σ ((box B).on (Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) mkSlot n))) (T) :
    forge P true S.vf (scheme (late S) P uY R) T ≤ cma S.alg S.vf uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
      (simRun (late S) P B _ _)).comp (Std.simStd (late S) P mkSlot some n (simLate (K := K)))).absorb T)) + δ := by
  have := Ev.realizes_cma P true S.vf S.alg uY (master (late S) P B hc hB uY h (h0 ▸ late_realizes S P n hY)) T
  rwa [Rat.add_zero] at this

/-- **Public presignatures, echo, seed, response on any MPC layer.** q counts calls of H and activations, a counts activations. -/
theorem seeded_engine {pr : Rat} (F : S.Fit pr) {σ} (h : Realizes δ R σ ((box B).on (src S even n))) (T) {q a : Nat}
    (bH : Budget tH T q) (bA : Budget tA T a) :
    forge P true S.vf (scheme (seeded S) P uY R) T ≤
      ko S uY (toKo S P uY n ((((σ.left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T)) +
        (a * (q + 1 + a) : Nat) * pr + δ := by
  have e := engine_ideal (seeded S) P B hc hB uY h
  rw [h0] at e
  have m := Ev.forge_mono P true S.vf e T
  rw [Ev.forge_absorb] at m
  have cost : ∀ (u o : Nat), ((σ.left HX HY).right (Pt × Act Nat In) Unit).Cost
      (Sum.elim (fun _ => u * 1 + (0 + o)) (Sum.elim (fun _ => 0) fun _ => u))
      (Sum.elim (fun _ => u * 1 + (0 + o)) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 0) fun _ => u)) := fun u o =>
    Simu.Cost.right _ (Simu.Cost.left _ (fun t x => by
      have : (fun a : BN Pt (Lab Nat In) X (Y × X) ⊕ SA Pt => Sum.elim (fun _ => 0) (fun _ => 0) a) = fun _ => 0 :=
        funext fun a => by cases a <;> rfl
      exact this ▸ budget_zero _ _) fun _ => Nat.le_refl _) fun _ => Nat.le_refl _
  have b1 : Budget cH ((((σ.left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T) q := by
    refine Simu.Cost.absorb (c' := tH) ?_ (fun x => by cases x <;> exact Nat.le_refl _) bH
    have := (cost 1 0).comp (simRun_cost (seeded_calls S) P B 1 0 0 fun _ => 0)
    have e1 : (fun a => cH (Pt := Pt) (In := In) (HX := HX) (.inr a)) = iCost 1 0 0 fun _ => 0 :=
      funext fun a => by rcases a with (_ | _ | _ | _) | _ | _ <;> rfl
    rw [e1]; exact this.mono fun a => by rcases a with _ | _ | _ <;> exact Nat.le_refl _
  have b2 : Budget cS ((((σ.left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T) a := by
    refine Simu.Cost.absorb (c' := tA) (c := cS) ?_ (fun x => Nat.le_refl 0) bA
    have := (cost 0 1).comp (simRun_cost (seeded_calls S) P B 0 0 1 fun _ => 0)
    have e1 : (fun a => cS (Pt := Pt) (In := In) (HX := HX) (.inr a)) = iCost 0 0 1 fun _ => 0 :=
      funext fun a => by rcases a with (_ | _ | _ | _) | _ | _ <;> rfl
    rw [e1]; exact this.mono fun a => by rcases a with _ | _ | _ <;> exact Nat.le_refl _
  have k := seeded_ko (P := P) (n := n) F hY _ b1 b2
  unfold idl at k
  grind

end Frm.Sig
