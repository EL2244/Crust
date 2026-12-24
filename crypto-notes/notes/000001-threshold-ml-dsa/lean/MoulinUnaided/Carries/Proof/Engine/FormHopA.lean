import Moulin.Proof.Engine.FormHopA
import MoulinUnaided.Carries.Proof.Engine.FormEnds
import MoulinUnaided.Carries.Proof.Model.Rules
open Common
noncomputable section
namespace Moulin.Engine.Hiding.Hop
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] family elt hidden each poly drawYm drawCu drawGa drawGm drawCover

def tailAC (a : Draws G) (ym : Fin 3 → Fin 256 → ℤ) (cu ga : Fin 3 → Fin 8 → ℤ) (uG : Fin 36 → O) : Steps G (Kept G) := do
  let m := D.first (full (a.sec j) a.k.known ym cu (masks cu ga uG)) (padded a.u 0)
  let r ← D.exchange j 1 { body.ring := m }
  let t ← midBC r.2 j (padOf r.1.held) (a.sec j) (pure ym)
  last j (a.sec j) m t a.k cu (masks cu ga uG) (← toss)
theorem formA_eqC : formAC D j = draws >>= fun a => OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu =>
    OptionT.lift drawGa >>= fun ga => OptionT.lift drawGm >>= fun uG => tailAC D j a ym cu ga uG := rfl
attribute [local irreducible] Front.back lastTail last Scene.exchange Scene.productsC Scene.middle co onCo near cut uncell cell pos
  cen Scene.J Scene.proj Scene.dealing toss covers Hidden.times secrets Scene.carried Scene.term Scene.keeps Coin.unif challenge Scene.first nth
theorem coreC (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) (loose : Inputs) (X : Fin 86 → O)
    (ym : Fin 3 → Fin 256 → ℤ) (cu ga : Fin 3 → Fin 8 → ℤ) (uG : Fin 36 → O) (u : Field G → O) :
    Alike (D.coveredC (padded u 0) j (full (sec j n b c loose) X ym cu (masks cu ga uG)))
      (covers >>= fun k => tailAC D j ⟨n, b, c, loose, k, u⟩ ym cu ga uG) := by
  unfold Scene.coveredC
  refine Alike.bind (.refl _) fun k => ?_
  have hx : ({ full (sec j n b c loose) X ym cu (masks cu ga uG) with
      w := coverW k.known (full (sec j n b c loose) X ym cu (masks cu ga uG)).w,
      e := coverE k.known (full (sec j n b c loose) X ym cu (masks cu ga uG)).e } : FirstDraws G) =
      full (sec j n b c loose) k.known ym cu (masks cu ga uG) := by
    simp only [full, FirstDraws.mk.injEq, and_true]
    constructor
    · funext p; cases p <;> rfl
    · funext l; cases l <;> rfl
  simp only [hx]
  unfold Scene.frontC tailAC
  simp only [bind_assoc]
  refine Alike.bind_of (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ (h : D1 = after D 1 r1)
  subst h
  unfold midBC
  simp only [bind_assoc, pure_bind]
  refine (Alike.law (quiet_drawList 2 1 _) (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt 1 (Quiet.draw _))
    (fun g (i : Fin 2) (r : Fin 1) => nth g (1 * i + r)) (six_law _) _).symm.trans ?_
  refine Alike.bind (.refl _) fun g => Alike.bind (.refl _) fun c1 => ?_
  refine bind_eq_of ?_ (ends_fly _ j 2 _) ?_
  · refine congrArg (Scene.exchange _ j 2) ?_
    congr 1
    · congr 1
      funext f
      rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> try rfl
      simp only [koOwn, keyed, withLk, Scene.plain, full, coverW, Draws.sec, nth_sub6, nth_own_lo, nth_own_hi, nth_lo,
        nth_hi]
      congr 1; ring
  rintro ⟨r2, D2⟩ (h : D2 = after _ 2 r2)
  subst h
  refine Alike.bind (.refl _) fun _ => Alike.bind (.refl _) fun hu => Alike.bind (.refl _) fun pm => ?_
  refine bind_eq_of ?_ (ends_productsC _ j _ _) ?_
  · refine congrArg₂ (Scene.productsC _ j) ?_ ?_
    · simp only [keyed_lk]
      rfl
    · refine congrArg (_ + ·) (congrArg (Scene.proj _) ?_)
      funext s
      cases s <;> rfl
  rintro ⟨r3, D4⟩ (h : D4 = after _ 3 r3)
  subst h
  refine bind_eq_of (by simp only [keyed_lk]; rfl) (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, ⟨s5, t5, L5, V5, c15, c25, l5⟩⟩ h
  simp only [Scene.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -⟩ := h
  refine Alike.bind (.refl _) fun c3 => ?_
  rw [last_eq]
  refine Alike.bind (.refl _) fun zk => Alike.bind (.refl _) fun r => ?_
  refine back_alike j (sec j n b c loose) ?_ k.known zk cu _ u ⟨g, ym, _, kept, _⟩ c3 r _ ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => rfl
  · symm; exact first_same (by rfl) (by rfl) (by rfl) _ _
  · rfl
  · rfl
  · funext p
    cases p <;> first | rfl | simp only [withLk, nth_sub6, nth_own_lo, nth_lo, full, coverW]
  · funext s; cases s <;> rfl
  · exact funext fun i => (nth_own_lo _ i).symm
  · exact funext fun i => (nth_own_hi _ i).symm
  · rfl
  · rfl
theorem coveredFlat_eqC (x : FirstDraws G) :
    coveredFlatC D j x = OptionT.lift flat >>= fun u => D.coveredC (padded u 0) j x := by
  unfold coveredFlatC
  refine bind_congr fun u => congrArg (fun y => D.coveredC y j x) (funext fun f => ?_)
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem form_aC : Alike (whole D j (coveredFlatC)) (formAC D j) := by
  have h1 : Alike (OptionT.lift (drawnX j) >>= fun x => coveredFlatC D j x) (whole D j (coveredFlatC)) :=
    Alike.law (quiet_drawnX j) (quiet_drawn j) id (by rw [PMF.map_id, drawn_law]; rfl) fun x => coveredFlatC D j x
  refine h1.symm.trans ?_
  simp only [drawnX, lift_bind, bind_assoc, OptionT.lift_pure, pure_bind, formA_eqC, draws]
  refine Alike.bind (.refl _) fun n => Alike.bind (.refl _) fun b => Alike.bind (.refl _) fun c =>
    Alike.bind (.refl _) fun loose => ?_
  have hc : ∀ X ym cu ga uG, Alike (coveredFlatC D j (full (sec j n b c loose) X ym cu (masks cu ga uG)))
      (OptionT.lift flat >>= fun u => covers >>= fun k => tailAC D j ⟨n, b, c, loose, k, u⟩ ym cu ga uG) :=
    fun X ym cu ga uG => by rw [coveredFlat_eqC]; exact Alike.bind (.refl _) fun u => coreC D j n b c loose X ym cu ga uG u
  refine (Alike.bind (.refl _) fun X => Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu =>
    Alike.bind (.refl _) fun ga => Alike.bind (.refl _) fun uG => hc X ym cu ga uG).trans ?_
  refine (Alike.drop (quiet_drawCover _) _).trans ?_
  have hf := quiet_lift (quiet_flat (G := G))
  refine (Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu => Alike.bind (.refl _) fun ga =>
    Alike.bind (.refl _) fun uG => Alike.swap hf covers _).trans ?_
  refine (Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu => Alike.bind (.refl _) fun ga =>
    Alike.swap (quiet_lift quiet_drawGm) covers _).trans ?_
  refine (Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu =>
    Alike.swap (quiet_lift quiet_drawGa) covers _).trans ?_
  refine (Alike.bind (.refl _) fun ym => Alike.swap (quiet_lift quiet_drawCu) covers _).trans ?_
  refine (Alike.swap (quiet_lift quiet_drawYm) covers _).trans ?_
  refine Alike.bind (.refl _) fun k => ?_
  refine (Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu => Alike.bind (.refl _) fun ga =>
    Alike.swap (quiet_lift quiet_drawGm) _ _).trans ?_
  refine (Alike.bind (.refl _) fun ym => Alike.bind (.refl _) fun cu =>
    Alike.swap (quiet_lift quiet_drawGa) _ _).trans ?_
  refine (Alike.bind (.refl _) fun ym => Alike.swap (quiet_lift quiet_drawCu) _ _).trans ?_
  exact Alike.swap (quiet_lift quiet_drawYm) _ _
end Moulin.Engine.Hiding.Hop
