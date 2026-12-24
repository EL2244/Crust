import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.Bool
import Aggregate.Circuit.Proof.Fidelity.GadgetWit
import Aggregate.Circuit.Proof.Fidelity.Open
import Aggregate.Circuit.Proof.Fidelity.PinsOpen
import Aggregate.Circuit.Proof.Fidelity.PinsTie
import Aggregate.Circuit.Proof.Fidelity.RowsAll
import Aggregate.Circuit.Proof.Fidelity.WalkNamed
import Aggregate.Circuit.Statement.Fidelity.Pinned
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fields

open Classical

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

theorem tied_unit (u : (ℕ → K) → ℕ → K) : Top.Tied (unit u) embAlg Q.limb :=
  ⟨⟨laws_limbs.1, laws_limbs.2, laws_limbs.3, laws_limbs.4, laws_limbs.5, laws_limbs.6, laws_limbs.7⟩,
    named_limbs u, fun _ _ => rfl, fun i _ => by rw [embAlg_apply]; exact emb_yPow i⟩

theorem adds_linkEval {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)
    (q : Link.Point R) (a ps pj : List (Lc R)) : Spec X σ (Link.linkEval X.O q a ps pj) fun _ => True := by
  rw [Link.linkEval]
  split
  · exact (V.eqEval φ _ _).mono fun _ _ _ => trivial
  · exact (spec_need _).bind fun _ => (V.eqFirst φ (pj.drop 4) 25).bind fun w =>
      (V.eqEval φ (q.cw.take 4) (pj.take 4)).bind fun _ =>
      (V.dot φ (Link.pick q.blk) (Link.pick w)).bind fun _ =>
      (V.prodList φ _).mono fun _ _ _ _ _ _ _ => trivial

theorem layout_leaf {x : Row} (hx : x ∈ classes) :
    x.pins.g₀.kappa = 13 - x.pins.lr0 ∧ x.pins.g₀.logMsg = x.pins.n + x.pins.lr0 ∧ 4 ≤ x.pins.n := by
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

theorem machine_free {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)
    (T : Tables.Tabs) (bm : Finset ℕ) (s : ℕ) : Rows.machineSteps X φ (T.rm β bm s) =
      Rows.machineSteps X φ (T.rm β ∅ 0) := rfl

section Free
variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (u : (ℕ → K) → ℕ → K)

theorem top_free (c : Pins.Cls) (S S' : Stack) (a b d e : List (Step K)) :
    innerSteps { X with U := u } φ (c.top true S) a b d e =
      innerSteps X φ (c.top true S') a b d e := rfl

theorem layers_free (nr : ℕ) : ∀ (l : List ℕ) (np : ℕ),
    Tree.layersS { X with U := u } φ nr l np = Tree.layersS X φ nr l np
  | [], _ => rfl
  | a :: l, np => by rw [Tree.layersS, Tree.layersS, layers_free nr l]; rfl

theorem rows_free (M : Rm K) : Rows.machineSteps { X with U := u } φ M = Rows.machineSteps X φ M := by
  simp only [Rows.machineSteps, Rows.r2Steps, Rows.r6Steps, Link.xlinkS, Link.rootsS, Tree.denseWithS,
    Tree.tree4S, Tree.denseS, layers_free]
  rfl

theorem half_free (n : ℕ) : BoolHalf.steps { X with U := u } φ n = BoolHalf.steps X φ n := rfl

theorem rounds_free : ∀ n, Opening.roundSteps { X with U := u } φ n = Opening.roundSteps X φ n
  | 0 => rfl
  | n + 1 => by rw [Opening.roundSteps, Opening.roundSteps, rounds_free n]; rfl

theorem open_free (S : Sched) : Opening.steps { X with U := u } φ S = Opening.steps X φ S := by
  simp only [Opening.steps, switchSteps, commitSteps, drawnSteps, rounds_free]
  rfl

end Free

theorem steps_unit (x : Row) (S : Stack) (u : (ℕ → K) → ℕ → K) :
    innerSteps (unit u) embAlg (x.c.top true S)
      (Rows.machineSteps (unit u) embAlg (x.tabs.rm β ∅ 0)) [drawE (unit u) embAlg 1 first]
      (BoolHalf.steps (unit u) embAlg x.c.n) (Opening.steps (unit u) embAlg x.c.sched) = steps x := by
  unfold unit steps
  rw [top_free limbs embAlg u x.c S ⟨0, 0, 4⟩, rows_free, half_free, open_free]
  rfl

theorem parts_ok {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}
    (T : Top.Tied X φ lb) {x : Row} (hx : x ∈ classes) (each : Bool) (S : Stack) (hS : S.lty = 4)
    (σ : ℕ → K) {Z : Statement} (hH : x.Has Z) (hi : Z.ids₁ = ids₁) (hZ : Z.Fits) :
    Top.PartsOk X φ σ (x.c.top each S) (All.parts X.O lb x.c each) (x.cls each) Z
      (fun l => vk σ (salt X.O l)) (Out.read σ) each
      (Rows.machineSteps X φ (x.tabs.rm β ∅ 0)) [drawE X φ 1 first]
      (BoolHalf.steps X φ x.c.n) (Opening.steps X φ x.c.sched) := by
  obtain ⟨-, hr, hs, ⟨hn, hn', h7⟩, hw⟩ := agree_all x hx each S Z hS hH
  obtain ⟨sized, fits⟩ := schedule_all x hx each Z hH hi
  obtain ⟨l1, l2, l3⟩ := layout_leaf hx
  obtain ⟨hP, bm, s, hM⟩ := hH
  rw [← hP] at l1 l2 l3
  have half := half_sound R _ _ X lb φ σ (All.parts X.O lb x.c each) Z each T
    (by rw [h7]; norm_num) l1 l2 (by rw [h7, ← hn']; rfl)
  refine ⟨?_, Link.links_ok T _ _ l3 (by rw [← hn']; rfl) rfl,
    fun q a ps pj => adds_linkEval X φ σ q a ps pj, by rw [hn']; exact half.1, half.2.1,
    fun e s l n w hw t z g => ?_, open_joint R X lb φ σ _ (All.parts X.O lb x.c each) x.c.sched
      (x.cls each) Z (salt X.O) T (Link.tied_shifts T) rfl (fits R X T.word) sized⟩
  · rw [← machine_free X φ x.tabs bm s, ← hM]
    exact (Rows.rows_all R X φ lb Z T hZ).1 σ _ _ _ (All.parts X.O lb x.c each) _ _
      hr (hw R X T.word) (by rw [← hs]; rfl) (by rw [← hs]; rfl)
      (by rw [← hn]; rfl) (by rw [← hs]; rfl)
  · have h := half.2.2 s l n w hw t z g
    exact ⟨h.1, Option.not_isSome_iff_eq_none.1 (by rw [h.2, e]; decide)⟩

theorem map_vals {l : List (Lc Q)} {σ : ℕ → K} {n : ℕ} {f : ℕ → E4} (h : l.length = n)
    (e : vals embAlg σ l = f) : l.map (val embAlg σ) = (List.range n).map f := by
  subst h e
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  have : i < l.length := by simpa using h₁
  simp [vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

theorem opened_eq (σ : ℕ → K) : opened σ = Out.read σ := rfl

end Aggregate.Iop.Fidelity.Pinned
