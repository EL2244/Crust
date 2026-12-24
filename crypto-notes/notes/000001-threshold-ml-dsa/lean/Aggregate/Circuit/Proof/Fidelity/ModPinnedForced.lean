import Aggregate.Circuit.Proof.Fidelity.ModPinnedSystem
import Aggregate.Circuit.Proof.Fidelity.PinnedForced
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fields

open Classical
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (sorts unit)
open Aggregate.Iop.Fidelity.PinsTie (Row ids₁)
open Aggregate.Iop.Fidelity.Pinned (tied_unit map_vals rows_free half_free open_free)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

theorem layout_leaf {x : Row} (hx : x ∈ classes) :
    x.pins.g₀.kappa = 13 - x.pins.lr0 ∧ x.pins.g₀.logMsg = x.pins.n + x.pins.lr0 ∧ 6 ≤ x.pins.n := by
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

theorem top_free {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)
    (u : (ℕ → K) → ℕ → K) (c : Pins.Cls) (S S' : Stack) (a b d e : List (Step K)) :
    innerSteps { X with U := u } φ (All.top c S) a b d e = innerSteps X φ (All.top c S') a b d e :=
  rfl

theorem steps_unit (x : Row) (S : Stack) (u : (ℕ → K) → ℕ → K) :
    innerSteps (unit u) embAlg (All.top x.c S)
      (Rows.machineSteps (unit u) embAlg (x.tabs.rm β ∅ 0)) [drawE (unit u) embAlg 1 first]
      (BoolHalf.steps (unit u) embAlg x.c.n) (Opening.steps (unit u) embAlg x.c.sched) = steps x := by
  unfold unit steps
  rw [top_free limbs embAlg u x.c S ⟨0, 0, 4⟩, rows_free, half_free, open_free]
  rfl

theorem parts_ok (hL : Joint.LinksStmt) (hR : Joint.RowsStmt) {R : Type} [Field R] [Algebra K R]
    {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R} (T : Top.Tied X φ lb) {x : Row}
    (hx : x ∈ classes) (S : Stack) (hS : S.lty = 4) (σ : ℕ → K) {Z : Statement} (hH : Has x Z)
    (hi : Z.ids₁ = ids₁) (hZ : Z.Fits) :
    Joint.PartsOk X φ σ (All.top x.c S) (All.parts X.O lb x.c) Z (cls x) (fun l => vk σ (salt X.O l))
      (Out.read σ) (Rows.machineSteps X φ (x.tabs.rm β ∅ 0)) [drawE X φ 1 first]
      (BoolHalf.steps X φ x.c.n) (Opening.steps X φ x.c.sched) := by
  obtain ⟨-, hr, hs, ⟨hn, hn', h7⟩, hw⟩ := agree_all hx S Z hS hH
  obtain ⟨sized, fits⟩ := schedule_all hx Z hH hi
  obtain ⟨l1, l2, l3⟩ := layout_leaf hx
  have hH' := hH
  obtain ⟨hP, bm, s, hM⟩ := hH'
  rw [← hP] at l1 l2 l3
  have half := half_sound R _ _ X lb φ σ (All.parts X.O lb x.c) Z.old true T
    (by show Z.pins.lr0 ≤ 13; rw [h7]; norm_num) l1 l2
    (by show (All.parts X.O lb x.c).boolean = boolean X.O lb (BoolHalf.words X.O) Z.pins.n Z.pins.lr0 true
        rw [h7, ← hn']; rfl)
  have links := (hL R X φ lb Z T).2 σ _ (All.parts X.O lb x.c) l3 (by rw [← hn']; rfl) rfl
  refine ⟨?_, links.1, links.2, by rw [hn']; exact half.1, half.2.1 rfl, ?_⟩
  · have e : Rows.machineSteps X φ (x.tabs.rm β ∅ 0) = Rows.machineSteps X φ Z.M := by
      rw [hM]; rfl
    rw [e]
    exact (hR R X φ lb Z T hZ).1 σ _ _ _ (All.parts X.O lb x.c) _ _
      hr (hw R X T.word) (by rw [← hs]; rfl) (by rw [← hs]; rfl)
      (by rw [← hn]; rfl) (by rw [← hs]; rfl)
  · exact open_joint R X lb φ σ _ (All.parts X.O lb x.c) x.c.sched (cls x) Z.old (salt X.O) T
      (Link.tied_shifts T) rfl (fits R X T.word) sized

theorem forced (hL : Joint.LinksStmt) (hR : Joint.RowsStmt) (hF : Joint.ForcesStmt)
    {nm : sorts.Dig} {y : All.Circuit} {x : Row} {r : Systems.System} {L : Tie.Terms}
    (hx : x ∈ classes) (hc : x.c = y.c) (hs : Sizes y x)
    (hk : ∀ (Z : Statement) bm s, Has x Z → Z.M = { x.tabs.rm β bm s with
      len := itemLen pinned x.tabs.n x.tabs.nq } → Top.Stacked Z.old y.S.mu y.S.m y.cz (Stack.keyOf L)) :
    Forced (made nm y x r L) := by
  obtain ⟨c, h, k, pl, S⟩ := y
  obtain rfl : x.c = c := hc
  intro u σ dg com bm
  have T := tied_unit u
  have h4 : S.lty = 4 := hs.2.2.2.2.2.1
  obtain ⟨⟨c1, c2, c3, c4, c5, -⟩, c6, -⟩ := class_all hx S
  have F := hF Q (unit u) embAlg Q.limb σ _ _ (All.top x.c S) (All.parts ops Q.limb x.c) (cls x)
    (salt ops) (Pinned.opened σ) _ _ _ _ (All.Circuit.cz ⟨x.c, h, k, pl, S⟩) (Stack.keyOf L) dg com bm T
    (mem_pinned hx) c1 c2 c3 c4 c5 c6 fun b s cl ρ =>
      have hH := has_head (x := x) b s cl ρ 0
      ⟨(agree_all hx S _ h4 hH).1, hk _ _ s hH rfl, fun hZ => parts_ok hL hR T hx S h4 σ hH rfl hZ⟩
  refine F.mono fun o h1 ⟨_, a, b, c, d, e⟩ _ _ => ⟨_, a, map_vals b.1 b.2, map_vals c.1 c.2, d, ?_⟩
  have sg : (fun l => vk σ (salt ops l)) = fun i => σ (stmt (16 + i)) :=
    funext fun l => vk_eq (ev_var (X := unit u) _)
  rw [sg, steps_unit] at e
  dsimp only [made, kind]
  rw [show (All.top x.c S).stack = S from rfl] at e
  generalize Top.runOf (unit u) embAlg σ (All.top x.c S) (Pinned.opened σ) o.rest = t at e ⊢
  cases t
  exact e

end Aggregate.Iop.Mod.Fidelity.End
