import Aggregate.Unregistered.Proof.Fidelity.Bool
import Aggregate.Unregistered.Proof.Fidelity.InnerJoin
import Aggregate.Unregistered.Proof.Fidelity.Link
import Aggregate.Unregistered.Proof.Fidelity.Links
import Aggregate.Unregistered.Proof.Fidelity.Open
import Aggregate.Unregistered.Proof.Fidelity.Pins
import Aggregate.Unregistered.Proof.Fidelity.RowsAll
import Aggregate.Unregistered.Proof.Inner.PinAll
import Aggregate.Unregistered.Statement.Fidelity.AllDefs
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Top.Any Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Classical

namespace Aggregate.Iop.Fidelity.Top.Any

theorem inner_forces : ForcesStmt := forces_of inner_sound Any.pinned_tables

end Aggregate.Iop.Fidelity.Top.Any

namespace Aggregate.Iop.Fidelity.PinsTie.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner.Any (pinnedClasses cols₁)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}

theorem layout_leaf {x : Row} (hx : x ∈ classes) :
    x.pins.g₀.kappa = 17 - x.pins.lr0 ∧ x.pins.g₀.logMsg = x.pins.n + x.pins.lr0 ∧ 4 ≤ x.pins.n := by
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

theorem machine_free (T : Any.Pin.Tabs) (s : ℕ) :
    Rows.Any.machineSteps X φ (T.rm β s) = Rows.Any.machineSteps X φ (T.rm β 0) := rfl

variable (X φ) in
noncomputable def stepsOf (x : Row) (S : Stack) : List (Step K) :=
  innerSteps X φ (x.c.top S) (Rows.Any.machineSteps X φ (x.tabs.rm β 0))
    (Any.steps X φ x.c.n) (Opening.steps X φ x.c.sched)

theorem parts_ok (T : Top.Tied X φ lb) {x : Row} (hx : x ∈ classes) (S : Stack) (hS : S.lty = 4)
    (σ : ℕ → K) (own : ℕ → Lc R) {Z : Digested} (hH : x.Has Z) (hi : Z.ids₁ = cols₁) (hZ : Z.Fits) :
    Top.Any.PartsOk X φ σ (x.c.top S) (All.Any.parts X.O lb own x.c) x.cls Z
      (fun l => vk σ (own l)) (Out.read σ) (Rows.Any.machineSteps X φ (x.tabs.rm β 0))
      (Any.steps X φ x.c.n) (Opening.steps X φ x.c.sched) := by
  obtain ⟨-, hr, hs, ⟨hn, hn', h10⟩, hw⟩ := agree_all x hx S Z hS hH
  obtain ⟨sized, fits⟩ := schedule_all x hx Z hH hi
  obtain ⟨l1, l2, l3⟩ := layout_leaf hx
  obtain ⟨hP, s, hM⟩ := hH
  rw [← hP] at l1 l2 l3
  have half := Any.half_sound R _ _ X lb φ σ (All.Any.parts X.O lb own x.c) Z T
    (by rw [h10]; norm_num) l1 l2 (by rw [h10, ← hn']; rfl)
  have links := Link.Any.links_all R _ X φ lb σ (All.Any.parts X.O lb own x.c) Z T l3 (by rw [← hn']; rfl) rfl
  refine ⟨?_, links.1, links.2, by rw [hn']; exact half.1, half.2,
    Any.open_joint R X lb φ σ _ (All.Any.parts X.O lb own x.c) x.c.sched x.cls Z own T
      (Link.tied_shifts T) rfl (fits R X T.word) sized⟩
  rw [← machine_free x.tabs s, ← hM]
  exact (Rows.Any.rows_of_link Link.Any.xlink_all R X φ lb Z T hZ).1 σ _ _ _ (All.Any.parts X.O lb own x.c) _ _
    hr (hw R X T.word) (by rw [← hs]; rfl) (by rw [← hs]; rfl) (by rw [← hn]; rfl) (by rw [← hs]; rfl)

theorem pinned_forces (T : Top.Tied X φ lb) {x : Row} (hx : x ∈ classes) (S : Stack) (hS : S.lty = 4) (σ : ℕ → K)
    (Cz : ℕ) (key : List (ClaimFold.Entry E4))
    (hk : ∀ (Z : Digested) s, Z.M = x.tabs.rm β s → Top.Any.Stacked Z S.mu S.m Cz key)
    (own ts : ℕ → Lc R) (digest com : List (Lc R)) (cnt : Lc R) :
    Spec X σ (Top.Any.verify X.O own ts (x.c.top S) (All.Any.parts X.O lb own x.c) digest com cnt) fun r =>
      let v := List.map (vk σ)
      let t := Top.Any.runOf X φ σ (x.c.top S) (Out.read σ) r.rest
      let claim := claimK S.mu S.m Cz x.c.n 0 t.left
      (∀ a ∈ com ++ [cnt] ++ digest, IsWord σ a) ∧
      (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
        (List.range 6).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
      (r.slot.length = x.c.n ∧ vals φ σ r.slot = t.left.cs) ∧
      (r.row.length = 13 ∧ vals φ σ r.row = t.left.cw) ∧ val φ σ r.value = t.left.Pv ∧
      Ran.Any.Forces X x.cls Top.clearAt (stepsOf X φ x S) S.mu S.m Cz key (fun l => vk σ (own l))
        (fun l => vk σ (ts l)) (v com) (vk σ cnt) (v digest) t := by
  obtain ⟨⟨c1, c2, c3, c4, c5, -⟩, c6, -⟩ := class_all x hx S
  have mem : (x.cls.pins, x.cls.tabs) ∈ Any.pinnedClasses := by
    rw [← has_all.1]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  exact inner_forces R X φ lb σ _ _ (x.c.top S) (All.Any.parts X.O lb own x.c) x.cls own ts (Out.read σ)
    _ _ _ Cz key digest com cnt T mem c1 c2 c3 c4 c5 c6 fun s cl ρ =>
      have hH := (has_all.2 x hx).2 Top.clearAt s cl ρ 0 0
      ⟨(agree_all x hx S _ hS hH).1, hk _ _ rfl, fun hZ => parts_ok T hx S hS σ own hH rfl hZ⟩

theorem inner_follows_pinned (T : Top.Tied X φ lb) {x : Row} (hx : x ∈ classes) (S : Stack) (hS : S.lty = 4)
    {Z : Digested} (hH : x.Has Z) (hi : Z.ids₁ = cols₁) (hZ : ∃ l, Digested.Fits { Z with l := l })
    (W : Type) [Inhabited W] (wd : W → ℕ → K) : FollowsQ (InnerGame.Any.innerQ wd Ran.e4 Z) (stepsOf X φ x S) := by
  obtain ⟨hA, -, -, ⟨-, hn', -⟩, -⟩ := agree_all x hx S Z hS hH
  obtain ⟨-, fits⟩ := schedule_all x hx Z hH hi
  obtain ⟨l, hl⟩ := id hZ
  obtain ⟨-, s, hM⟩ := hH
  refine inner_follows R X φ lb _ _ Z _ _ _ W wd T hZ hA (fun t => ?_) (fun l p v => ?_) fun a cs out =>
    Any.open_follows R X lb φ _ _ _ _ T (fits R X T.word) W _ wd _ out a cs
  · rw [← machine_free x.tabs s, ← hM]
    exact (Rows.Any.rows_of_link Link.Any.xlink_all R X φ lb _ T hl).2 t
  · rw [hn']
    exact Any.half_steps K R E4 X φ T.named _ _ _ l p v

end Aggregate.Iop.Fidelity.PinsTie.Any
