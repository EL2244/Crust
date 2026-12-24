import Graupel.Flat.Proof.Known.Signer
/-! # Flat Graupel: how the state of the sums and the state of the ideal signer are tied -/
noncomputable section
namespace Graupel.Flat.Known
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps)
open Graupel.Flat.Signer (Named Try)
open Graupel.Flat.Sums (Stage Tries Ready blocksAt)
variable {Y : Type}

/-! ## The state of the layer -/
def bare (h : Sums.Kept Y) : Sums.Kept Unit := ⟨h.x, h.id, h.α, ()⟩
def bareStage : Stage Y → Stage Unit
  | .new => .new | .fixed h => .fixed (bare h) | .opened h μ W => .opened (bare h) μ W
  | .told h μ r o => .told (bare h) μ r o | .over => .over
def bared (t : Tries Y) : Tries Unit := ⟨t.blocks, t.used, fun τ => bareStage (t.stage τ), t.closed⟩
section
variable {t : Tries Y} {τ : Name}
theorem bared_put (v) : (bared t).put τ (bareStage v) = bared (t.put τ v) :=
  congrArg (Tries.mk _ _ · _) (comp_update bareStage t.stage τ v).symm
theorem bared_after (x b y) : (bared t).after x b () = bared (t.after x b y) :=
  congrArg (Tries.mk _ _ · _) (comp_update bareStage t.stage x.τ (.fixed ⟨x, b.1, b.2, y⟩)).symm
theorem bared_shut (m agreed) : (bared t).shut τ m agreed = bared (t.shut τ m agreed) :=
  congrArg (Tries.mk _ _ · _) (comp_update bareStage t.stage τ .over).symm
theorem bared_ready {E C T bad table x b} : Ready E C T bad table x (bared t) b ↔ Ready E C T bad table x t b := by
  have : (bared t).stage x.τ = .new ↔ t.stage x.τ = .new := by
    show bareStage _ = _ ↔ _; cases t.stage x.τ <;> simp [bareStage]
  unfold Ready; rw [this]; rfl
theorem bared_fixed {k} (e : (bared t).stage τ = .fixed k) : ∃ h, t.stage τ = .fixed h := by
  change bareStage _ = _ at e; cases n : t.stage τ <;> simp [bareStage, n] at e ⊢
theorem bared_opened {k μ W} (e : (bared t).stage τ = .opened k μ W) : ∃ h, t.stage τ = .opened h μ W := by
  change bareStage _ = _ at e; cases n : t.stage τ <;> simp [bareStage, n] at e ⊢; exact e.2
theorem bared_told {k μ r o} (e : (bared t).stage τ = .told k μ r o) : ∃ h, t.stage τ = .told h μ r o := by
  change bareStage _ = _ at e; cases n : t.stage τ <;> simp [bareStage, n] at e ⊢; exact e.2
theorem put_shut (v m agreed) : (t.put τ v).shut τ m agreed = t.shut τ m agreed :=
  congrArg (Tries.mk _ _ · _) (update_idem ..)
end

/-! ## The state of the signer -/
variable (g : (z : Top) → z.Ans) (d : Dealt)
/-- The signer's data of the attempt h, for the noisy nonce y. -/
def tryOf (h : Sums.Kept Y) (y : Pair) : Try := fixedTry h.x.τ (h.id, d.clear h.α) y
def Match (τ : Name) : Stage (Vec 5 Fq) → Signer.Stage Try → Prop
  | .new, s => s = .new
  | .fixed h, s => h.x.τ = τ ∧ ∃ y, modq y.1 = h.y ∧ s = .fixed (tryOf d h y)
  | .opened h μ W, s => h.x.τ = τ ∧ ∃ y, modq y.1 = h.y ∧ s = .opened μ (openedTry g d (tryOf d h y) μ W)
  | .told h μ r o, s => h.x.τ = τ ∧ ∃ y W, modq y.1 = h.y ∧ s = .told μ (toldTry d (openedTry g d (tryOf d h y) μ W) r o)
  | .over, _ => True
structure Tied (t : Tries (Vec 5 Fq)) (u : Signer.Tries Named Try) : Prop where
  blocks : u.blocks = t.blocks.map fun b => (b.1, d.clear b.2)
  used : u.used = t.used
  stage : ∀ τ, Match g d τ (t.stage τ) (u.stage τ)
  freed : u.freed ⊆ freedOf d.κ t.closed
variable {g d} {t : Tries (Vec 5 Fq)} {u : Signer.Tries Named Try} {τ : Name}
theorem Tied.start : Tied g d .start .start := ⟨rfl, rfl, fun _ => rfl, List.nil_subset _⟩
theorem Tied.at (s : Tied g d t u) {v} (e : t.stage τ = v) : Match g d τ v (u.stage τ) := e ▸ s.stage τ
theorem Tied.update (s : Tied g d t u) {v w} (m : Match g d τ v w) (a : Name) :
    Match g d a (update t.stage τ v a) (update u.stage τ w a) := by
  by_cases c : a = τ
  · subst c; rwa [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]; exact s.stage a
theorem Tied.put (s : Tied g d t u) {v w} (m : Match g d τ v w) : Tied g d (t.put τ v) (u.put τ w) :=
  ⟨s.blocks, s.used, s.update m, s.freed⟩
theorem Tied.grown (s : Tied g d t u) (x v) : Tied g d (t.grown g x v)
    { u with blocks := u.blocks ++ List.ofFn fun b => ((blocksAt g x v b).1, d.clear (blocksAt g x v b).2) } :=
  ⟨by simp only [Tries.grown, List.map_append, List.map_ofFn, s.blocks]; rfl, s.used, s.stage, s.freed⟩
theorem Tied.after (s : Tied g d t u) (x : Sums.Fix) (b : Seed × Streams) (y : Pair) : Tied g d (t.after x b (modq y.1))
    { u.put x.τ (.fixed (fixedTry x.τ (b.1, d.clear b.2) y)) with used := (x.no, x.k) :: u.used } :=
  ⟨s.blocks, congrArg (_ :: ·) s.used, s.update (v := .fixed ⟨x, b.1, b.2, modq y.1⟩) ⟨rfl, y, rfl, rfl⟩, s.freed⟩
/-- A released attempt has a true mark. -/
theorem holds {h : Sums.Kept (Vec 5 Fq)} {y μ W} {m : Mark} {x : Signer.Close} (value : x.value = m.value) (α : m.streams = h.α)
    (k : m.lock.attempt = h.x.τ.2) (r : Signer.Released x (toldTry d (openedTry g d (tryOf d h y) μ W) m.report m.pick)) :
    m.Holds d.κ := by
  obtain ⟨-, _, ⟨⟩, shut, same⟩ := r
  obtain ⟨names, accepts⟩ := not_or.1 shut
  rw [Mark.Holds, α, k, ← value]
  refine ⟨not_not.1 names, Fin.ext ?_, ?_⟩
  · exact (Nat.cast_injective (sub_eq_zero.1 same)).symm
  · by_contra n
    exact accepts ((if_neg n).trans_ne one_ne_zero)
theorem Tied.shut (s : Tied g d t u) {μ} {m : Mark} {agreed p : Prop} (r : p → agreed ∧ m.Holds d.κ ∧ m.μ = μ) :
    Tied g d (t.shut τ m agreed) { u.put τ .over with freed := if p then μ :: u.freed else u.freed } := by
  refine ⟨s.blocks, s.used, s.update (v := .over) trivial, ?_⟩
  have old : u.freed ⊆ freedOf d.κ (if agreed then m :: t.closed else t.closed) := by
    split_ifs
    exacts [List.Subset.trans s.freed (List.map_subset _ (List.filter_subset _ (List.subset_cons_self ..))), s.freed]
  show (if p then μ :: u.freed else u.freed) ⊆ _
  split_ifs with a
  · refine List.cons_subset.2 ⟨?_, old⟩
    obtain ⟨b, c, e⟩ := r a
    exact List.mem_map.2 ⟨m, List.mem_filter.2 ⟨by simp [Tries.shut, b], decide_eq_true c⟩, e⟩
  · exact old
end Graupel.Flat.Known
