import KeyMoves.Proof.Forest
import KeyMoves.Bytes.Statement.Runs

/-! # Counters in the forest of a set-up

The top of a node and the key of a node are recursions on a counter, which the steps set by the number of nodes. In a forest that passes its tests
no counter ends the walk from a node early. The steps take tops and keys at nodes alone: parts and members are lists of nodes, and the tests make each
set of the family a node. `Tested.lean` shows that the steps run on such forests alone. -/
noncomputable section
namespace KeyMoves.Counters
open Finset Function Common
variable {T : Sorts} {D : Design T} {y : Layout} {L W W' : Finset ℕ} {K : Com T} {kind : Kind}

/-- The parent of a node is a node with fewer nodes above it. -/
theorem climbs (h : y.Fits D L K kind) (hW : W ∈ y.nodes) (e : y.parent W = some W') : W' ∈ y.nodes ∧ y.above W' < y.above W := by
  obtain ⟨m, s⟩ := (h.2.2.2.2.2.2 W hW).1 W' e
  refine ⟨m, card_lt_card ⟨fun X hX => ?_, fun hs => ?_⟩⟩
  · simp only [mem_filter] at hX ⊢; exact ⟨hX.1, s.trans hX.2⟩
  · have := hs (mem_filter.2 ⟨List.mem_toFinset.2 m, s⟩); simp at this
theorem reaches (h : y.Fits D L K kind) (n : ℕ) : ∀ W ∈ y.nodes, y.above W ≤ n → y.parent ((fun W => (y.parent W).getD W)^[n] W) = none := by
  induction n with
  | zero =>
    intro W hW l
    rcases e : y.parent W with _ | W'
    · exact e
    · have := (climbs h hW e).2; omega
  | succ n ih =>
    intro W hW l
    rcases e : y.parent W with _ | W'
    · rw [iterate_fixed (by simp [e])]; exact e
    · have := climbs h hW e
      rw [iterate_succ_apply]; simp only [e, Option.getD_some]; exact ih W' this.1 (by omega)
/-- **Tops.** The top of a node has no parent, and each count from the number of nodes on gives the same top. -/
theorem top_same (h : y.Fits D L K kind) (hW : W ∈ y.nodes) :
    y.parent (y.top W) = none ∧ ∀ n, y.nodes.length ≤ n → (fun W => (y.parent W).getD W)^[n] W = y.top W := by
  have e : y.parent (y.top W) = none := reaches h _ W hW (Layout.above_lt_length hW).le
  refine ⟨e, fun n l => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + y.nodes.length := ⟨n - y.nodes.length, by omega⟩
  rw [iterate_add_apply]
  exact iterate_fixed (x := y.top W) (by simp [e]) m

/-- The key of a node, with any key `other W` where the count ends. -/
def nodeKeyOr (D : Design T) (other : Finset ℕ → Key T) (r : Run T) (y : Layout) (came : Finset ℕ → Key T) : ℕ → Finset ℕ → Key T
  | 0, W => other W
  | n + 1, W => if y.Adds r.sets.1 r.me.index W then came W else match y.parent W with
    | some W' => .prf (nodeKeyOr D other r y came n W') (D.H (.down r.rid W))
    | none => .prf (r.kappa D (((y.makers r.sets.1 W).erase r.me.index).headD 0)) (D.H (.top r.rid W))
theorem nodeKeyOr_above (h : y.Fits D L K kind) (other r came) (n : ℕ) :
    ∀ m, ∀ W ∈ y.nodes, y.above W < n → y.above W < m → nodeKeyOr D other r y came n W = r.nodeKey D y came m W := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro m W hW a b
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nodeKeyOr, Run.nodeKey]; split
    · rfl
    · rcases e : y.parent W with _ | W'
      · rfl
      · have := climbs h hW e
        simp only [ih m W' this.1 (by omega) (by omega)]
/-- **Keys.** At each node, the key that the steps form is the same at each count from the number of nodes on, with any key where the count ends. -/
theorem nodeKey_same (h : y.Fits D L K kind) (hW : W ∈ y.nodes) (other : Finset ℕ → Key T) (r : Run T) (came : Finset ℕ → Key T) (n : ℕ)
    (l : y.nodes.length ≤ n) : r.nodeKey D y came (y.nodes.length + 1) W = nodeKeyOr D other r y came n W :=
  have := Layout.above_lt_length hW
  (nodeKeyOr_above h other r came n _ W hW (by omega) (by omega)).symm

open Bytes Classical
variable {F : Frame T} {K : Com (On T)}
/-- The key of a node on bytes, with any code `other W` where the count ends. -/
def bytesKeyOr (other : Finset ℕ → Bytes.Code F (Key (On T))) (r : Run (On T)) (y : Layout) (came : Finset ℕ → Key (On T)) :
    ℕ → Finset ℕ → Bytes.Code F (Key (On T))
  | 0, W => other W
  | n + 1, W => if y.Adds r.sets.1 r.me.index W then pure (came W) else match y.parent W with
    | some W' => do prf (← bytesKeyOr other r y came n W') (.down r.rid W)
    | none => do prf (← kappa r (((y.makers r.sets.1 W).erase r.me.index).headD 0)) (.top r.rid W)
theorem bytesKeyOr_above (h : y.Fits F.design L K kind) (other r came) (n : ℕ) :
    ∀ m, ∀ W ∈ y.nodes, y.above W < n → y.above W < m → bytesKeyOr (F := F) other r y came n W = nodeKey r y came m W := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro m W hW a b
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [bytesKeyOr, nodeKey]; split
    · rfl
    · rcases e : y.parent W with _ | W'
      · rfl
      · have := climbs h hW e
        simp only [ih m W' this.1 (by omega) (by omega)]
/-- **Keys on bytes.** The same for the code that forms the key on bytes, with any code where the count ends. -/
theorem bytesKey_same (h : y.Fits F.design L K kind) (hW : W ∈ y.nodes) (other : Finset ℕ → Bytes.Code F (Key (On T))) (r : Run (On T))
    (came : Finset ℕ → Key (On T)) (n : ℕ) (l : y.nodes.length ≤ n) : nodeKey r y came (y.nodes.length + 1) W = bytesKeyOr other r y came n W :=
  have := Layout.above_lt_length hW
  (bytesKeyOr_above h other r came n _ W hW (by omega) (by omega)).symm

end KeyMoves.Counters
