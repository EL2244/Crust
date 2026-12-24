import KeyMoves.Proof.Members
import KeyMoves.Statement.Setup

/-! # The forest of a set-up: paths to the top, makers, givers and the keys of nodes -/
namespace KeyMoves
open Finset Function
variable {T : Sorts} {D : Design T} {y : Layout} {L W W' : Finset ℕ} {x g : ℕ}

namespace Layout
/-- The tests of the forest that the paths need. -/
structure Wood (y : Layout) (L : Finset ℕ) : Prop where
  nodup : y.nodes.Nodup
  up : ∀ W ∈ y.nodes, ∀ W', y.parent W = some W' → W' ∈ y.nodes ∧ W ⊂ W'
  two : ∀ W ∈ y.nodes, y.parent W = none → ∃ a b, y.makers L W = [a, b] ∧ a ≠ b ∧ a ∈ L \ W ∧ b ∈ L \ W
theorem Fits.wood {K : Com T} {kind} (h : y.Fits D L K kind) (hL : L ⊆ K.all) : y.Wood L := by
  obtain ⟨-, -, -, -, h1, -, h2⟩ := h
  refine ⟨h1, fun W hW W' e => (h2 W hW).1 W' e, fun W hW e => ?_⟩
  obtain ⟨n, o, c⟩ := (h2 W hW).2 e
  have m (a) : a ∈ (y.order W).filter (· ∈ L) ↔ a ∈ L \ W := by
    rw [List.mem_filter, ← List.mem_toFinset, o]; simp only [mem_sdiff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hL h.1, h.2⟩, h.1⟩⟩
  have nd := n.filter (· ∈ L)
  have len : 2 ≤ ((y.order W).filter (· ∈ L)).length := by
    rw [← List.toFinset_card_of_nodup nd]; exact c.trans (card_le_card fun a ha => List.mem_toFinset.2 ((m a).2 ha))
  unfold makers
  generalize (y.order W).filter (· ∈ L) = l at m nd len
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at len
  · simp at len
  · exact ⟨a, b, rfl, by rintro rfl; simp at nd, (m a).1 (by simp), (m b).1 (by simp)⟩

/-- The number of nodes above a set. -/
def above (y : Layout) (W : Finset ℕ) : ℕ := #(y.nodes.toFinset.filter (W ⊂ ·))
theorem Wood.above_lt (h : y.Wood L) (hW : W ∈ y.nodes) (e : y.parent W = some W') : y.above W' < y.above W := by
  obtain ⟨m, s⟩ := h.up W hW W' e
  refine card_lt_card ⟨fun X hX => ?_, fun hs => ?_⟩
  · simp only [mem_filter] at hX ⊢; exact ⟨hX.1, s.trans hX.2⟩
  · have := hs (mem_filter.2 ⟨List.mem_toFinset.2 m, s⟩); simp at this
theorem above_lt_length (hW : W ∈ y.nodes) : y.above W < y.nodes.length := by
  refine lt_of_lt_of_le (card_lt_card ⟨filter_subset _ _, fun hs => ?_⟩) (List.toFinset_card_le _)
  have := hs (List.mem_toFinset.2 hW); simp at this
/-- Induction from the tops down. -/
theorem Wood.down (h : y.Wood L) {P : Finset ℕ → Prop} (step : ∀ W ∈ y.nodes, (∀ W', y.parent W = some W' → P W') → P W) : ∀ W ∈ y.nodes, P W := by
  intro W hW
  induction hn : y.above W using Nat.strong_induction_on generalizing W with
  | _ n ih => exact step W hW fun W' e => ih _ (hn ▸ h.above_lt hW e) W' (h.up W hW W' e).1 rfl
theorem Wood.iterate (h : y.Wood L) : ∀ W ∈ y.nodes, ∀ n, y.above W ≤ n → (fun W => (y.parent W).getD W)^[n] W = y.top W ∧
    y.top W ∈ y.nodes ∧ y.parent (y.top W) = none ∧ W ⊆ y.top W ∧ ∀ W', y.parent W = some W' → y.top W' = y.top W := by
  refine h.down fun W hW ih => ?_
  have lt := above_lt_length hW
  rcases e : y.parent W with _ | W'
  · have fix (n) : (fun W => (y.parent W).getD W)^[n] W = W := iterate_fixed (by simp [e]) n
    intro n _; simp [top, fix, hW, e]
  · have lt' := h.above_lt hW e
    have go (n) (hn : y.above W ≤ n) : (fun W => (y.parent W).getD W)^[n] W = y.top W' := by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [iterate_succ_apply]; simp only [e, Option.getD_some]; exact (ih W' e n (by omega)).1
    have t : y.top W = y.top W' := go _ lt.le
    obtain ⟨-, a, b, c, -⟩ := ih W' e _ le_rfl
    intro n hn
    exact ⟨by rw [go n hn, t], t ▸ a, t ▸ b, t ▸ (h.up W hW W' e).2.subset.trans c, by rintro _ ⟨⟩; exact t.symm⟩
theorem Wood.top_mem (h : y.Wood L) (hW : W ∈ y.nodes) : y.top W ∈ y.nodes := (h.iterate W hW _ le_rfl).2.1
theorem Wood.top_parent (h : y.Wood L) (hW : W ∈ y.nodes) : y.parent (y.top W) = none := (h.iterate W hW _ le_rfl).2.2.1
theorem Wood.top_subset (h : y.Wood L) (hW : W ∈ y.nodes) : W ⊆ y.top W := (h.iterate W hW _ le_rfl).2.2.2.1
theorem Wood.top_up (h : y.Wood L) (hW : W ∈ y.nodes) (e : y.parent W = some W') : y.top W' = y.top W := (h.iterate W hW _ le_rfl).2.2.2.2 W' e
theorem top_self (e : y.parent W = none) : y.top W = W := iterate_fixed (by simp [e]) _
theorem Wood.maker (h : y.Wood L) (hW : W ∈ y.nodes) (hg : g ∈ y.makers L (y.top W)) : g ∈ L \ y.top W := by
  obtain ⟨a, b, e, -, ha, hb⟩ := h.two _ (h.top_mem hW) (h.top_parent hW)
  rw [e] at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> assumption
/-- No node adds a maker of its top. -/
theorem Wood.maker_not_added (h : y.Wood L) (hW : W ∈ y.nodes) (hg : g ∈ y.makers L (y.top W)) : ¬ y.Adds L g W := by
  rintro ⟨-, -, h1, h2⟩
  rcases e : y.parent W with _ | W'
  · exact h1 e (top_self e ▸ hg)
  · exact (mem_sdiff.1 (h.maker hW hg)).2 (h.top_up hW e ▸ h.top_subset (h.up W hW W' e).1 (h2 W' e))
/-- The giver of a node toward a place. -/
def giver (y : Layout) (L W : Finset ℕ) (x : ℕ) : Option ℕ := (y.makers L (y.top W))[if y.second (y.top W) x then 1 else 0]?
theorem mem_part : W ∈ y.part L g x ↔ W ∈ y.nodes ∧ y.Adds L x W ∧ y.giver L W x = some g := by
  simp only [part, giver, List.mem_filter, decide_eq_true_eq]
theorem giver_maker (e : y.giver L W x = some g) : g ∈ y.makers L (y.top W) := List.mem_of_getElem? e
theorem Wood.giver (h : y.Wood L) (hW : W ∈ y.nodes) (x : ℕ) : ∃ g, y.giver L W x = some g := by
  obtain ⟨a, b, e, -⟩ := h.two _ (h.top_mem hW) (h.top_parent hW)
  unfold Layout.giver; rw [e]; split <;> simp
theorem mem_members : W ∈ y.members ↔ W ∈ y.nodes ∧ W ∈ y.family := by simp [members]
end Layout

/-- The key that came for a node stands in the part of its giver. -/
theorem came_at {part : ℕ → List (Key T)} {givers : List ℕ} (hg : g ∈ givers) (hW : W ∈ y.part L g x) :
    (givers.flatMap fun g => (y.part L g x).zip (part g)).lookup W = ((y.part L g x).zip (part g)).lookup W := by
  have out {a} (ne : a ≠ g) : ((y.part L a x).zip (part a)).lookup W = none := List.lookup_eq_none_iff.2 fun z hz => by
    have := (List.of_mem_zip hz).1; simp only [bne_iff_ne]; rintro rfl
    exact ne (Option.some.inj ((Layout.mem_part.1 this).2.2.symm.trans (Layout.mem_part.1 hW).2.2))
  have all (l : List ℕ) : (l.flatMap fun g => (y.part L g x).zip (part g)).lookup W = if g ∈ l then ((y.part L g x).zip (part g)).lookup W else none := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.lookup_append, ih]
      by_cases ea : a = g
      · subst ea; split <;> simp
      · simp [out ea, Ne.symm ea]
  rw [all, if_pos hg]
theorem lookup_zip_map {l : List (Finset ℕ)} {f : Finset ℕ → Key T} (hl : W ∈ l) : (l.zip (l.map f)).lookup W = some (f W) := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    by_cases e : W = a
    · subst e; simp
    · simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e]; exact ih (by simpa [e] using hl)
theorem lookup_zip_mem {l : List (Finset ℕ)} {ks : List (Key T)} (hl : W ∈ l) (len : ks.length = l.length) : ∃ key ∈ ks, (l.zip ks).lookup W = some key := by
  induction l generalizing ks with
  | nil => simp at hl
  | cons a l ih =>
    rcases ks with _ | ⟨b, ks⟩
    · simp at len
    by_cases e : W = a
    · subst e; simp
    · obtain ⟨key, m, h⟩ := ih (ks := ks) (by simpa [e] using hl) (by simpa using len)
      exact ⟨key, by simp [m], by simp only [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e, h]⟩

namespace Run
variable {r r' : Run T} {came came' : Finset ℕ → Key T}
theorem nodeKey_fuel (h : y.Wood L) : ∀ W ∈ y.nodes, ∀ n m, y.above W < n → y.above W < m → r.nodeKey D y came n W = r.nodeKey D y came m W := by
  refine h.down fun W hW ih n m hn hm => ?_
  obtain ⟨n, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  simp only [nodeKey]; split
  · rfl
  · split
    · next W' e => have := h.above_lt hW e; rw [ih W' e n m (by omega) (by omega)]
    · rfl
/-- The key of a node, with the fuel of the steps. -/
abbrev nk (D : Design T) (r : Run T) (y : Layout) (came : Finset ℕ → Key T) := r.nodeKey D y came (y.nodes.length + 1)
theorem nk_added (hA : y.Adds r.sets.1 r.me.index W) : r.nk D y came W = came W := by simp only [nodeKey, if_pos hA]
theorem nk_down (h : y.Wood L) (hW : W ∈ y.nodes) (hA : ¬ y.Adds r.sets.1 r.me.index W) (e : y.parent W = some W') :
    r.nk D y came W = .prf (r.nk D y came W') (D.H (.down r.rid W)) := by
  have := h.above_lt hW e; have := Layout.above_lt_length hW
  rw [nk, nodeKey, if_neg hA]; simp only [e]
  rw [nodeKey_fuel h W' (h.up W hW W' e).1 _ (y.nodes.length + 1) (by omega) (by omega)]
theorem nk_top (hA : ¬ y.Adds r.sets.1 r.me.index W) (e : y.parent W = none) :
    r.nk D y came W = .prf (r.kappa D (((y.makers r.sets.1 W).erase r.me.index).headD 0)) (D.H (.top r.rid W)) := by
  rw [nk, nodeKey, if_neg hA]; simp only [e]
/-- A key in a part names its run and its node. -/
theorem nk_form (y : Layout) (W : Finset ℕ) : r.nk D y (fun _ => .own 0) W = .own 0 ∨ ∃ s, r.nk D y (fun _ => .own 0) W = .prf s (D.H (.down r.rid W)) ∨
    r.nk D y (fun _ => .own 0) W = .prf s (D.H (.top r.rid W)) := by
  rw [nk, nodeKey]; split
  · exact .inl rfl
  · split
    · exact .inr ⟨_, .inl rfl⟩
    · exact .inr ⟨_, .inr rfl⟩
end Run

end KeyMoves
