import Refine.Serac.Proof.Armed.Base
/-! # No step but a pass brings an attempt -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident)
open Common (Bytes)

variable {c : Coordinator} {b : Board} {K : List Ident} {x : Live}

/-- All attempts of the board have their keys in K. -/
structure Under (K : List Ident) (b : Board) : Prop where
  ready : ∀ a ∈ b.ready, a.key ∈ K
  current : ∀ x ∈ b.current, x.of.key ∈ K
  ahead : ∀ x ∈ b.ahead, x.of.key ∈ K
theorem under_iff : Under K b ↔ b.keys ⊆ K := by
  simp only [Board.keys, Board.pending, Board.flights, List.map_append, List.map_map, List.append_subset, List.subset_def, List.mem_map,
    List.mem_append, Option.mem_toList, Function.comp]
  refine ⟨fun h => ?_, fun h => ⟨fun a m => h (.inl ⟨a, m, rfl⟩), fun x m => h (.inr (.inl ⟨x, m, rfl⟩)), fun x m => h (.inr (.inr ⟨x, m, rfl⟩))⟩⟩
  rintro _ (⟨a, m, rfl⟩ | ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩)
  exacts [h.ready a m, h.current a m, h.ahead a m]
theorem Under.self (b : Board) : Under b.keys b := under_iff.2 fun _ m => m

namespace Under
variable (h : Under K b)
include h
theorem noCurrent : Under K { b with current := none } := { h with current := by simp }
theorem noAhead : Under K { b with ahead := none } := { h with ahead := by simp }
theorem put (k : x.of.key ∈ K) : Under K { b with current := some x } := { h with current := by rintro _ ⟨⟩; exact k }
theorem counted (k : Counts) : Under K { b with counts := k } := { h with }
theorem close (x : Live) : Under K (b.close x) := { h with }
theorem closeIf (o : Option Live) : Under K (b.closeIf o) := by cases o; exacts [h, h.close _]
theorem cut (x : Live) : Under K (b.cut x) := { h with }
theorem cutIf (o : Option Live) : Under K (b.cutIf o) := by cases o; exacts [h, h.cut _]
theorem retell : Under K b.retell := { h with }
theorem closeFlights : Under K b.closeFlights := { (h.retell.noCurrent.noAhead.cutIf _).closeIf _ with }
theorem start (M m) : Under K (b.start c M m).2.1 ∧ ∀ x ∈ (b.start c M m).1, x.of.key ∈ K := by
  unfold Board.start
  split
  · exact ⟨h, by simp⟩
  · rename_i a e
    exact ⟨{ h with ready := fun y m => h.ready y (List.mem_of_mem_dropLast m) }, by rintro _ ⟨⟩; exact h.ready a (List.mem_of_getLast? e)⟩
theorem look (M m) : Under K (b.look c M m).1 := by
  unfold Board.look
  split
  · exact { (h.start M m).1 with ahead := (h.start M m).2 }
  · exact h
theorem opens (M) : Under K (b.opens c M).2 := by
  unfold Board.opens
  split
  · split
    exacts [h, { h with }]
  · have := (show Under K (b.closed c).2 from { h with }).start (c := c) M (b.closed c).1
    exact { this.1 with current := this.2 }
theorem nameKit (x : Live) (m) : Under K (b.nameKit x m).1 ∧ (b.nameKit x m).2.1.of = x.of := by
  unfold Board.nameKit
  rcases b.source x with _ | i
  · exact ⟨h, rfl⟩
  rcases e : b.pools[i]? with _ | s
  · simpa [e] using h
  rcases e' : s.free.getLast? with _ | κ <;> simp only [Option.bind_some, e, e', Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  exacts [⟨h, trivial⟩, ⟨{ h with }, trivial⟩]
theorem spend (y : Ident) (x : Live) : Under K (b.spend y x).1 ∧ (b.spend y x).2.of = x.of := by
  unfold Board.spend
  rcases placeOf b.items y with _ | i
  · exact ⟨h, rfl⟩
  rcases e : b.items[i]? with _ | s <;> simp only [Option.bind_some, e, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  exacts [⟨h, trivial⟩, ⟨{ h with }, trivial⟩]
theorem advance (M) (k : x.of.key ∈ K) : Under K (b.advance c M x).2 := by
  have h1 : Under K (b.closed c).2 := { h with }
  unfold Board.advance
  dsimp only
  generalize (b.closed c).2 = b1 at h1
  generalize List.mapIdx _ _ = m
  generalize e2 : (if x.sent + 1 = _ then b1.nameKit _ m else _) = r2
  have h2 : Under K r2.1 ∧ r2.2.1.of = x.of := by rw [← e2]; split; exacts [h1.nameKit _ _, ⟨h1, rfl⟩]
  generalize e3 : (if r2.2.1.sent ≤ _ then r2.1.spend _ _ else _) = r3
  have h3 : Under K r3.1 ∧ r3.2.of = r2.2.1.of := by rw [← e3]; split; exacts [h2.1.spend _ _, ⟨h2.1, rfl⟩]
  refine Under.put ?_ (by rw [h3.2, h2.2]; exact k)
  split
  exacts [h3.1.look _ _, h3.1]
theorem settle : Under K (b.settle c).2 := by
  have h1 : Under K b.promote := by
    unfold Board.promote
    split
    exacts [{ h with current := h.ahead, ahead := by simp }, h]
  unfold Board.settle
  dsimp only
  split
  · exact h1
  · split
    exacts [h1.noCurrent.close _, h1]
theorem goOn : Under K (b.goOn c).2 := by
  unfold Board.goOn
  split
  · exact h
  dsimp only
  have h0 := Under.settle (c := c) (b := { b with told := [], lastKit := none }) { h with }
  generalize Board.settle c _ = u at h0 ⊢
  generalize e : (if u.1 = true then u else u.2.settle c) = r
  have h1 : Under K r.2 := by rw [← e]; split; exacts [h0, h0.settle]
  split
  · exact h1
  · rcases e1 : r.2.current with _ | x
    exacts [h1.opens _, h1.noCurrent.advance _ (h1.current x e1)]
theorem resume : Under K (b.resume c).2 := by
  unfold Board.resume
  split
  exacts [h.closeFlights.goOn, h.goOn]
theorem begin (ctx M) : Under K (b.begin c ctx M).2 := by
  unfold Board.begin
  dsimp only
  split
  exacts [h, Under.goOn { h.closeFlights with }]
theorem refuse (x e) : Under K (b.refuse x e).2 := by
  exact (h.retell.cut x).noAhead.closeIf _
omit h in
theorem add_of {p S answers y s} (e : x.add p S answers = .ok (y, s)) : y.of = x.of := by
  unfold Live.add at e
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at e
  repeat' split at e
  all_goals first | cases e | skip
  all_goals rfl
theorem takeAhead (answers) : Under K (b.takeAhead c answers) := by
  unfold Board.takeAhead
  split
  · exact h
  rename_i x e
  split
  · rename_i y e'
    exact { h with ahead := by rintro _ ⟨⟩; rw [add_of e']; exact h.ahead x (Option.filter_eq_some_iff.1 e).1 }
  · exact Under.close (b := { b.tried with ahead := none }) { h.noAhead with } _
theorem release (k : x.of.key ∈ K) (own) : ∀ s ∈ b.release c x own, Under K s.2 := by
  intro s e
  unfold Board.release at e
  dsimp only at e
  split at e
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
    split
    · unfold Board.finish
      dsimp only
      split
      exacts [{ h with }, Under.goOn { h with }]
    · exact h.refuse _ _
  · cases e
    split
    · exact h.refuse _ _
    · rename_i t _
      rcases openReply _ _ _ t.sums _ _ _ with _ | y
      exacts [h.refuse _ _, (h.put (x := { x with common := y }) k).goOn]
theorem round (answers) : ∀ s ∈ b.round c answers, Under K s.2 := by
  intro s e
  unfold Board.round at e
  split at e
  · cases e
    unfold Board.heard
    split_ifs
    exacts [Under.goOn { h with }, h.closeFlights, h]
  rename_i x ex
  dsimp only at e
  generalize List.map _ (SeedEngine.Batch.listed _) = n at e
  have h0 : Under K { b with current := none, waits := false } := { h.noCurrent with }
  split at e
  · cases e; exact h0.refuse _ _
  split at e
  · exact (h0.counted _).release (h.current x ex) _ s e
  · cases e
    split
    · rename_i y passes e'
      have t := Under.takeAhead (c := c) (b := { b with current := none, waits := false, counts := { b.counts with
        stages := b.counts.stages + if 0 < x.sent then 1 else 0 } }) { h.noCurrent with }
      refine Under.goOn ?_
      split
      exacts [(t _).put (by rw [add_of e']; exact h.current x ex), (t _).close _]
    · exact (h0.counted _).refuse _ _
theorem lacks (attempts nonces) : Under K (b.lacks c attempts nonces).2 := by
  have : Under K (if b.message = none then b.closeFlights else b) := by split; exacts [h.closeFlights, h]
  exact { this with }
theorem locked (want n) : Under K (b.cleared.locked c want n) := by
  unfold Board.locked
  split <;> exact { h with }
end Under

theorem Goes.follows {b' : Board} (g : Goes c b b') (u : Under b.keys b') : Follows c b b' := ⟨g.1, g.2.1, g.2.2, under_iff.1 u⟩
theorem fresh_of {g : Bytes} (h : ¬ b.Knows g) : Fresh b g := by
  rintro x m rfl
  refine h ?_
  simp only [Board.Knows, Board.ids, Board.kits, Board.keys, Board.pending, Board.flights, List.mem_append, List.mem_map, List.mem_flatMap,
    List.map_append, List.map_map, Function.comp] at m ⊢
  rcases m with (⟨k, m, rfl⟩ | ⟨s, m, κ, -, rfl⟩) | ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩
  exacts [.inl (.inl ⟨k, m, rfl⟩), .inl (.inr ⟨s, m, rfl⟩), .inr (.inl ⟨a, m, rfl⟩), .inr (.inr (.inl ⟨a, m, rfl⟩)), .inr (.inr (.inr ⟨a, m, rfl⟩))]
theorem fresh_on {b' : Board} {g : Bytes} (F : Follows c b b') (h : Fresh b g) : Fresh b' g := fun x m => h x <| by
  simp only [List.mem_append] at m ⊢
  exact m.imp (Or.imp (F.2.1 ·) (F.2.2.1 ·)) (F.2.2.2 ·)

end Refine.Serac.Proof.Armed
