import Refine.OutsideTables.Statement.Joined
import Refine.OutsideTables.Proof.Coordinator.Read
import Refine.Frazil.Proof.Ends
/-! # The draws end on rich streams -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Rust outside_tables Refine.SeedEngine Classical
open Refine.Frazil (Rich RichTape Try)
open Refine.Frazil.Rich
open Refine.OutsideTables.Desk Refine.OutsideTables.Desk.Proof

namespace Wet
theorem sum_some {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} (h : ∀ a, (f a).isSome) : (total l f).isSome :=
  map_some (mapM_some fun a _ => h a)
theorem ite_some {α : Type} {c : Prop} [Decidable c] {x y : Option α} (a : x.isSome) (b : y.isSome) : (if c then x else y).isSome := by split <;> assumption
theorem there_need (c : Prop) (e) {β : Type} {f : Unit → Try β} (h : There (f ())) : There ((need c e : Try Unit) >>= f) := there_bind rfl fun _ => h
theorem there_map {α β : Type} {x : Try α} (f : α → β) (h : There x) : There (f <$> x) := by
  rw [← bind_pure_comp]; exact there_bind h fun _ => rfl
variable (R : Rich)
include R
theorem tape (key z v a j) : RichTape (stream key z v a j) := by cases z <;> exact (R ..).1
theorem pair (key z v a j n) : (pairOf key z v a j n).isSome := map_some (map_some (manyP (tape R ..) ..))
theorem long (key z a j) : (longOf key z a j).isSome := map_some (map_some (manyQ (tape R ..) ..))
theorem token (key x a j) : (tokenOf key x a j).isSome := map_some (map_some (manyP (tape R ..) ..))
theorem cover (kid x a κ k) : (coverOf kid x a κ k).isSome :=
  map_some (map_some (manyQ (show RichTape (G kid x a _ _) from (R [] ..).2) ..))
theorem shares (p layer j z v O s n) : (share p layer j z v O s n).isSome := sum_some fun _ => map_some (pair R ..)
theorem rounds (p layer j x O w) : (roundShare p layer j x O w).isSome := sum_some fun _ => map_some (map_some (manyP (tape R ..) ..))
theorem keyed (p layer j kid S) : (keyShare p layer j kid S).isSome :=
  bind_some' (shares R ..) fun _ => bind_some' (shares R ..) fun _ => bind_some' (sum_some fun _ => map_some (long R ..)) fun _ => rfl
theorem rows' (sh layer O z v l x) : (row sh layer O z v l x).isSome := map_some (sum_some fun _ => pair R ..)
theorem hides (sh layer O z) : (hidden sh layer O z).isSome := sum_some fun _ => long R ..
theorem pad (sh layer x v n O) : (makerPad sh layer x v n O).isSome := sum_some fun _ => map_some (map_some (manyQ (R ..).1 ..))
theorem maker (sh layer O m fresh y κ) : (makerBytes sh layer O m fresh y κ).isSome := by
  refine bind_some' (pad R ..) fun _ => ite_some (bind_some' (pad R ..) fun _ => ?_) rfl
  dsimp only
  split
  · exact bind_some' (hides R ..) fun _ => bind_some' (cover R ..) fun _ => rfl
  · rfl
theorem attempt (sh layer O m fresh y) : (attemptBytes sh layer O m fresh y).isSome := by
  refine bind_some' (sum_some fun _ => token R ..) fun _ => ?_
  dsimp only
  split_ifs <;> repeat first | rfl | refine bind_some' (by first | exact maker R .. | exact rows' R .. | rfl) fun _ => ?_
theorem bundle (sh layer O m b) : (bundleBytes sh layer O m b).isSome := by
  unfold bundleBytes
  dsimp only
  split_ifs <;> repeat first | rfl | refine bind_some' (by first | exact rows' R .. | rfl) fun _ => ?_
theorem hand (sh layer m fresh) : (handOff sh layer m fresh).isSome :=
  bind_some' (mapM_some fun _ _ => attempt R ..) fun _ => bind_some' (mapM_some fun _ _ => bundle R ..) fun _ => rfl
theorem enrols (sh layer S) : (enrolment sh layer S).isSome := by
  unfold enrolment
  dsimp only
  split_ifs <;> repeat first
    | rfl
    | refine bind_some' (by first | exact rows' R .. | exact hides R .. | rfl) fun _ => ?_
theorem pick (g μ κ d i w) : (pickAt g μ κ d i w).isSome := map_some (shift R ..)

/-! ## A signer -/
theorem pads (s) (o : Opened) (d kind i l n) : (o.pads s d kind i l n).isSome :=
  sum_some fun _ => map_some (bind_some' (map_some (manyP (R ..).1 ..)) fun _ => bind_some' (map_some (manyQ (R ..).1 ..)) fun _ => rfl)
theorem sends (s) (o : Opened) (d kind i l x) : (o.sent s d kind i l x).isSome := map_some (pads R ..)
theorem onList (s o kind i told) : There (Memory.onList s o kind i told) := by
  have d {α β : Type} {x : Option α} {f : α → Try β} (h : x.isSome) (k : ∀ a, There (f a)) : There (Frazil.drawn x >>= f) := there_bind (there_drawn h) k
  have m {α β : Type} {e} {x : Option α} {f : α → Try β} (k : ∀ a, There (f a)) : There (Frazil.must e x >>= f) := there_bind rfl k
  refine m fun x => ?_
  split
  · exact there_need _ _ (there_map _ (there_need _ _ (there_need _ _ rfl)))
  · exact m fun _ => there_need _ _ (d (pick R ..) fun _ => m fun _ => d (keyed R ..) fun _ => d (rounds R ..) fun _ => d (shares R ..) fun _ =>
      d (sends R ..) fun _ => rfl)
  · exact m fun _ => m fun _ => there_need _ _ (d (keyed R ..) fun _ => d (rounds R ..) fun _ => d (shares R ..) fun _ => d (shares R ..) fun _ =>
      d (sends R ..) fun _ => rfl)
  · exact m fun _ => there_need _ _ (d (shares R ..) fun _ => d (shares R ..) fun _ => d (sum_some fun _ => map_some (token R ..)) fun _ =>
      d (sends R ..) fun _ => rfl)
  · exact there_map _ (m fun _ => there_need _ _ (d (sum_some fun _ => long R ..) fun _ => d (pads R ..) fun _ => d (keyed R ..) fun _ => rfl))
  · exact there_map _ (there_need _ _ (there_need _ _ rfl))
  · exact there_need _ _ rfl
omit R in
theorem named (m : Memory) (A b c) : There (m.named A b c) := by
  unfold Memory.named
  refine there_foldlM (fun l i => ?_) ..
  exact there_bind rfl fun _ => there_need _ _ (there_need _ _ rfl)
theorem start (s) (m : Memory) (A b) : There (m.start s A b) :=
  there_need _ _ (there_bind rfl fun _ => there_need _ _ (there_bind (named ..)
    fun _ => there_bind rfl fun _ => there_bind rfl fun _ => there_bind (there_drawn (keyed R ..)) fun _ => there_bind (there_drawn (sends R ..)) fun _ => rfl))
theorem entry' (s) (m : Memory) (A b) : (m.entry s A b).isSome := by
  unfold Memory.entry
  refine ite_some (map_some (start R ..)) (ite_some rfl (ite_some rfl ?_))
  split
  · rfl
  · exact map_some (there_need _ _ (onList R ..))
theorem entries' (s) : ∀ n x b, (entries s n x b).isSome
  | _, _, [] => by cases ‹ℕ› <;> rfl
  | 0, _, _ :: _ => rfl
  | n + 1, x, a :: b => by
    rw [entries]
    · refine bind_some (entry' R ..) fun y _ => ?_
      split
      · rfl
      · exact entries' s ..
    · nofun
theorem sign (s) (m : Memory) (A b) : (m.sign s A b).isSome := map_some (entries' R ..)

/-! ## The coordinator -/
omit R in
theorem read_same (g) (b : Board) (f answers) : let r := (b.read g f answers).2.live; Alike f r ∧ r.picks = f.picks ∧ r.answered = f.answered := by
  have one : ∀ (x : Board.Read) kind i last r, b.readEntry g answers x kind i last = .ok r →
      Alike x.live r.live ∧ r.live.picks = x.live.picks ∧ r.live.answered = x.live.answered := fun x kind i last r e => by
    rw [readEntry_eq] at e
    split at e
    · cases e
    unfold noted at e
    dsimp only at e
    split at e
    · cases e; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    split at e <;> try (cases e; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)
    split at e <;> cases e
    split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  unfold Board.read
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  refine List.foldlRecOn (motive := fun x : Option seed_engine.Abort × Board.Read => Alike f x.2.live ∧ x.2.live.picks = f.picks ∧ x.2.live.answered = f.answered)
    _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ fun x h e _ => ?_
  split
  · exact h
  split
  · obtain ⟨⟨a, b, c, d, e⟩, u, v⟩ := one _ _ _ _ _ ‹_›
    obtain ⟨⟨a', b', c', d', e'⟩, u', v'⟩ := h
    exact ⟨⟨a.trans a', b.trans b', c.trans c', d.trans d', e.trans e'⟩, u.trans u', v.trans v'⟩
  · exact h
theorem round (g : key.Record) (b : Board) (answers) (h : FitBoard g.profile b) : (b.round g answers).isSome := by
  unfold Board.round
  split
  swap
  · rfl
  rename_i f i μ e _
  have o := h.out e
  have ord := (h.run f e).1.order
  obtain ⟨⟨a1, -, a3, -⟩, s1, s2⟩ := read_same g b f answers
  dsimp only
  generalize b.read g f answers = r at a1 a3 s1 s2
  have kept : ∀ n (hn : n < r.2.live.positions.length), (b.kept r.2.live.positions[n].1).isSome := fun n hn => by
    have m : r.2.live.positions[n] ∈ f.positions := a3 ▸ List.getElem_mem hn
    obtain ⟨s, hs, u, v⟩ := o.batch (mem_items m).1
    obtain ⟨t, ht⟩ : ∃ t, b.batchOf r.2.live.positions[n].1 = some t := by
      unfold Board.batchOf
      exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨s, hs, by simpa using u⟩)
    obtain rfl := same_batch h.batches.1 (List.mem_of_find?_eq_some ht) hs (by rw [u]; simpa using List.find?_some ht)
    rw [(o.kinds.2 _ m).1, ← (h.batches.2 t hs).2.2.2.1] at v
    simp [Board.kept, ht, v]
  split
  · rfl
  unfold Board.next
  split
  · rename_i κ c
    have z : 0 < r.2.live.answered := by simpa using (of_decide_eq_true (Option.filter_eq_some_iff.1 c).2).1
    have l1 : r.2.live.answered - 1 < r.2.live.positions.length := by rw [a3]; omega
    have l2 : r.2.live.answered - 1 < r.2.live.picks.length := by rw [s1]; omega
    obtain ⟨x, hx⟩ := o.pool
    refine map_some ?_
    unfold Board.signatureOf
    simp only [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, a1, show b.pools[f.pool]? = some x from hx, Option.bind_eq_bind, Option.bind_some]
    exact bind_some (sum_some fun _ => cover R ..) fun _ _ => bind_some (kept _ l1) fun _ _ => rfl
  · refine bind_some' (mapM_some fun n hn => ?_) fun _ => rfl
    have lt : n < r.2.live.positions.length := by have := List.mem_range'_1.1 hn; omega
    rw [List.getElem?_eq_getElem lt]
    exact bind_some rfl fun _ e => bind_some (Option.some.inj e ▸ kept n lt) fun _ _ => pick R ..
end Wet

theorem ends_holds : Joined.Ends := fun R => ⟨fun _ _ => ⟨fun _ => Wet.enrols R .., fun _ _ => Wet.hand R ..⟩, Wet.sign R, Wet.round R⟩

end Refine.OutsideTables.Proof
