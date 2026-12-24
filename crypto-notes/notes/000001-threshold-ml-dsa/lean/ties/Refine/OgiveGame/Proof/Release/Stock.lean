import Refine.OgiveGame.Proof.Release.Coded
/-! # A list leaves, comes back or frees its later places -/
noncomputable section
namespace Refine.Ogive.Play.Release
open Classical Function Common
open _root_.Ogive (Hash Listed)
open Single
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y}

theorem attempt_id {x y} (h : AttemptIs W i K k x y) : x.id = (nameOf (bits y.pid), y.j) := by
  obtain ⟨P, ⟨-, a, -, e, is⟩, -, j, -⟩ := h
  rw [Attempt.id, ← e, j, Pool.id, is.names.2.2.1]
theorem ids_map {xs ys} (h : List.Forall₂ (AttemptIs W i K k) xs ys) :
    xs.map Attempt.id = ys.map fun y => (nameOf (bits y.pid), y.j) := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, attempt_id a]
theorem find_self {α β : Type} (key : α → β) {l : List α} (h : (l.map key).Nodup) {y} (m : y ∈ l) :
    l.find? (fun a => key a = key y) = some y := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · rw [List.find?_cons_of_neg (by simpa using fun e : key a = key y => h.1 (e ▸ List.mem_map_of_mem m)), ih h.2 m]
theorem forall₂_mem {α β : Type} {r : α → β → Prop} {xs ys} (h : List.Forall₂ r xs ys) {x} (m : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction h with
  | nil => cases m
  | cons a _ ih => rcases List.mem_cons.1 m with rfl | m
                   · exact ⟨_, List.mem_cons_self, a⟩
                   · exact (ih m).imp fun y e => ⟨List.mem_cons_of_mem _ e.1, e.2⟩
/-- Attempts return to the stock on both sides. -/
theorem release_holds (h : Holds W i K k) {xs ys} (r : List.Forall₂ (AttemptIs W i K k) xs ys)
    (apart : (K.free.map Attempt.id ++ xs.map Attempt.id).Nodup) : Holds W i { K with free := K.free ++ xs } (k.release ys) := by
  rw [List.nodup_append, ids_map r] at apart
  refine ⟨h.signer, h.pools, h.seen, h.blocks, fun x m => ?_, h.lists⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨y, e, is⟩ := h.free x m
    refine ⟨y, ?_, is⟩
    have : ys.find? (fun a => (a.pid, a.j) = (y.pid, y.j)) = none := List.find?_eq_none.2 fun a ma c =>
      apart.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem ma) (by
        rw [attempt_id is]; simp only [decide_eq_true_eq, Prod.mk.injEq] at c; rw [c.1, c.2])
    simp only [_root_.Ogive.Keeper.release, this, e]; rfl
  · obtain ⟨y, my, is⟩ := forall₂_mem r m
    refine ⟨y, ?_, is⟩
    have := find_self (fun a : _root_.Ogive.Attempt => (a.pid, a.j)) (List.Nodup.of_map (fun z => (nameOf (bits z.1), z.2))
      (by rw [List.map_map]; exact apart.2.1)) my
    simp only [_root_.Ogive.Keeper.release]
    convert (show (some y <|> k.free (y.pid, y.j)) = some y from rfl) using 2
    convert this
/-- The other lists stay when the entry under d changes. -/
theorem rest_holds (h : Holds W i K k) {rest} (sub : rest ⊆ K.lists) {d} (apart : ∀ l ∈ rest, l.id ≠ nameOf (bits d)) (L) :
    Holds W i { K with lists := rest } (k.setList d L) := by
  show Holds W i _ ⟨k.seen, k.pools, k.blocks, k.free, update k.lists d L⟩
  refine ⟨h.signer, h.pools, by simpa only using h.seen, h.blocks, h.free, fun l m => ?_⟩
  obtain ⟨e, M, P, a, b, c, r⟩ := h.lists l (sub m)
  have ne : e ≠ d := fun q => apart l m (by rw [b, q])
  refine ⟨e, M, P, a, b, ?_, r⟩
  dsimp only
  rw [update_of_ne ne, c]
theorem less_holds (h : Holds W i K k) {rest} (sub : rest ⊆ K.lists) : Holds W i { K with lists := rest } k :=
  ⟨h.signer, h.pools, h.seen, h.blocks, h.free, fun l m => h.lists l (sub m)⟩
theorem snoc_holds {rest l} (h : Holds W i { K with lists := rest } k) (is : ListIs W i K k l) :
    Holds W i { K with lists := rest ++ [l] } k :=
  ⟨h.signer, h.pools, h.seen, h.blocks, h.free, fun y m => (List.mem_append.1 m).elim (h.lists y) fun m => List.mem_singleton.1 m ▸ is⟩
/-- The list that a request names, and the others. -/
theorem taken (t : Tidy K) {id l rest} (e : takeOut K.lists (·.id = id) = some (l, rest)) :
    l ∈ K.lists ∧ rest ⊆ K.lists ∧ (∀ y ∈ rest, y.id ≠ l.id) ∧ K.lists.Perm (l :: rest) := by
  obtain ⟨-, -, -, -, perm⟩ := takeOut_some e
  have := (perm.map (·.id)).nodup_iff.1 t.ids
  rw [List.map_cons, List.nodup_cons] at this
  exact ⟨perm.symm.subset (by simp), fun y m => perm.symm.subset (by simp [m]), fun y m c => this.1 (c ▸ List.mem_map_of_mem m), perm⟩
/-- The places that a list can free lie apart from the stock. -/
theorem apart (t : Tidy K) {l} (m : l ∈ K.lists) {xs : List Attempt} (sub : (xs.map Attempt.id).Sublist l.ids) :
    (K.free.map Attempt.id ++ xs.map Attempt.id).Nodup := by
  refine List.nodup_iff_count_le_one.2 fun x => ?_
  have a := (t.live x).1
  have b := sub.count_le x
  have c : l.ids.count x ≤ (K.lists.flatMap Listing.ids).count x := 
    (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Listing.ids) m)).count_le x
  rw [live_count] at a
  rw [List.count_append]; omega
/-- A step on a list: no list is named, or the step runs on the named list. -/
theorem onList_split {α : Type} (K : Keeper) (b : Bytes) :
    (∀ step : Keeper → Listing → Step (Keeper × α), ∃ w, K.onList b step = (K, .error w)) ∧ (b.length < 16 ∨ takeOut K.lists (·.id = b.take 16) = none) ∨
    16 ≤ b.length ∧ ∃ l rest, takeOut K.lists (·.id = b.take 16) = some (l, rest) ∧ ∀ step : Keeper → Listing → Step (Keeper × α),
      K.onList b step = match step { K with lists := rest } l with
        | .ok (K', y) => (K', .ok y) | .error w => ({ K with lists := rest }, .error w) := by
  by_cases s : b.length < 16
  · exact .inl ⟨fun _ => ⟨_, if_pos s⟩, .inl s⟩
  cases e : takeOut K.lists (·.id = b.take 16) with
  | none => exact .inl ⟨fun _ => ⟨.refused, by rw [Keeper.onList, if_neg s, e]⟩, .inr rfl⟩
  | some x => exact .inr ⟨by omega, x.1, x.2, rfl, fun _ => by rw [Keeper.onList, if_neg s, e]; rfl⟩
end Refine.Ogive.Play.Release
