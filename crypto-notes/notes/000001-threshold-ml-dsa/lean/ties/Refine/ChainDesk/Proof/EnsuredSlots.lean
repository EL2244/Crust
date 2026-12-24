import Refine.ChainDesk.Proof.EnsuredGood
/-! # Shards come from their places, and a slot has one job at a time -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
set_option linter.unusedSectionVars false

variable {P S : Type} [LinearOrder P]

theorem seek_fold {V : Type} (v : V) (l : List Name) (m : List (Name × V)) (h : Rises m) :
    Rises (l.foldl (fun m n => if (look m n).isSome then m else put m n v) m) ∧
    ∀ k, look (l.foldl (fun m n => if (look m n).isSome then m else put m n v) m) k =
      (look m k).or (if k ∈ l then some v else none) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    split_ifs with c
    · refine ⟨(ih m h).1, fun k => ?_⟩
      rw [(ih m h).2]
      by_cases e : k = a
      · subst e; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c; simp [hx]
      · simp [e]
    · refine ⟨(ih _ (h.put ..)).1, fun k => ?_⟩
      rw [(ih _ (h.put ..)).2, look_put]
      by_cases e : k = a
      · subst e; simp [Option.not_isSome_iff_eq_none.1 c]
      · simp [e]

/-- After seek, a wanted piece keeps its slot or gets a new one, and no other piece has a slot. -/
theorem Slots.seek_look {s : Slots P S} (hr : Rises s.shards) (fresh : S) (w : Wanted P) : Rises (s.seek fresh w).shards ∧
    ∀ n, look (s.seek fresh w).shards n = if ∃ x ∈ w, (ofLex x.1).2.IsShard ∧ (ofLex x.1).2.piece = n then
      (look s.shards n).or (some (s.made + 1, some fresh)) else none := by
  unfold Slots.seek
  dsimp only
  generalize hl : List.map (fun x : Name => x.piece) _ = l
  have mem : ∀ n, n ∈ l ↔ ∃ x ∈ w, (ofLex x.1).2.IsShard ∧ (ofLex x.1).2.piece = n := by
    intro n
    rw [← hl]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ⟨⟨x, hx, rfl⟩, h⟩, e⟩; exact ⟨x, hx, h, e⟩
    · rintro ⟨x, hx, h, e⟩; exact ⟨_, ⟨⟨x, hx, rfl⟩, h⟩, e⟩
  have := seek_fold (s.made + 1, some fresh) l _ (hr.filter fun x => decide (x.1 ∈ l))
  refine ⟨this.1, fun n => ?_⟩
  rw [this.2, look_filter (fun y => decide (y ∈ l))]
  by_cases e : n ∈ l
  · rw [if_pos ((mem n).1 e)]; simp [e]
  · rw [if_neg fun z => e ((mem n).2 z)]; simp [e]

theorem Slots.decode_spec {s : Slots P S} (hr : Rises s.shards) (sh : Shelf P) (c : Chain P) :
    Rises (s.decode sh c).1.shards ∧ (s.decode sh c).1.made = s.made ∧ ((s.decode sh c).2.map (·.piece)).Nodup ∧
    (∀ j ∈ (s.decode sh c).2, (j.peer, j.piece, j.bytes) ∈ s.arrived ∧ look s.shards j.piece = some (j.slot, some j.shards) ∧
      look (s.decode sh c).1.shards j.piece = some (j.slot, none) ∧
      ∃ x ∈ sh.committee c j.piece, place x.2 j.peer = some j.k ∧ j.n = x.2.length) ∧
    ∀ n, (∀ j ∈ (s.decode sh c).2, j.piece ≠ n) → look (s.decode sh c).1.shards n = look s.shards n := by
  refine foldl_ind (fun r : Slots P S × List (Shard P S) => Rises r.1.shards ∧ r.1.made = s.made ∧ (r.2.map (·.piece)).Nodup ∧
      (∀ j ∈ r.2, (j.peer, j.piece, j.bytes) ∈ s.arrived ∧ look s.shards j.piece = some (j.slot, some j.shards) ∧
        look r.1.shards j.piece = some (j.slot, none) ∧
        ∃ x ∈ sh.committee c j.piece, place x.2 j.peer = some j.k ∧ j.n = x.2.length) ∧
      ∀ n, (∀ j ∈ r.2, j.piece ≠ n) → look r.1.shards n = look s.shards n)
    (Slots.hand sh c) s.arrived ({ s with arrived := [] }, []) ⟨hr, rfl, by simp, by simp, fun _ _ => rfl⟩ ?_
  rintro r ⟨h1, h0, h2, h3, h4⟩ x hx
  unfold Slots.hand
  split
  · rename_i n k slot v e e'
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have new : ∀ j ∈ r.2, j.piece ≠ x.2.1 := fun j hj c => by
      have := (h3 j hj).2.2.1
      rw [c, e'] at this; cases this
    refine ⟨h1.put .., h0, ?_, fun j hj => ?_, fun m hm => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h2, by simp, fun a ha b hb => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      cases List.mem_singleton.1 hb
      exact new j hj
    · rcases List.mem_append.1 hj with hj | hj
      · refine ⟨(h3 j hj).1, (h3 j hj).2.1, ?_, (h3 j hj).2.2.2⟩
        dsimp only
        rw [look_put, if_neg (new j hj)]; exact (h3 j hj).2.2.1
      · cases List.mem_singleton.1 hj
        exact ⟨hx, (h4 _ new).symm.trans e', by dsimp only; rw [look_put, if_pos rfl], y, hy, hi, rfl⟩
    · dsimp only
      rw [look_put, if_neg (hm _ (List.mem_append_right _ (List.mem_singleton_self _))).symm]
      exact h4 m fun j hj => hm j (List.mem_append_left _ hj)
  · exact ⟨h1, h0, h2, h3, h4⟩
  · exact ⟨h1, h0, h2, h3, h4⟩

theorem Slots.back_rises {s : Slots P S} (hr : Rises s.shards) (n slot x) : Rises (s.back n slot x).shards := by
  unfold Slots.back
  split_ifs
  exacts [hr.put .., hr]

theorem fragments : Fragments := by
  intro P S _ s hr
  refine ⟨fun sh c => ?_, Slots.back_rises hr, fun fresh w => ⟨(Slots.seek_look hr fresh w).1, fun n => ?_⟩⟩
  · have := Slots.decode_spec hr sh c
    exact ⟨this.1, this.2.2.1, this.2.2.2.1⟩
  · rw [(Slots.seek_look hr fresh w).2]
    split_ifs with c
    · simpa using c
    · simpa using c

theorem Slots.Reached.inv {fresh : S} {s : Slots P S} {out} (h : Slots.Reached fresh s out) :
    Rises s.shards ∧ out.Nodup ∧ (∀ y ∈ out, y.2 ≤ s.made) ∧
      ∀ n, ∀ x ∈ look s.shards n, x.1 ≤ s.made ∧ (x.2 = none ↔ (n, x.1) ∈ out) := by
  induction h with
  | first => simp [Rises]
  | arrive _ ih => exact ih
  | close _ ih => exact ih
  | @seek s out w _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have k := Slots.seek_look h1 fresh w
    refine ⟨k.1, h2, fun y hy => Nat.le_succ_of_le (h3 y hy), fun n x hx => ?_⟩
    rw [Option.mem_def, k.2] at hx
    split_ifs at hx
    cases o : look s.shards n with
    | some y =>
      rw [o] at hx; cases hx
      exact ⟨Nat.le_succ_of_le (h4 n _ o).1, (h4 n _ o).2⟩
    | none =>
      rw [o] at hx; cases hx
      exact ⟨le_rfl, ⟨nofun, fun z => absurd (h3 _ z) (Nat.not_succ_le_self _)⟩⟩
  | @decode s out sh c _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨k1, k0, k2, k3, k4⟩ := Slots.decode_spec h1 sh c
    refine ⟨k1, List.nodup_append.2 ⟨h2, ?_, fun a ha b hb e => ?_⟩, fun y hy => ?_, fun n x hx => ?_⟩
    · exact List.Nodup.of_map Prod.fst (by rwa [List.map_map])
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      cases (h4 _ _ (k3 j hj).2.1).2.2 (e ▸ ha)
    · rw [k0]
      rcases List.mem_append.1 hy with hy | hy
      · exact h3 y hy
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        exact (h4 _ _ (k3 j hj).2.1).1
    · rw [k0]
      by_cases q : ∀ j ∈ (s.decode sh c).2, j.piece ≠ n
      · rw [k4 n q] at hx
        refine ⟨(h4 n x hx).1, (h4 n x hx).2.trans ⟨List.mem_append_left _, fun z => ?_⟩⟩
        rcases List.mem_append.1 z with z | z
        · exact z
        · obtain ⟨j, hj, e⟩ := List.mem_map.1 z
          exact absurd (congrArg Prod.fst e) (q j hj)
      · push_neg at q
        obtain ⟨j, hj, rfl⟩ := q
        rw [Option.mem_def, (k3 j hj).2.2.1] at hx
        cases hx
        exact ⟨(h4 _ _ (k3 j hj).2.1).1, fun _ => List.mem_append_right _ (List.mem_map_of_mem hj), fun _ => rfl⟩
  | @back s a b n slot v _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have gone : (n, slot) ∉ a ++ b := (List.nodup_cons.1 (List.nodup_middle.1 h2)).1
    have rest : ∀ y, y ≠ (n, slot) → (y ∈ a ++ (n, slot) :: b ↔ y ∈ a ++ b) := fun y hy => by simp [hy]
    have made : (s.back n slot v).made = s.made := by unfold Slots.back; split_ifs <;> rfl
    refine ⟨Slots.back_rises h1 .., (List.nodup_cons.1 (List.nodup_middle.1 h2)).2, fun y hy => ?_, fun m x hx => ?_⟩
    · rw [made]
      exact h3 y ((rest y fun e => gone (e ▸ hy)).2 hy)
    · rw [made]
      unfold Slots.back at hx
      split_ifs at hx with q
      · dsimp only at hx
        rw [Option.mem_def, look_put] at hx
        split_ifs at hx with e
        · cases hx; subst e
          exact ⟨h3 (m, slot) (by simp), ⟨nofun, fun z => absurd z gone⟩⟩
        · exact ⟨(h4 m x hx).1, (h4 m x hx).2.trans (rest _ fun z => e (congrArg Prod.fst z))⟩
      · refine ⟨(h4 m x hx).1, (h4 m x hx).2.trans (rest _ fun z => q ?_)⟩
        cases z
        exact ⟨x, hx, rfl⟩

theorem alone : Alone := fun _ _ _ _ _ _ h =>
  ⟨h.inv.1, h.inv.2.1, fun x hx => (h.inv.2.2.2 x.1 x.2 (look_of_mem h.inv.1 hx)).2⟩

end Refine.ChainDesk.Spec
