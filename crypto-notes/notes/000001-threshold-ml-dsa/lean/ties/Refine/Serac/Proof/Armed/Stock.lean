import Refine.Serac.Proof.Armed.Pass
/-! # The pass of nonces and of kits -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ i (h : i < r.length), ∃ a, l[i]? = some a ∧ f a = some r[i]
  | [], r, e => by cases e; simp
  | a :: l, r, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, ey, s, es, rfl⟩ := e
    obtain ⟨n, h⟩ := mapM_some es
    refine ⟨by simp [n], fun i hi => ?_⟩
    rcases i with _ | i
    · exact ⟨a, rfl, ey⟩
    · simpa using h i (by simpa using hi)

theorem sum_holds {n : ℕ × ℕ} {all : List Bytes} {y : Both} (h : (Both.zeros n).sum n all = some y) : y.Holds n := by
  obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have each : ∀ x ∈ l, x.Holds n := fun x m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    obtain ⟨a, -, p⟩ := (mapM_some e).2 i hi
    unfold Both.parse at p
    dsimp only at p
    split at p
    · obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 p
      rw [← q]; simp [Both.Holds]
    · cases p
  have zero : (Both.zeros n).Holds n := by simp [Both.Holds, Both.zeros]
  clear e h
  generalize Both.zeros n = z at zero
  induction l generalizing z with
  | nil => exact zero
  | cons x l ih =>
    refine ih (fun y m => each y (List.mem_cons_of_mem _ m)) _ ?_
    have := each x List.mem_cons_self
    simp [Both.Holds, Both.add, zero.1, zero.2, this.1, this.2]

theorem summed_holds {sizes : List (ℕ × ℕ)} {all : List Bytes} {l : List Both} (h : summed sizes all = some l) {i : ℕ} {n : ℕ × ℕ}
    (hi : sizes[i]? = some n) : (l.getD i none').Holds n := by
  unfold summed at h
  split at h
  swap
  · cases h
  obtain ⟨len, each⟩ := mapM_some h
  have lt : i < l.length := by rw [len, List.length_zipIdx]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨a, ea, e⟩ := each i lt
  rw [List.getElem?_zipIdx, hi] at ea
  cases ea
  rw [List.getD_eq_getElem _ _ lt]
  exact sum_holds e

theorem orElse_ok {β : Type} {e} {o : Option β} {x : β} (h : SeedEngine.orElse e o = .ok x) : o = some x := by
  cases o <;> cases h; rfl

theorem deposits_eq {w : coordinator.Work} (hw : w ∈ b.work) {ended answers sums} (d : b.deposits c ended answers = .ok sums)
    (k : c.group.profile.kind = .First) :
    (∀ n g, w.order.task = .Nonces n (some g) → ∀ i < n.val, (sums.getD i none').Holds (256, 0)) ∧
    ∀ n, w.order.task = .Kits n → (sums.getD 0 none').Holds (129, 1) ∧
      ∀ i < n.val, (sums.getD (i + 1) none').Holds (1 + T c.group.profile, 63 + T c.group.profile) := by
  unfold Board.deposits at d
  dsimp only at d
  rw [Option.mem_def.1 hw, Option.filter_some] at d
  by_cases e : decide (ended = true ∧ answers.length = N c.group.profile) = true
  swap
  · rw [if_neg e] at d; cases d
  rw [if_pos e, Option.map_some] at d
  refine ⟨fun n g t i hi => ?_, fun n t => ?_⟩ <;> rw [t] at d <;> dsimp only at d
  · exact summed_holds (orElse_ok d) (by simp [hi])
  · rw [if_pos k] at d
    exact ⟨summed_holds (orElse_ok d) rfl, fun i hi => summed_holds (orElse_ok d) (by simp [hi])⟩

theorem pass_spec (T : Tracked c b) {w : coordinator.Work} (hw : w ∈ b.work) (ended answers sums seen) (d : b.deposits c ended answers = .ok sums)
    (count : seen.length = (named w.order).length) (fresh : Fresh b (bytes w.relay.g.val)) : let b' := b.pass w sums seen
    Tracked c b' ∧ ∀ x ∈ b'.ids ++ b'.kits, x ∈ b.ids ++ b.kits ∨ x.1 = bytes w.relay.g.val := by
  have own := (T.work w hw).2.2
  have shape := deposits_eq hw d
  unfold Board.pass
  dsimp only
  generalize bytes w.relay.g.val = g at fresh ⊢
  have apart : ∀ n (l : List Ident), l.Nodup → (∀ x ∈ l, x.1 ≠ g) → (l ++ (List.range n).reverse.map (g, ·)).Nodup := fun n l h u =>
    List.nodup_append.2 ⟨h, (List.nodup_reverse.2 List.nodup_range).map fun x y e => by simpa using e, fun x m y m' e => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 m'
      exact u x m (by rw [e])⟩
  split
  · exact attempts_spec T hw g seen count fresh _
  · rename_i n pool e
    have ids : ∀ f : ℕ → Both, (b.items ++ (List.range n.val).reverse.map fun i => (⟨(g, i), 0, .free, pool.map (bytes ·.val), f i⟩ : Known)).map (·.id) =
        b.ids ++ (List.range n.val).reverse.map (g, ·) := fun f => by simp [Board.ids]
    refine ⟨⟨⟨?_, T.apart.2⟩, fun a m i hi s => ?_, fun k => ⟨fun h m z => ?_, (T.sums k).pools, (T.sums k).flights⟩, by simp⟩, fun x m => ?_⟩
    · rw [Board.ids, ids]; exact apart _ _ T.apart.1 fun x m => fresh x (by simp [m])
    · obtain ⟨h, mh, z⟩ := T.finds a m i hi s
      exact ⟨h, List.mem_append_left _ mh, z⟩
    · rcases List.mem_append.1 m with m | m
      · exact (T.sums k).nonces h m z
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
        rcases pool with _ | pool
        · exact absurd e (own n k)
        · exact (shape k).1 n pool e i (by simpa using hi)
    · rw [Board.ids, ids] at m
      simp only [List.mem_append, List.mem_map] at m ⊢
      rcases m with (m | ⟨i, -, rfl⟩) | m
      exacts [.inl (.inl m), .inr rfl, .inl (.inr m)]
  · rename_i n e
    have kits : ∀ (s : Both) (f : ℕ → Both), kitsOf (b.pools ++ [⟨g, s, (List.range n.val).reverse.map fun i => (i, f i)⟩]) =
        b.kits ++ (List.range n.val).reverse.map (g, ·) := fun s f => by simp [kitsOf, Board.kits]
    refine ⟨⟨⟨T.apart.1, ?_, T.apart.2.2⟩, T.finds, fun k => ⟨(T.sums k).nonces, fun s m => ?_, (T.sums k).flights⟩, by simp⟩, fun x m => ?_⟩
    · show (kitsOf _).Nodup
      rw [kits]; exact apart _ _ T.apart.2.1 fun x m => fresh x (by simp [m])
    · rcases List.mem_append.1 m with m | m
      · exact (T.sums k).pools s m
      · rw [List.mem_singleton.1 m]
        refine ⟨((shape k).2 n e).1, fun κ m => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
        exact ((shape k).2 n e).2 i (by simpa using hi)
    · rcases List.mem_append.1 m with m | m
      · exact .inl (List.mem_append_left _ m)
      · have m : x ∈ b.kits ++ (List.range n.val).reverse.map (g, ·) := kits _ _ ▸ m
        simp only [List.mem_append, List.mem_map] at m ⊢
        rcases m with m | ⟨i, -, rfl⟩
        exacts [.inl (.inr m), .inr rfl]

end Refine.Serac.Proof.Armed
