import Refine.Yedoma.Proof.Picked.Kept
import Refine.Yedoma.Proof.Layout.Costs
/-! # The places of nonces -/
namespace Refine.Yedoma.Picked
open Classical
open Pure (partsOf keysOf keysOf_facts)
variable {y : Replies} {lots : List Lot} {P : ℕ → Prop} {sizes : List ℕ} {z : List (List ℕ) × List ℕ} {x : ℕ × ℕ}

/-- The line at place t of part a of lot g. -/
def cell (lots : List Lot) (rows : List (List ℕ)) (c : ℕ × ℕ) (t : ℕ) : ℕ := (rows[c.1]!)[c.2 * lots[c.1]!.size + t]!
theorem step_cell (h : RowLists P sizes z.1) (hn : lots[x.1]!.size ≤ z.2.length) (hx : (x.2 + 1) * lots[x.1]!.size ≤ sizes[x.1]!) {c : ℕ × ℕ} {t}
    (ht : t < lots[c.1]!.size) : cell lots (handStep lots z x).1 c t = if c = x then z.2[t]! else cell lots z.1 c t := by
  obtain ⟨g, a⟩ := c
  obtain ⟨g', a'⟩ := x
  simp only [cell, handStep] at *
  by_cases e : g' = g
  · subst e
    have hg : g' < z.1.length := by
      by_contra c
      have : sizes[g']! = 0 := by rw [← h.1]; simp [List.getElem?_eq_none (not_lt.1 c)]
      rw [this, Nat.add_mul] at hx; omega
    have hl := h.length (List.getElem?_eq_getElem hg)
    rw [modify_at _ hg, getElem!_pos z.1 g' hg]
    generalize z.1[g'] = row at *
    generalize lots[g']!.size = n at *
    rw [hl, Nat.add_mul] at hx
    simp only [List.getElem!_eq_getElem?_getD, Prod.mk.injEq, true_and]
    rcases Nat.lt_trichotomy a a' with c | c | c
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [if_neg c.ne, List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
    · subst c
      rw [if_pos rfl, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp), List.length_take,
        Nat.min_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_take_of_lt ht]
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [if_neg c.ne', List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 2
      simp only [List.length_append, List.length_take, Nat.add_mul]; omega
  · rw [if_neg (by simp [Ne.symm e])]
    simp [e]
theorem hand_cell {k : List (ℕ × ℕ)} (h : RowLists (fun _ => True) sizes z.1) (hn : placesOf lots k ≤ z.2.length)
    (hx : ∀ x ∈ k, (x.2 + 1) * lots[x.1]!.size ≤ sizes[x.1]!) (nd : k.Nodup) {c : ℕ × ℕ} {t} (ht : t < lots[c.1]!.size) :
    (c ∉ k → cell lots (k.foldl (handStep lots) z).1 c t = cell lots z.1 c t) ∧
      ∀ i, k[i]? = some c → cell lots (k.foldl (handStep lots) z).1 c t = z.2[placesOf lots (k.take i) + t]! := by
  induction k generalizing z with
  | nil => simp
  | cons x k ih =>
    simp only [placesOf, List.map_cons, List.sum_cons] at hn
    have s := step_cell h (by omega) (hx x (by simp)) ht
    obtain ⟨i1, i2⟩ := ih (z := handStep lots z x) (handStep_rows h (fun _ _ => trivial) (by omega) (hx x (by simp)))
      (by simp only [handStep, List.length_drop, placesOf]; omega) (fun z m => hx z (by simp [m])) (List.nodup_cons.1 nd).2
    refine ⟨fun m => ?_, fun i e => ?_⟩
    · simp only [List.mem_cons, not_or] at m
      rw [List.foldl_cons, i1 m.2, s, if_neg m.1]
    · cases i with
      | zero =>
        cases e
        rw [List.foldl_cons, i1 (List.nodup_cons.1 nd).1, s, if_pos rfl]; simp [placesOf]
      | succ i =>
        rw [List.foldl_cons, i2 i e]
        simp [handStep, placesOf, Nat.add_assoc]
theorem hand_count {k : List (ℕ × ℕ)} (v : ℕ) :
    ((k.foldl (handStep lots) z).1.map (·.count v)).sum ≤ (z.1.map (·.count v)).sum + z.2.count v := by
  induction k generalizing z with
  | nil => simp
  | cons x k ih =>
    refine ih.trans ?_
    have h1 := count_modify (·.count v) (L := z.1) (g := x.1) (n := (z.2.take lots[x.1]!.size).count v)
      (t := fun row => row.take (x.2 * lots[x.1]!.size) ++ z.2.take lots[x.1]!.size ++ row.drop ((x.2 + 1) * lots[x.1]!.size)) fun row => by
        have a := congrArg (List.count v) (List.take_append_drop (x.2 * lots[x.1]!.size) row)
        have b := (List.drop_sublist_drop_left row (Nat.mul_le_mul_right lots[x.1]!.size (Nat.le_add_right x.2 1))).count_le v
        simp only [List.count_append] at *; omega
    have h2 := congrArg (List.count v) (List.take_append_drop lots[x.1]!.size z.2)
    simp only [handStep, List.count_append] at *; omega

theorem parts_nodup (o : Order) : ((lots.zipIdx.flatMap (partsOf o)).map (·.2)).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · unfold partsOf; split
    · simp
    · rw [List.map_map]; exact List.Nodup.map (fun a b e => by simpa using e) List.nodup_range
  · have : lots.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
      rw [← List.pairwise_map (f := Prod.snd) (R := (· ≠ ·)), List.zipIdx_map_snd]; exact List.nodup_range' ..
    refine this.imp fun {a b} h c m m' => h ?_
    have key : ∀ d : Lot × ℕ, c ∈ (partsOf o d).map (·.2) → c.1 = d.2 := fun d m => by
      unfold partsOf at m; split at m
      · simp at m
      · simp at m; obtain ⟨_, -, rfl⟩ := m; rfl
    rw [← key a m, key b m']
theorem pools_apart (p : Profile) (o : Order) : let K := (noncePools p o lots).2
    (∀ k ∈ K, k.Nodup) ∧ ∀ i < K.length, ∀ j < K.length, ∀ c ∈ K[i]!, c ∈ K[j]! → i = j := by
  have nd := parts_nodup (lots := lots) o
  rw [noncePools_eq]
  dsimp only
  generalize lots.zipIdx.flatMap (partsOf o) = all at *
  refine ⟨fun k m => ?_, fun i hi j hj c m m' => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 m
    exact nd.sublist (List.filter_sublist.map _)
  · rw [get_pos hi, List.getElem_map] at m
    rw [get_pos hj, List.getElem_map] at m'
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    obtain ⟨b, mb, e⟩ := List.mem_map.1 m'
    have := List.inj_on_of_nodup_map nd (List.mem_filter.1 mb).1 (List.mem_filter.1 ma).1 e
    subst this
    exact (keysOf_facts all).1.getElem_inj_iff.1 ((of_decide_eq_true (List.mem_filter.1 ma).2).symm.trans (of_decide_eq_true (List.mem_filter.1 mb).2))

variable {p : Profile} {s : Slot}
theorem step_rows (h : s.Formed p) (hP : ∀ k, Shown y s.top k → P k) {x} (hx : x ∈ s.pools.zipIdx) {a b} (ha : RowLists P (s.lots.map roomOf) a)
    (e : placesStep s y a x = some b) : RowLists P (s.lots.map roomOf) b := by
  obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases e2
  have hi := List.snd_lt_of_mem_zipIdx hx
  exact hand_rows ha (fun k m => hP k ((kept_eq e1).2 k m)) (kept_shape h.pools.1 (by rw [← h.pools.2.1]; simpa using hi) e1).1.ge
    fun z m => h.part (List.fst_mem_of_mem_zipIdx hx) m
theorem places_fresh (h : s.Formed p) (ha : s.nonces.Apart) {out} (e : s.places y = some out) : y.Fresh s.top out.flatten := by
  rw [places_eq] at e
  have lt : ∀ x ∈ s.pools.zipIdx, x.2 < s.nonces.pools.length := fun x m => by
    rw [← h.pools.2.1]; simpa using List.snd_lt_of_mem_zipIdx m
  refine fresh_of (fun k hk => ?_) fun k m => ?_
  · have := fold_count (fun rows : List (List ℕ) => (rows.map (·.count k)).sum) (fun x => Owns s.nonces k x.2) e fun x m a b e => by
      obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      exact (hand_count k).trans (Nat.add_le_add_left (kept_count h.pools.1 ha (lt x m) e1 hk) _)
    have h2 := owners_le h.pools.1 ha (L := s.pools.zipIdx) (·.2) (by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..) lt k
    have h0 : ((s.lots.map fun x => List.replicate (roomOf x) noLane).map (·.count k)).sum = 0 := by
      simp [List.count_replicate, hk.symm, Function.comp_def]
    rw [List.count_flatten]
    exact this.trans (by rw [h0, Nat.zero_add]; exact h2)
  · obtain ⟨row, m1, m2⟩ := List.mem_flatten.1 m
    exact (opt_foldlM_keeps (RowLists (Shown y s.top) _) e (rows_replicate fun c => (c rfl).elim)
      fun _ m _ _ ha e => step_rows h (fun _ => id) m ha e).2 row m1 k m2
theorem places_at (h : s.Formed p) {o} (hp : s.pools = (noncePools p o s.lots).2) {out} (e : s.places y = some out) {k} (hk : k < s.pools.length)
    {i c} (hi : (s.pools[k]!)[i]? = some c) {t} (ht : t < s.lots[c.1]!.size) :
    cell s.lots out c t = (y.good s.nonces s.top k).getD (placesOf s.lots (s.pools[k]!.take i) + t) noLane := by
  rw [places_eq] at e
  obtain ⟨nd, apart⟩ := pools_apart (lots := s.lots) p o
  rw [← hp] at nd apart
  obtain ⟨a, b, e1, e2, e3⟩ := fold_split e (i := k) (by simpa using hk)
  have keep : ∀ {L : List _} {a b}, (∀ x ∈ L, x ∈ s.pools.zipIdx) → L.foldlM (placesStep s y) a = some b →
      RowLists (fun _ => True) (s.lots.map roomOf) a → RowLists (fun _ => True) (s.lots.map roomOf) b := fun hL run h0 =>
    opt_foldlM_keeps _ run h0 fun x m _ _ ha e => step_rows h (fun _ _ => trivial) (hL x m) ha e
  have ra := keep (fun _ => List.mem_of_mem_take) e1 (rows_replicate trivial)
  have rb := step_rows h (fun _ _ => trivial) (List.getElem_mem _) ra e2
  have mk : s.pools[k]! ∈ s.pools := by simp [hk]
  have len : ∀ {j list}, j < s.pools.length → y.kept s.nonces s.top j (placesOf s.lots s.pools[j]!) = some list →
      list.length = placesOf s.lots s.pools[j]! := fun hj e => (kept_shape h.pools.1 (h.pools.2.1 ▸ hj) e).1
  have last : cell s.lots out c t = cell s.lots b c t :=
    (opt_foldlM_keeps (fun z => RowLists (fun _ => True) (s.lots.map roomOf) z ∧ cell s.lots z c t = cell s.lots b c t) e3 ⟨rb, rfl⟩
      fun x m u v hu e => ⟨step_rows h (fun _ _ => trivial) (List.mem_of_mem_drop m) hu.1 e, by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
        have hj' : k + 1 + j < s.pools.length := by simp at hj; omega
        obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
        cases e2
        simp only [List.getElem_drop, List.getElem_zipIdx, zero_add, ← get_pos hj'] at e1 ⊢
        have mj : s.pools[k + 1 + j]! ∈ s.pools := by simp [hj']
        rw [(hand_cell (z := (u, list)) hu.1 (len hj' e1).ge (fun z m => h.part mj m) (nd _ mj) ht).1 fun m' => by
          have := apart k hk _ hj' c (List.mem_of_getElem? hi) m'; omega]
        exact hu.2⟩).2
  obtain ⟨list, e4, e5⟩ := Option.bind_eq_some_iff.1 e2
  cases e5
  simp only [List.getElem_zipIdx, zero_add, ← get_pos hk] at e4 last
  rw [last, (hand_cell (z := (a, list)) ra (len hk e4).ge (fun z m => h.part mk m) (nd _ mk) ht).2 i hi]
  refine kept_at e4 ?_
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have := List.sum_take_succ (s.pools[k]!.map (s.lots[·.1]!.size)) i (by simpa using hi')
  have h2 := (List.take_sublist (i + 1) (s.pools[k]!.map (s.lots[·.1]!.size))).sum_le_sum (by simp)
  simp only [placesOf, List.map_take, List.getElem_map] at *
  omega

end Refine.Yedoma.Picked
