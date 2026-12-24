import Refine.GlazeJoined.Proof.Gates.Defs
/-! # The opened runs of slots are the squares of the sources -/
noncomputable section
namespace Refine.JoinedGates.Prog.Site
open Classical
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

/-- A pair with the count of used slots of its group. -/
abbrev Tagged := (ℕ × ℕ) × ℕ
/-- The squares among such pairs, by number, with this count. -/
def runs (T : List Tagged) : List (ℕ × ℕ) := T.zipIdx.filterMap fun x => if x.1.1.1 = x.1.1.2 then some (x.2, x.1.2) else none
theorem runs_push (T : List Tagged) (x : Tagged) : runs (T ++ [x]) = runs T ++ if x.1.1 = x.1.2 then [(T.length, x.2)] else [] := by
  rw [runs, List.zipIdx_append, List.filterMap_append, runs]
  split_ifs with h <;> simp [h]
theorem mem_runs {T : List Tagged} {y : ℕ × ℕ} : y ∈ runs T ↔ ∃ a, T[y.1]? = some ((a, a), y.2) := by
  simp only [runs, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, u⟩, i⟩, e, h⟩
    split_ifs at h with c
    cases h; cases c
    exact ⟨_, e⟩
  · rintro ⟨a, e⟩
    exact ⟨(_, y.1), e, if_pos rfl⟩
theorem runs_rise (T : List Tagged) : (runs T).Pairwise (·.1 < ·.1) := by
  induction T using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton T x ih =>
    rw [runs_push]
    refine List.pairwise_append.2 ⟨ih, by split_ifs <;> simp, fun a ha b hb => ?_⟩
    obtain ⟨_, e⟩ := mem_runs.1 ha
    split_ifs at hb <;> simp at hb
    exact hb ▸ (List.getElem?_eq_some_iff.1 e).1

variable (r : Request)
def used (κ : Kind) (g : ℕ) : ℕ := min (κ.units r.n r.w * r.A - g * 16384) 16384
def group (κ : Kind) (g : ℕ) : List Tagged := (κ.pairs r.w).map fun p => ((r.first κ g + p.1, r.first κ g + p.2), used r κ g)
def groups (κ : Kind) (n : ℕ) : List Tagged := (List.range n).flatMap (group r κ)
/-- The pairs of the first j kinds. -/
def kinds (j : ℕ) : List Tagged := (Kind.all.take j).flatMap fun κ => groups r κ (r.groups κ)
theorem kinds_pairs : (kinds r 6).map (·.1) = r.pairs := by
  simp only [kinds, groups, group, Request.pairs, List.map_flatMap, List.map_map]; rfl
/-- The places of the runs. -/
def opened : List ℕ := (runs (kinds r 6)).flatMap fun x => List.range' (16384 * (cts r + x.1)) x.2
variable {r}
theorem mem_kinds {x} : x ∈ kinds r 6 ↔ ∃ κ, ∃ g < r.groups κ, ∃ p ∈ κ.pairs r.w, ((r.first κ g + p.1, r.first κ g + p.2), used r κ g) = x := by
  simp only [kinds, groups, group, show Kind.all.take 6 = Kind.all from rfl, List.mem_flatMap, List.mem_map, List.mem_range, Kind.mem_all, true_and]
theorem used_range {κ g} (h : g < r.groups κ) : 0 < used r κ g ∧ used r κ g ≤ 16384 := by
  unfold Request.groups at h; unfold used; omega
theorem run_range {y} (h : y ∈ runs (kinds r 6)) : (∃ j, r.pairs[y.1]? = some (j, j)) ∧ 0 < y.2 ∧ y.2 ≤ 16384 := by
  obtain ⟨a, e⟩ := mem_runs.1 h
  obtain ⟨κ, g, hg, p, -, e'⟩ := mem_kinds.1 (List.mem_of_getElem? e)
  exact ⟨⟨a, by rw [← kinds_pairs, List.getElem?_map, e]; rfl⟩, (Prod.ext_iff.1 e').2 ▸ used_range hg⟩
theorem opened_rises : (opened r).Pairwise (· < ·) :=
  List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_lt_range', (runs_rise _).imp_of_mem fun {a b} ha _ lt x hx y hy => by
    have := (run_range ha).2.2; have := List.mem_range'_1.1 hx; have := List.mem_range'_1.1 hy; omega⟩
theorem slots_rise (m n : ℕ) : ((List.finRange m).product (List.finRange n)).Pairwise fun x y => n * x.1.val + x.2.val < n * y.1.val + y.2.val :=
  List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun h => Nat.add_lt_add_left h _),
    (List.pairwise_lt_finRange m).imp fun {a b} lt x hx y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
      have := Nat.mul_le_mul_left n (show a.val + 1 ≤ b.val from lt)
      have := c.2
      rw [Nat.mul_succ] at *
      dsimp only; omega⟩
theorem shown_rises : (shownAt r).Pairwise (· < ·) :=
  List.pairwise_map.2 (((slots_rise 192 16384).filter _).imp fun h => by simp only [placeOf]; omega)
theorem mem_shown {x} : x ∈ shownSlots r ↔ ∃ k < r.A, ∃ s ∈ signs r.n r.w, x = r.square k s := by
  rw [shownSlots, List.mem_filter, decide_eq_true_eq]
  exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
/-- Each unit of a square holds a source. -/
theorem source_at {n u o : ℕ} {w : Bool} {κ : Kind} (hn : 3 ≤ n) (hu : u < κ.units n w) (ho : (o, o) ∈ κ.pairs w) :
    ∃ s ∈ signs n w, unitOf n s = (κ, u, o) := by
  cases κ <;> simp only [Kind.pairs, Kind.units] at hu ho
  · simp at ho
  · obtain rfl : o = 0 := by simp at ho; omega
    by_cases c : u + 2 < n
    · exact ⟨bit u, by simp; omega, by simp [unitOf, c]⟩
    · exact ⟨index 3, by simp; omega, by simp [unitOf]; omega⟩
  · have : o ≤ 1 := by simp at ho; omega
    refine ⟨bit (n - 2 + o), by simp; omega, ?_⟩
    rw [unitOf, if_neg (by omega)]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  · have : o ≤ 2 := by simp at ho; omega
    exact ⟨index o, by simp; omega, by rw [unitOf, if_pos (by omega)]; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)⟩
  · obtain rfl : o = 0 := by simp at ho; omega
    exact ⟨index (u + 4), by simp; omega, by rw [unitOf, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl⟩
  · obtain rfl : o = 0 := by simp at ho; omega
    obtain rfl : u = 0 := by cases w <;> simp at hu <;> omega
    exact ⟨index 6, by simp; omega, rfl⟩
theorem square_place (h : Fits r) {k s} (hk : k < r.A) (hs : s ∈ signs r.n r.w) : let x := r.place k (source s)
    placeOf r (.inr (r.square k s)) = 16384 * (cts r + r.pairs.idxOf (x.1, x.1)) + x.2 := by
  have l := List.idxOf_lt_length_of_mem (Request.place_pair h.2.1 hk (paired_self hs)).1
  have := h.2.2.2
  show 16384 * (cts r + _ % 192) + (_ % 16384) % 16384 = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_mod]; rfl
theorem opened_eq (h : Fits r) : opened r = shownAt r := by
  refine List.Pairwise.eq_of_mem_iff opened_rises shown_rises fun y => ?_
  have at' {i : ℕ} {x : Tagged} (e : (kinds r 6)[i]? = some x) : r.pairs.idxOf x.1 = i := by
    have e' : r.pairs[i]? = some x.1 := by rw [← kinds_pairs, List.getElem?_map, e]; rfl
    obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 e'
    exact e' ▸ Request.nodup_pairs.idxOf_getElem i lt
  simp only [opened, shownAt, List.mem_flatMap, List.mem_map, mem_shown, mem_runs, List.mem_range'_1]
  constructor
  · rintro ⟨⟨i, u⟩, ⟨a, e⟩, lo, hi⟩
    obtain ⟨κ, g, hg, ⟨o, o'⟩, hp, e'⟩ := mem_kinds.1 (List.mem_of_getElem? e)
    simp only [Prod.mk.injEq] at e' lo hi
    obtain ⟨⟨rfl, e₂⟩, rfl⟩ := e'
    obtain rfl : o' = o := by omega
    obtain ⟨c, rfl⟩ : ∃ c, y = 16384 * (cts r + i) + c := ⟨_, (Nat.add_sub_cancel' lo).symm⟩
    have lt : g * 16384 + c < κ.units r.n r.w * r.A ∧ c < 16384 := by unfold used at hi; omega
    have pos : 0 < κ.units r.n r.w := Nat.pos_of_ne_zero fun z => by rw [z] at lt; omega
    obtain ⟨s, hs, es⟩ := source_at h.2.1 (Nat.mod_lt (g * 16384 + c) pos) hp
    have hk : (g * 16384 + c) / κ.units r.n r.w < r.A := Nat.div_lt_of_lt_mul lt.1
    have p : r.place ((g * 16384 + c) / κ.units r.n r.w) (source s) = (r.first κ g + o', c) := by
      simp only [Request.place, Fresh.unit, es, Nat.div_add_mod']
      rw [show (g * 16384 + c) / 16384 = g by omega, show (g * 16384 + c) % 16384 = c by omega]
    exact ⟨_, ⟨_, hk, s, hs, rfl⟩, by rw [square_place h hk hs, p, at' e]⟩
  · rintro ⟨_, ⟨k, hk, s, hs, rfl⟩, rfl⟩
    have u := (Fresh.Used.unit h.2.1 (x := source s) hs).1
    have m := (paired_self hs).2.2.2.2
    have lt {U v : ℕ} (h : v < U) : (k * U + v) % 16384 < min (U * r.A - (k * U + v) / 16384 * 16384) 16384 := by
      have := Nat.mul_le_mul_left U (show k + 1 ≤ r.A from hk)
      rw [Nat.mul_succ, mul_comm U k] at this; omega
    obtain ⟨i, e⟩ := List.getElem?_of_mem (mem_kinds.2 ⟨_, _, Request.group_lt hk u, _, m, rfl⟩)
    refine ⟨(i, _), ⟨_, e⟩, ?_⟩
    have idx : r.pairs.idxOf ((r.place k (source s)).1, (r.place k (source s)).1) = i := at' e
    rw [square_place h hk hs, idx]
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (lt u) _⟩
end Refine.JoinedGates.Prog.Site
