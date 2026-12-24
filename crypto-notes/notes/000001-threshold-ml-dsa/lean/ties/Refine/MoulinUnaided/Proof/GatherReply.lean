import Refine.MoulinUnaided.Proof.GatherPure
/-! # The coordinator's reply, on the side of the specification -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

theorem filter_succ : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ m,
    l.filter (· < m + 1) = l.filter (· < m) ++ if m ∈ l then [m] else []
  | [], _, _ => by simp
  | a :: l, h, m => by
    have ih := filter_succ (List.pairwise_cons.1 h).2 m
    have lt := (List.pairwise_cons.1 h).1
    rcases lt_trichotomy a m with c | rfl | c
    · simp [List.filter_cons, c, c.le, Nat.lt_succ_iff, c.ne'] at ih ⊢; exact ih
    · have e1 : l.filter (· < a + 1) = [] := List.filter_eq_nil_iff.2 fun b hb => by have := lt b hb; simp; omega
      have e2 : l.filter (· < a) = [] := List.filter_eq_nil_iff.2 fun b hb => by have := lt b hb; simp; omega
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp), e1, e2]; simp
    · have : m ∉ l := fun hm => by have := lt m hm; omega
      rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega), ih]
      simp [this, c.ne]
theorem idxOf_sorted : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {m}, m ∈ l → l.idxOf m = (l.filter (· < m)).length
  | a :: l, h, m, hm => by
    have lt := (List.pairwise_cons.1 h).1
    by_cases e : a = m
    · subst e
      have e2 : l.filter (· < a) = [] := List.filter_eq_nil_iff.2 fun b hb => by have := lt b hb; simp; omega
      simp [List.filter_cons, e2]
    · have hm' : m ∈ l := by simpa [Ne.symm e] using hm
      rw [List.idxOf_cons_ne _ e, idxOf_sorted (List.pairwise_cons.1 h).2 hm', List.filter_cons_of_pos (by simpa using lt m hm')]
      rfl
theorem mem_range_iff {l : List ℕ} {a b : ℕ} (h : l = List.range' a (b - a)) (hab : a ≤ b) {x} : x ∈ l ↔ a ≤ x ∧ x < b := by
  rw [h, List.mem_range'_1]; omega
theorem places_sorted (ps : Parties) (s : Side) : (ps.places s).Pairwise (· < ·) := by
  cases s <;> simp [Parties.places, List.pairwise_lt_range, List.pairwise_lt_range']
theorem others_sorted (ps : Parties) (s : Side) (j) : (ps.others s j).Pairwise (· < ·) :=
  (places_sorted ps s).sublist List.erase_sublist
theorem filter_none {l : List ℕ} {a} (h : ∀ x ∈ l, a ≤ x) : l.filter (· < a) = [] :=
  List.filter_eq_nil_iff.2 fun b hb => by simpa using h b hb
theorem filter_all {l : List ℕ} {a} (h : ∀ x ∈ l, x < a) : l.filter (· < a) = l :=
  List.filter_eq_self.2 fun b hb => by simpa using h b hb
theorem flatMap_le {α : Type} {l : List α} {F : α → Bytes} {B} (h : ∀ a ∈ l, (F a).length ≤ B) :
    (l.flatMap F).length ≤ l.length * B := by
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun a => (F a).length) B (by simpa using h)
theorem fits_join {a b : List Form} {x y} (hx : Fits a x) (hy : Fits b y) : Fits (a ++ b) (x ++ y) :=
  fits_append.2 (by rw [← hx.1]; simpa using ⟨hx, hy⟩)
theorem fits_flatMap {α : Type} {F : α → List Form} {Y : α → Bytes} :
    ∀ {l : List α}, (∀ a ∈ l, Fits (F a) (Y a)) → Fits (l.flatMap F) (l.flatMap Y)
  | [], _ => ⟨rfl, .nil⟩
  | a :: l, h => fits_join (h a (by simp)) (fits_flatMap fun b hb => h b (by simp [hb]))
theorem take_zipIdx_succ {α : Type} {l : List α} {i} (hi : i < l.length) :
    l.zipIdx.take (i + 1) = l.zipIdx.take i ++ [(l[i], i)] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
theorem findSome_first {α β : Type} {l : List α} {f : α → Option β} {k b} (hk : k < l.length)
    (h : ∀ m (hm : m < l.length), m < k → f l[m] = none) (hb : f l[k] = some b) : l.findSome? f = some b := by
  refine List.findSome?_eq_some_iff.2 ⟨l.take k, l[k], l.drop (k + 1), by simp, hb, fun x hx => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take]
  exact h m _ (by simp at hm; omega)

/-- The bytes of place k's message in a field that go to all, and those that go to each receiver. -/
def Field.listed (f : Field) (ps : Parties) (k : ℕ) : ℕ := if f.Lists then len (f.entryOf ps k) else 0
def Field.each (f : Field) (ps : Parties) (k : ℕ) : ℕ := match f.route with
  | .echo _ => 32 | .handed => len (f.entryOf ps k) | _ => 0
theorem Field.Fine.sizes {f : Field} {ps} (hf : f.Fine ps) (k) : f.listed ps k ≤ 2 ^ 42 ∧ f.each ps k ≤ 2 ^ 42 := by
  have := (hf.entrySize k).2
  unfold Field.listed Field.each
  constructor <;> split <;> omega
theorem sent_len {f : Field} {ps k} (hs : ¬ f.Sums) (hk : k ∈ ps.places f.src) :
    len (f.sent ps k) = f.listed ps k + f.each ps k * (ps.others f.dst k).length := by
  unfold Field.sent Field.listed Field.each Field.Lists
  unfold Field.Sums at hs
  rw [if_pos hk]
  cases e : f.route <;> simp_all [mul_comm]

namespace Gather
variable {g : Gather} {handed : List (List Fp)}
/-- The part of place k's message in field i that goes to place j. -/
def part (g : Gather) (i : ℕ) (f : Field) (j k : ℕ) : Bytes :=
  ((g.piece i k).drop (f.listed g.parties k + f.each g.parties k * (g.parties.others f.dst k).idxOf j)).take (f.each g.parties k)
theorem common_eq {i} {f : Field} (hs : ¬ f.Sums) :
    g.common handed i f = (g.parties.places f.src).flatMap fun k => (g.piece i k).take (f.listed g.parties k) := by
  unfold common Field.listed Field.Lists
  unfold Field.Sums at hs
  cases e : f.route <;> simp_all
theorem own_eq {i j} {f : Field} (hs : ¬ f.Sums) : g.own handed j i f =
    if j ∈ g.parties.places f.dst then (g.parties.others f.src j).flatMap (g.part i f j) else [] := by
  unfold own part Field.listed Field.each Field.Lists
  unfold Field.Sums at hs
  cases e : f.route <;> simp_all
/-- All have sent, and each message has its form. -/
structure Whole (g : Gather) : Prop where
  fine : g.parties.Fine
  fields : ∀ f ∈ g.fields, f.Fine g.parties
  came : ∀ j y, g.came j = some y → Fits (g.fields.flatMap (·.sent g.parties j)) y
  all : g.owing = []
theorem Whole.fits (h : g.Whole) {i k} (hi : i < g.fields.length) (hk : k ∈ g.parties.places g.fields[i].src) :
    Fits (g.fields[i].sent g.parties k) (g.piece i k) := by
  have : g.came k ≠ none := fun e => by
    have : k ∈ g.owing := List.mem_filter.2 ⟨sender_of (List.getElem_mem hi) hk, by simpa⟩
    simp [h.all] at this
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 this
  exact piece_fits hy (h.came k y hy) hi
theorem Whole.common_fits (h : g.Whole) (hh : ∀ f ∈ g.fields, ∀ opened held, f.route = .products opened held →
    handed.map List.length = opened :: held) {i} (hi : i < g.fields.length) :
    Fits (g.fields[i].common g.parties) (g.common handed i g.fields[i]) := by
  have fits := fun k => h.fits (k := k) hi
  have fine := h.fields _ (List.getElem_mem hi)
  have hand := hh _ (List.getElem_mem hi)
  generalize g.fields[i] = f at *
  unfold Field.common common
  cases e : f.route with
  | listed =>
    refine fits_flatMap fun k hk => ?_
    have := fits k hk
    simp only [Field.sent, if_pos hk, e] at this
    rwa [← this.1, List.take_length]
  | echo t =>
    refine fits_flatMap fun k hk => ?_
    have := fits k hk
    simp only [Field.sent, if_pos hk, e] at this
    exact (fits_append.1 this).1
  | handed => exact ⟨rfl, .nil⟩
  | summed =>
    have : f.entry.map (·.summed (g.parties.places f.src).length) =
        f.entry.zipIdx.flatMap fun x => [x.1.summed (g.parties.places f.src).length] := by
      rw [← List.map_eq_flatMap]
      conv_lhs => rw [← List.zipIdx_map_fst 0 f.entry, List.map_map]
      rfl
    dsimp only
    rw [this]
    refine fits_flatMap fun ⟨v, k⟩ hv => fits_one.2 ?_
    have sane : v.Sane := fine.2.2.1 v (List.mem_append_left _ (List.fst_mem_of_mem_zipIdx hv))
    have back := unpack_pack (l := g.sum i f k v) fun _ => sum_lt sane
    rw [sum_length] at back
    have read : (v.summed (g.parties.places f.src).length).read (pack (v.summed (g.parties.places f.src).length).bits (g.sum i f k v)) =
        g.sum i f k v := back
    exact ⟨by rw [read], by rw [read]; exact fun _ => sum_mod⟩
  | products opened held =>
    have := hand opened held e
    have l0 : (handed.getD 0 []).length = opened := by cases handed <;> simp_all
    exact l0 ▸ fits_pack _
theorem Whole.own_le (h : g.Whole) (hh : ∀ f ∈ g.fields, ∀ opened held, f.route = .products opened held →
    handed.map List.length = opened :: held) {f} (hf : f ∈ g.fields) (i j) : (g.own handed j i f).length ≤ 2 ^ 50 := by
  have fine := h.fields f hf
  by_cases hs : f.Sums
  · unfold own
    unfold Field.Sums at hs
    cases e : f.route with
    | products opened held =>
      dsimp only
      split
      · rename_i lt
        have mem : (handed.getD (j + 1) []).length ∈ opened :: held := by
          rw [← hh f hf opened held e, List.getD_eq_getElem _ _ lt]; exact List.mem_map_of_mem (List.getElem_mem lt)
        have := (fine.2.2.2.2 opened held e).2.2.1 _ mem
        rw [packMod, length_pack, List.length_map, bitsOf_P]; omega
      · simp
    | _ => simp_all
  · rw [own_eq hs]
    split
    · refine (flatMap_le (B := 2 ^ 42) fun k _ => (List.length_take_le ..).trans (fine.sizes k).2).trans ?_
      have := others_le h.fine f.src j; omega
    · simp
end Gather
end Refine.MoulinUnaided.Wire
