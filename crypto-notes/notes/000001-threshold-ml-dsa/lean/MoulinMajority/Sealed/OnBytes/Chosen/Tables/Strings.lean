import MoulinMajority.Sealed.OnBytes.Chosen.Game
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # The strings in the labels differ -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Shared.Games Moulin.Proof
variable {G : Setup} {T : Site} {pk : Party G → Bytes}

theorem le_len (n v : ℕ) : (le n v).length = n := by simp [le]
theorem le_one {a b : ℕ} (u : a < 256) (v : b < 256) (e : le 784 a = le 784 b) : a = b := by
  have := congrArg (fun y : Bytes => (y.getD 0 0).val) e
  simp only [le, show List.range 784 = 0 :: (List.range 783).map Nat.succ from List.range_succ_eq_map, List.map_cons, List.getD_cons_zero, Fin.val_ofNat, pow_zero, Nat.div_one] at this
  omega
theorem free_string (hG : G.Ok) (z : Bytes) : ∃ k ∈ List.range 129, ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ z ++ le 784 k := by
  by_contra u
  push Not at u
  choose f hf using fun k : Fin 129 => u k (List.mem_range.2 k.2)
  obtain ⟨a, -, b, -, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := univ) (t := G.members T.home) (f := f)
    ((few_members hG _).trans_lt (by simp)) fun k _ => (mem_sdiff.1 (hf k).1).1
  have := List.append_cancel_left ((hf a).2.symm.trans (e ▸ (hf b).2))
  exact ne (Fin.ext (le_one (by have := a.2; omega) (by have := b.2; omega) this))
theorem piece_at (f : Party G → Bytes) {n : ℕ} : ∀ (l : List (Party G)), (∀ j ∈ l, (f j).length = n) → ∀ (p : ℕ) (hp : p < l.length), ((l.flatMap f).drop (n * p)).take n = f l[p]
  | x :: l, h, 0, _ => by simp [h x (by simp)]
  | x :: l, h, p + 1, hp => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h x (by simp))]
    exact piece_at f l (fun j m => h j (by simp [m])) p (by simpa using hp)
theorem under_key (hG : G.Ok) (dense : (G.members T.home).image G.point = Icc 1 #(G.members T.home)) {q : Party G → Bytes} (h : ∀ j ∈ G.members T.home, (q j).length = 1568) {j}
    (hj : j ∈ G.members T.home) : (T.under q).key j = q j := by
  have m : j ∈ (G.members T.home).sort (· ≤ ·) := (mem_sort _).2 hj
  have lt := List.idxOf_lt_length_of_mem m
  have pts : ((G.members T.home).sort (· ≤ ·)).map G.point = List.range' 1 #(G.members T.home) := by
    refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ List.pairwise_lt_range' ((List.perm_ext_iff_of_nodup ?_ List.nodup_range').2 fun p => ?_)
    · exact List.pairwise_map.2 ((List.Pairwise.and_mem.1 (sortedLT_sort _).pairwise).imp fun x => (hG.2 _).1 ((mem_sort _).1 x.1) ((mem_sort _).1 x.2.1) x.2.2)
    · exact (sort_nodup _ _).map_on fun a u b v => (hG.2 _).1.injOn ((mem_sort _).1 u) ((mem_sort _).1 v)
    · have := dense ▸ mem_image (s := G.members T.home) (f := G.point) (b := p)
      simp only [List.mem_map, mem_sort, List.mem_range'_1, ← this, mem_Icc]; omega
  have := congrArg (·[((G.members T.home).sort (· ≤ ·)).idxOf j]?) pts
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (by simpa using lt), List.getElem_idxOf] at this
  have e : G.point j = ((G.members T.home).sort (· ≤ ·)).idxOf j + 1 := by simpa [Nat.add_comm] using this
  rw [Setting.key, e, Nat.add_sub_cancel, Site.under, ← List.drop_drop, List.drop_left' (by simp [Site.header]), piece_at q _ (fun k u => h k ((mem_sort _).1 u)) _ lt, List.getElem_idxOf]
theorem labelled (hG : G.Ok) (dense : (G.members T.home).image G.point = Icc 1 #(G.members T.home)) (len : ∀ j ∈ G.members T.home \ G.corrupt, (pk j).length = 1568)
    (inj : Set.InjOn pk (G.members T.home \ G.corrupt : Finset _)) : T.Labelled pk := by
  have bad (j) (h : j ∈ G.corrupt) : ∃ k, T.strings pk j = le 784 (G.point j) ++ le 784 k ∧ ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ le 784 (G.point j) ++ le 784 k := by
    obtain ⟨k, m, u⟩ := free_string (T := T) (pk := pk) hG (le 784 (G.point j))
    obtain ⟨k', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨k, m, decide_eq_true u⟩ :
      ((List.range 129).find? fun k => ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ le 784 (G.point j) ++ le 784 k).isSome)
    exact ⟨k', by simp only [Site.strings, if_pos h, e, Option.getD_some], by have := List.find?_some e; exact of_decide_eq_true this⟩
  have good (j) (h : j ∉ G.corrupt) : T.strings pk j = pk j := by rw [Site.strings]; exact if_neg h
  have key {j} := under_key hG dense (q := T.strings pk) (j := j) fun j m => by
    by_cases h : j ∈ G.corrupt
    · obtain ⟨k, e, -⟩ := bad j h; rw [e, List.length_append, le_len, le_len]
    · rw [good j h]; exact len j (mem_sdiff.2 ⟨m, h⟩)
  refine ⟨fun a ha b hb e => ?_, fun j m => (key (mem_sdiff.1 m).1).trans (good j (mem_sdiff.1 m).2)⟩
  rw [key ha, key hb] at e
  by_cases u : a ∈ G.corrupt <;> by_cases v : b ∈ G.corrupt
  · obtain ⟨k, e₁, -⟩ := bad a u; obtain ⟨k', e₂, -⟩ := bad b v
    exact (hG.2 _).1.injOn ha hb (le_one (by have := (hG.1 a).2; omega) (by have := (hG.1 b).2; omega) (List.append_inj (e₁.symm.trans (e.trans e₂)) (by rw [le_len, le_len])).1)
  · obtain ⟨k, e₁, f⟩ := bad a u; exact (f b (mem_sdiff.2 ⟨hb, v⟩) ((good b v).symm.trans (e.symm.trans e₁))).elim
  · obtain ⟨k, e₂, f⟩ := bad b v; exact (f a (mem_sdiff.2 ⟨ha, u⟩) ((good a u).symm.trans (e.trans e₂))).elim
  · exact inj (mem_coe.2 (mem_sdiff.2 ⟨ha, u⟩)) (mem_coe.2 (mem_sdiff.2 ⟨hb, v⟩)) ((good a u).symm.trans (e.trans (good b v)))
theorem labelled_of_takes (hG : G.Ok) (dense : (G.members T.home).image G.point = Icc 1 #(G.members T.home)) {K i y} (h : T.Takes pk K i y) : T.Labelled pk :=
  labelled hG dense (fun j m => h.2.2.2.2.1 j m ▸ h.2.2.1 j (mem_sdiff.1 m).1) fun a u b v e =>
    h.2.2.2.1 (mem_sdiff.1 u).1 (mem_sdiff.1 v).1 ((h.2.2.2.2.1 a u).trans (e.trans (h.2.2.2.2.1 b v).symm))
end MoulinMajority.Sealed.OnBytes.Chosen.Making
