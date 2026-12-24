import Refine.Serac.Proof.Coordinator.Lists
import Refine.Serac.Proof.View
/-! # The coordinator's messages -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

@[step] theorem sized_spec (m : Messages) (count len : Usize) :
    coordinator.sized m count len ⦃ r => (r = true ↔ Sizes (strings m.val) count.val len.val) ⦄ := NunatakCores.Proof.Coord.sized_spec m count len
@[step] theorem listed_spec (names : Slice order.Name) (most : Usize) (h : most.val ≤ 1024) : coordinator.listed names most
    ⦃ r => bytes r.val = nameBytes most.val (names.val.map nameId) ∧ r.val.length = 10 * min names.val.length most.val ⦄ := by
  unfold coordinator.listed
  have big := usize_big
  obtain ⟨n, en, hn⟩ : ∃ n : Usize, (if Slice.len names < most then ok (Slice.len names) else ok most) = ok n ∧
      n.val = min names.val.length most.val := by
    split
    · exact ⟨_, rfl, by scalar_tac⟩
    · exact ⟨_, rfl, by scalar_tac⟩
  simp only [en, bind_tc_ok]
  unfold coordinator.listed_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length = 10 * k ∧
    bytes v.val = ((names.val.map nameId).take k).flatMap fun x => x.1.take 8 ++ le 2 x.2) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi' : i.val < names.val.length := by omega
    simp only [coordinator.listed_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have := x.batch.property
    step as ⟨s, hs, hs'⟩
    step as ⟨v1, hv1⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    have l2 := (core.num.U16.to_le_bytes (UScalar.cast .U16 y.index)).property
    step as ⟨v2, hv2⟩
    refine ⟨_, rfl, by simp [hv2, hv1, hs', l2, h1]; omega, ?_⟩
    rw [List.take_add_one, List.flatMap_append, ← h2]
    simp [hv2, hv1, hs, hi', u16_to_le, le_mod2, nameId, ← hx, bytes_take, hx ▸ hy]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [coordinator.listed_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_, by rw [h1, hn]⟩
    rw [h2, hn, nameBytes, List.take_eq_take_iff.2]
    simp [min_comm]
@[step] theorem members_spec (S : U32) : seed_engine.program.members S ⦃ r => nats r.val = listed S.val ∧ ∀ j ∈ r.val, j.val < 32 ⦄ := by
  refine spec_mono (Batch.Proof.members_spec S) fun r h => ⟨h, fun j m => ?_⟩
  have : j.val ∈ listed S.val := h ▸ List.mem_map_of_mem (f := fun x : Usize => x.val) m
  exact List.mem_range.1 (List.mem_of_mem_filter this)
theorem listed_length {p : Profile} {S : ℕ} (h : Chosen p S) : (listed S).length = T p := (Batch.Proof.listed_length S).trans h.1
@[step] theorem head_spec (m : alloc.vec.Vec U8) (kind : U8) (g : Array U8 64#usize) (k : Usize) (h : m.val.length < 2 ^ 31) :
    coordinator.head m kind g k ⦃ r => bytes r.val = bytes m.val ++ head kind.val (bytes g.val, k.val) ∧ r.val.length = m.val.length + 10 ⦄ :=
  NunatakCores.Proof.Coord.head_spec m kind g k h
@[step] theorem heads_spec (m : Messages) (kind : U8) (g : Array U8 64#usize) (k : Usize) (n : ℕ) (h : Shorter m.val n) (hn : n < 2 ^ 30) :
    coordinator.heads m kind g k ⦃ r => strings r.val = (strings m.val).map (· ++ head kind.val (bytes g.val, k.val)) ∧ Shorter r.val (n + 10) ⦄ :=
  NunatakCores.Proof.Coord.heads_spec m kind g k n h hn
@[step] theorem closes_spec (m : Messages) (closing : alloc.vec.Vec (Array U8 64#usize × Usize)) (t : ℕ) (ht : 0 < t)
    (h : strings m.val = List.replicate t []) :
    coordinator.closes m closing (alloc.vec.Vec.new _) ⦃ r closing' told =>
      let l := closing.val.map fun x => (bytes x.1.val, x.2.val)
      strings r.val = List.replicate t ((l.reverse.take 252).flatMap (head 3)) ∧ Shorter r.val 2521 ∧
      closing'.val = closing.val.take (closing.val.length - 252) ∧ told.val = closing.val.reverse.take 252 ⦄ := by
  unfold coordinator.closes coordinator.closes_loop
  set l := closing.val.map fun x => (bytes x.1.val, x.2.val) with hl
  refine loop.spec_decr_nat (fun x : Messages × alloc.vec.Vec (Array U8 64#usize × Usize) × alloc.vec.Vec (Array U8 64#usize × Usize) => x.2.1.val.length)
    (fun x => ∃ j ≤ 252, j ≤ closing.val.length ∧ x.2.1.val = closing.val.take (closing.val.length - j) ∧ x.2.2.val = closing.val.reverse.take j ∧
      strings x.1.val = List.replicate t ((l.reverse.take j).flatMap (head 3)) ∧ ((l.reverse.take j).flatMap (head 3)).length = 10 * j)
    _ _ _ ?_ ⟨0, by simp, by simp, by simp, by simp, by simpa using h, by simp⟩
  rintro ⟨a, c, w⟩ ⟨j, h1, h2, h3, h6, h4, h5⟩
  dsimp only at h3 h4 h6
  have la : a.val.length = t := by simpa [strings] using congrArg List.length h4
  have sh : ∀ x ∈ a.val, x.val.length = 10 * j := fun x hx => by
    have : bytes x.val ∈ strings a.val := List.mem_map_of_mem hx
    rw [h4] at this
    rw [← h5, ← List.eq_of_mem_replicate this, bytes_length]
  simp only [coordinator.closes_loop.body, party.MOST_ENTRIES, party.ENTRY]
  step as ⟨v, hv⟩
  have lv : v.val.length = 10 * j := sh v (hv ▸ List.getElem_mem _)
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  · rename_i lt
    have lt : j < 252 := by scalar_tac
    step as ⟨o, c', ho, hc'⟩
    rcases Nat.eq_or_lt_of_le h2 with e | lt'
    · have : o = none := by simp [ho, h3, e]
      subst this
      simp only [spec_ok]
      refine ⟨?_, fun x hx => by rw [sh x hx]; omega, by simp [hc', h3, e]; omega,
        by rw [h6, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]⟩
      rw [h4, List.take_of_length_le (by simp [hl]; omega), List.take_of_length_le (by simp [hl]; omega)]
    · have hk : closing.val.length - (j + 1) < closing.val.length := by omega
      have tk : closing.val.take (closing.val.length - j) =
          closing.val.take (closing.val.length - (j + 1)) ++ [closing.val[closing.val.length - (j + 1)]] := by
        rw [show closing.val.length - j = closing.val.length - (j + 1) + 1 by omega]; exact (List.take_concat_get' _ _ hk).symm
      have : o = some closing.val[closing.val.length - (j + 1)] := by rw [ho, h3, tk, List.getLast?_concat]
      subst this
      rcases e : closing.val[closing.val.length - (j + 1)] with ⟨g, k⟩
      simp only
      step with heads_spec (n := 10 * j + 1) as ⟨b, hb, _⟩
      · exact fun x hx => by rw [sh x hx]; omega
      have big := usize_big
      have lw : w.val.length ≤ j := by rw [h6]; exact List.length_take_le ..
      step as ⟨w', hw⟩
      have tw : closing.val.reverse.take (j + 1) = closing.val.reverse.take j ++ [(g, k)] := by
        rw [List.take_add_one, List.getElem?_reverse (by omega)]
        simp [show closing.val.length - 1 - j = closing.val.length - (j + 1) by omega, hk, e]
      have tl : l.reverse.take (j + 1) = l.reverse.take j ++ [(bytes g.val, k.val)] := by
        rw [List.take_add_one, List.getElem?_reverse (by simp [hl]; omega)]
        simp [hl, show closing.val.length - 1 - j = closing.val.length - (j + 1) by omega, hk, e]
      refine ⟨⟨j + 1, by omega, by omega, by rw [hc', h3, tk, List.dropLast_concat], by rw [hw, h6, tw], ?_, ?_⟩, by rw [hc', h3]; simp; omega⟩
      · rw [hb, h4, tl]; simp [party.CLOSE]
      · rw [tl, List.flatMap_append, List.length_append, h5]; simp [head_length]; omega
  · rename_i ge
    have e : j = 252 := by scalar_tac
    subst e
    simp only [spec_ok]
    exact ⟨h4, fun x hx => by rw [sh x hx]; omega, h3, h6⟩
@[step] theorem replies_spec (m : Messages) (f : coordinator.Live) (n : ℕ) (h : Shorter m.val n) (hn : n < 2 ^ 30)
    (hc : f.common.val.length ≤ 2 ^ 13) (hp : f.«private».val = [] ∨ Sizes (strings f.«private».val) m.val.length 64) :
    coordinator.replies m f ⦃ r => strings r.val = (strings m.val).mapIdx (fun i x =>
      x ++ head 1 (live f).of.key ++ (live f).common ++ (live f).sums.getD i [] ++ head 2 (live f).of.key) ∧ Shorter r.val (n + 2 ^ 14) ⦄ := by
  unfold coordinator.replies coordinator.replies_loop
  have big := usize_big
  have small (i : ℕ) : ((strings f.«private».val).getD i []).length ≤ 64 := by
    rcases hp with e | ⟨-, e⟩
    · simp [e, strings]
    · by_cases c : i < (strings f.«private».val).length
      · rw [List.getD_eq_getElem _ _ c, e _ (List.getElem_mem c)]
      · rw [List.getD_eq_default _ _ (by omega)]; simp
  refine spec_mono (NunatakCores.Proof.Coord.append_loop _ (fun i => head 1 (live f).of.key ++ (live f).common ++ (live f).sums.getD i [] ++ head 2 (live f).of.key)
    m _ n (2 ^ 14) h (by simp) (fun i hi => ?_) ?_ ?_) ?_
  · have := small i
    simp only [live, due, List.length_append, head_length, bytes_length]; omega
  · intro i it it' x hi hi' e hx
    have hi' : i.val < m.val.length := by simpa using hi'
    simp only [coordinator.replies_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    step as ⟨w, hw, hw'⟩
    have : i.val < (back w).val.length := by simpa [hb] using hi
    step as ⟨v2, back2, hv2, hb2⟩
    have e2 : v2 = w := by simp [hv2, hb]
    have lv : v.val.length < n := hv ▸ hx
    have : v2.val.length + f.common.deref.val.length ≤ Usize.max := by simp only [deref_val, e2, hw']; omega
    step as ⟨z, hz⟩
    step as ⟨b, hbe⟩
    have lz : z.val.length = v.val.length + 10 + f.common.val.length := by simp [hz, e2, hw']
    have mid : (if b = true then ok (back2 z) else do
        let (v4, index_mut_back2) ← Slice.index_mut_usize (back2 z) i
        let v5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) f.«private» i
        let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 (alloc.vec.Vec.deref v5)
        ok (index_mut_back2 v6)) ⦃ (y : Messages) => ∃ u : alloc.vec.Vec U8, y.val = x.val.set i.val u ∧
          bytes u.val = bytes z.val ++ (strings f.«private».val).getD i.val [] ⦄ := by
      split
      · rename_i c
        have : f.«private».val = [] := by simpa [hbe] using c
        exact (spec_ok _).2 ⟨z, by simp [hb, hb2], by simp [this, strings]⟩
      · rename_i c
        have ne : f.«private».val ≠ [] := by simpa [hbe] using c
        have lp : f.«private».val.length = m.val.length := by simpa [strings] using (hp.resolve_left ne).1
        have : i.val < (back2 z).val.length := by simpa [hb2, hb] using hi
        step as ⟨v4, back3, hv4, hb3⟩
        step as ⟨v5, hv5⟩
        have e4 : v4 = z := by simp [hv4, hb2, hb]
        have e5 : (strings f.«private».val).getD i.val [] = bytes v5.val := by simp [strings, hv5, lp, hi']
        have l5 : v5.val.length ≤ 64 := by have s5 := small i.val; rwa [e5, bytes_length] at s5
        have : v4.val.length + v5.deref.val.length ≤ Usize.max := by simp only [deref_val, e4, lz]; omega
        step as ⟨v6, hv6⟩
        exact ⟨v6, by simp [hb, hb2, hb3], by rw [e5]; simp [hv6, e4]⟩
    refine spec_bind mid ?_
    rintro y ⟨u, hy, hu⟩
    have lu : u.val.length ≤ z.val.length + 64 := by
      have := congrArg List.length hu
      have := small i.val
      simp only [bytes_length, List.length_append] at *; omega
    have : i.val < y.val.length := by simpa [hy] using hi
    step as ⟨v4, back4, hv4, hb4⟩
    have e4 : v4 = u := by simp [hv4, hy]
    have : v4.val.length < 2 ^ 31 := by rw [e4]; omega
    step as ⟨v5, hv5, _⟩
    exact ⟨v5, by simp [hv5, e4, hu, hz, e2, hw, hv, live, due, party.REPLY, party.NEXT], _, by simp [hb4, hy], rfl⟩
  · intro it it' x e
    simp [coordinator.replies_loop.body, e]
  · refine fun r hr => ⟨hr.1.trans (List.ext_getElem (by simp [strings_eq]) fun j h1 _ => ?_), hr.2⟩
    have : j < m.val.length := by simpa [NunatakCores.strings] using h1
    simp [this, strings_eq]
@[step] theorem append_spec (m : Messages) (b : Slice U8) (n : ℕ) (h : Shorter m.val n) (hn : n < 2 ^ 30) (hb : b.val.length ≤ 10) :
    coordinator.append m b ⦃ r => strings r.val = (strings m.val).map (· ++ bytes b.val) ∧ Shorter r.val (n + 10) ⦄ := by
  unfold coordinator.append coordinator.append_loop
  have big := usize_big
  refine spec_mono (NunatakCores.Proof.Coord.append_loop _ (fun _ => bytes b.val) m _ n 10 h (by simp) (fun _ _ => by simpa using hb) ?_ ?_) ?_
  · intro i it it' x hi _ e hx
    simp only [coordinator.append_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    have : v.val.length + b.val.length ≤ Usize.max := by rw [hv]; omega
    step as ⟨w, hw⟩
    exact ⟨w, by simp [hw, hv], _, by simp [hb], rfl⟩
  · intro it it' x e
    simp [coordinator.append_loop.body, e]
  · refine fun r hr => ⟨hr.1.trans (List.ext_getElem (by simp [strings_eq]) fun j h1 _ => ?_), hr.2⟩
    have : j < m.val.length := by simpa [NunatakCores.strings] using h1
    simp [this, strings_eq]

end Refine.Serac.Proof.Coord
