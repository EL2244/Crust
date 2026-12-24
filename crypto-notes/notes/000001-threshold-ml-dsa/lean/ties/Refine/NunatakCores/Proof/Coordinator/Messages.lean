import Refine.NunatakCores.Statement.Coordinator
import Rust.Std.Spec
/-! # The coordinator's messages -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

abbrev Messages := Slice (alloc.vec.Vec U8)
/-- All messages are shorter than n bytes. -/
def Shorter (m : List (alloc.vec.Vec U8)) (n : ℕ) : Prop := ∀ x ∈ m, x.val.length < n

theorem head_length (kind : ℕ) (g : Array U8 64#usize) (k : ℕ) : (head kind (bytes g.val, k)).length = 10 := by
  have := g.property
  simp [head, this]
theorem strings_length (l : List (alloc.vec.Vec U8)) : (strings l).length = l.length := by simp [strings]
@[step] theorem sized_spec (m : Messages) (count len : Usize) :
    coordinator.sized m count len ⦃ r => (r = true ↔ Sizes (strings m.val) count.val len.val) ⦄ := by
  unfold coordinator.sized coordinator.sized_loop
  refine spec_mono (all_loop _ (fun i => ∀ x ∈ m.val[i]?, x.val.length = len.val) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < m.val.length := by simpa using hi
    simp only [coordinator.sized_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hi, hv, UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [coordinator.sized_loop.body, e]
  · intro r h
    rw [h]
    simp only [Sizes, strings, List.length_map, List.mem_map, decide_eq_true_eq, UScalar.eq_equiv]
    refine and_congr (by simp) ⟨?_, fun h j _ _ x hx => by simpa using h _ ⟨x, List.mem_of_getElem? hx, rfl⟩⟩
    rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa using h j (by simp) (by simpa using hj) _ (by simp [hj])
theorem le_cast (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
  rw [← le_one, le_succ, le_succ]; simp [le, Fin.ext_iff]
theorem le_mod2 (x : ℕ) : le 2 (x % 65536) = le 2 x := by
  rw [le_succ, le_succ, le_succ, le_succ]; simp [le, Fin.ext_iff]; omega
@[step] theorem listed_spec (names : Slice items.Name) (most : Usize) (h : most.val = 2048) :
    coordinator.listed names most ⦃ r => bytes r.val = Board.listing (names.val.map nameId) ∧ r.val.length = 10 * min names.val.length 2048 ⦄ := by
  unfold coordinator.listed
  have big := usize_big
  obtain ⟨n, en, hn⟩ : ∃ n : Usize, (if Slice.len names < most then ok (Slice.len names) else ok most) = ok n ∧ n.val = min names.val.length 2048 := by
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
    rw [h2, hn, Board.listing, List.take_eq_take_iff.2]
    simp [min_comm]
@[step] theorem head_spec (m : alloc.vec.Vec U8) (kind : U8) (g : Array U8 64#usize) (k : Usize) (h : m.val.length < 2 ^ 31) :
    coordinator.head m kind g k ⦃ r => bytes r.val = bytes m.val ++ head kind.val (bytes g.val, k.val) ∧ r.val.length = m.val.length + 10 ⦄ := by
  unfold coordinator.head
  have big := usize_big
  have := g.property
  step as ⟨a, ha⟩
  step as ⟨s, hs, hs'⟩
  have : a.val.length + s.val.length ≤ Usize.max := by simp [ha, hs']; omega
  step as ⟨b, hb⟩
  have : b.val.length < Usize.max := by simp [hb, ha, hs']; omega
  step as ⟨j, hj⟩
  step as ⟨c, hc⟩
  refine ⟨?_, by simp [hc, hb, ha, hs']⟩
  simp [hc, hb, ha, hs, hj, head, le_one, le_cast, bytes_take]
/-- A loop that appends F i to message i, at most d bytes. -/
theorem append_loop (body : Span × Messages → Result (ControlFlow (Span × Messages) Messages)) (F : ℕ → Bytes) (m : Messages) (b : Usize)
    (n d : ℕ) (h : Shorter m.val n) (hb : b.val ≤ m.val.length) (hF : ∀ i < b.val, (F i).length ≤ d)
    (hs : ∀ (i : Usize) it it' (x : Messages) (hi : i.val < x.val.length), i.val < b.val → nextOf it = ok (some i, it') →
      x.val[i.val].val.length < n → body (it, x) ⦃ r => ∃ v, bytes v.val = bytes x.val[i.val].val ++ F i.val ∧ ∃ y : Messages, y.val = x.val.set i.val v ∧ r = .cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, m) ⦃ r => strings r.val = (strings m.val).mapIdx (fun i x => x ++ if i < b.val then F i else []) ∧ Shorter r.val (n + d) ⦄ := by
  refine index_loop body (fun k x => strings x.val = (strings m.val).mapIdx (fun i x => x ++ if i < k then F i else [])) _ _ _ _ (by simp)
    (List.ext_getElem (by simp) (by simp)) ?_ ?_
  · intro i it it' x hi e h1
    have len : x.val.length = m.val.length := by simpa [strings] using congrArg List.length h1
    have at' (j) (hj : j < m.val.length) : bytes x.val[j].val = bytes m.val[j].val ++ if j < i.val then F j else [] := by
      have := congrArg (·[j]?) h1
      simpa [strings, hj, len] using this
    refine spec_mono (hs i it it' x (by omega) hi e ?_) ?_
    · have := congrArg List.length (at' i.val (by omega))
      simp at this
      rw [this]; exact h _ (List.getElem_mem _)
    rintro _ ⟨v, hv, y, hy, rfl⟩
    refine ⟨_, rfl, List.ext_getElem (by simp [strings, hy, len]) fun j h1 h2 => ?_⟩
    have hj : j < m.val.length := by simpa [strings] using h2
    by_cases c : j = i.val
    · subst c; simp [strings, hy, hv, at' _ hj]
    · simp only [strings, hy, List.getElem_map, List.getElem_mapIdx, List.getElem_set_ne (Ne.symm c), at' j hj]
      congr 1; split_ifs <;> first | rfl | omega
  · intro it it' x e h1
    refine spec_mono (hd it it' x e) fun _ hx => ⟨x, hx, h1, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have len : x.val.length = m.val.length := by simpa [strings] using congrArg List.length h1
    have := congrArg (fun l => (l[j]?).map List.length) h1
    simp [strings, hj, len ▸ hj] at this
    have h3 := h _ (List.getElem_mem (len ▸ hj))
    rw [this]; split_ifs with c
    · have := hF j c; omega
    · simp; omega
@[step] theorem heads_spec (m : Messages) (kind : U8) (g : Array U8 64#usize) (k : Usize) (n : ℕ) (h : Shorter m.val n) (hn : n < 2 ^ 30) :
    coordinator.heads m kind g k ⦃ r => strings r.val = (strings m.val).map (· ++ head kind.val (bytes g.val, k.val)) ∧ Shorter r.val (n + 10) ⦄ := by
  unfold coordinator.heads coordinator.heads_loop
  refine spec_mono (append_loop _ (fun _ => head kind.val (bytes g.val, k.val)) m _ n 10 h (by simp) (fun _ _ => (head_length ..).le) ?_ ?_) ?_
  · intro i it it' x hi _ e hx
    simp only [coordinator.heads_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    step as ⟨w, hw, _⟩
    exact ⟨w, by rw [hw, hv], _, by simp [hb], rfl⟩
  · intro it it' x e
    simp [coordinator.heads_loop.body, e]
  · refine fun r hr => ⟨hr.1.trans (List.ext_getElem (by simp) fun j h1 _ => ?_), hr.2⟩
    have : j < m.val.length := by simpa [strings] using h1
    simp [this]
@[step] theorem approvals_spec (m macs : Messages) (g : Array U8 64#usize) (k : Usize) (n : ℕ) (h : Shorter m.val n) (hn : n < 2 ^ 30)
    (hm : macs.val.length ≤ m.val.length) (hs : Shorter macs.val 1025) :
    coordinator.approvals m macs g k ⦃ r => strings r.val = (strings m.val).mapIdx (fun i x =>
      x ++ (strings macs.val)[i]?.elim [] (head 4 (bytes g.val, k.val) ++ ·)) ∧ Shorter r.val (n + 1034) ⦄ := by
  unfold coordinator.approvals coordinator.approvals_loop
  have big := usize_big
  refine spec_mono (append_loop _ (fun i => (strings macs.val)[i]?.elim [] (head 4 (bytes g.val, k.val) ++ ·)) m _ n 1034 h
    (by simpa using hm) (fun i hi => ?_) ?_ ?_) ?_
  · have hi : i < macs.val.length := by simpa using hi
    have := hs _ (List.getElem_mem hi)
    simp [strings, hi, head_length]; omega
  · intro i it it' x hi hi' e hx
    have hi' : i.val < macs.val.length := by simpa using hi'
    have := hs _ (List.getElem_mem hi')
    simp only [coordinator.approvals_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    step as ⟨w, hw, hw'⟩
    have : i.val < (back w).val.length := by simpa [hb] using hi
    step as ⟨v2, back2, hv2, hb2⟩
    step as ⟨u, hu⟩
    have e2 : v2 = w := by simp [hv2, hb]
    have : v2.val.length + u.deref.val.length ≤ Usize.max := by simp only [deref_val, e2, hw', hv, hu]; omega
    step as ⟨z, hz⟩
    exact ⟨z, by simp [hz, e2, hw, hv, hu, strings, hi', party.APPROVED], _, by simp [hb, hb2], rfl⟩
  · intro it it' x e
    simp [coordinator.approvals_loop.body, e]
  · refine fun r hr => ⟨hr.1.trans (List.ext_getElem (by simp) fun j h1 _ => ?_), hr.2⟩
    by_cases c : j < macs.val.length <;> simp [c, strings]
@[step] theorem last_spec {α : Type} (l : alloc.vec.Vec α) (n : Usize) : coordinator.last l n ⦃ told kept =>
    told.val = l.val.reverse.take n.val ∧ kept.val = l.val.take (l.val.length - n.val) ⦄ := by
  unfold coordinator.last coordinator.last_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec α × alloc.vec.Vec α => x.1.val.length)
    (fun x => x.2.val.length ≤ n.val ∧ x.1.val ++ x.2.val.reverse = l.val) _ _ _ ?_ ⟨Nat.zero_le _, List.append_nil _⟩
  rintro ⟨u, d⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have done (c : u.val = [] ∨ d.val.length = n.val) : d.val = l.val.reverse.take n.val ∧ u.val = l.val.take (l.val.length - n.val) := by
    rw [← h2]
    rcases c with c | c
    · simp [c, List.take_of_length_le h1, h1]
    · simp [← c]
  simp only [coordinator.last_loop.body]
  split
  · step as ⟨o, u', ho, hu⟩
    rcases List.eq_nil_or_concat u.val with e | ⟨L, x, e⟩
    · have : o = none := by simp [ho, e]
      subst this
      exact (spec_ok _).2 ⟨(done (.inl e)).1, by rw [hu, ← (done (.inl e)).2, e]; rfl⟩
    · have : o = some x := by simp [ho, e]
      subst this
      simp only
      step as ⟨d', hd'⟩
      exact ⟨by simp [hd']; scalar_tac, by simp [hu, hd', ← h2, e], by simp [hu, e]⟩
  · exact (spec_ok _).2 (done (.inr (by scalar_tac)))
@[step] theorem above_spec {α : Type} (l : alloc.vec.Vec α) (n : Usize) : coordinator.above l n ⦃ new kept =>
    new.val = (l.val.drop n.val).reverse ∧ kept.val = l.val.take n.val ⦄ := by
  unfold coordinator.above coordinator.above_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec α × alloc.vec.Vec α => x.1.val.length)
    (fun x => (x.2.val = [] ∨ n.val ≤ x.1.val.length) ∧ x.1.val ++ x.2.val.reverse = l.val) _ _ _ ?_ ⟨.inl rfl, List.append_nil _⟩
  rintro ⟨u, d⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have len := congrArg List.length h2
  have top : l.val.length ≤ Usize.max := by scalar_tac
  simp only [List.length_append, List.length_reverse] at len
  simp only [coordinator.above_loop.body]
  split
  · have lt : n.val < u.val.length := by scalar_tac
    step as ⟨o, u', ho, hu⟩
    rcases List.eq_nil_or_concat u.val with e | ⟨L, x, e⟩
    · simp [e] at lt
    · have : o = some x := by simp [ho, e]
      subst this
      simp only
      step as ⟨d', hd'⟩
      exact ⟨.inr (by simp [hu, e] at lt ⊢; omega), by simp [hu, hd', ← h2, e], by simp [hu, e]⟩
  · have le : u.val.length ≤ n.val := by scalar_tac
    refine (spec_ok _).2 ?_
    rw [← h2]
    rcases h1 with c | c
    · simp [c, List.drop_of_length_le le, List.take_of_length_le le]
    · simp [show n.val = u.val.length by omega]
theorem most_closed : coordinator.MOST_CLOSED ⦃ n => n.val = 252 ⦄ := by
  unfold coordinator.MOST_CLOSED
  simp only [party.MOST_ENTRIES]
  step as ⟨i, hi⟩
  omega
@[step] theorem closes_spec (m : Messages) (told : Slice (Array U8 64#usize × Usize)) (t : ℕ) (h : strings m.val = List.replicate t [])
    (hl : told.val.length ≤ 252) : coordinator.closes m told ⦃ r =>
      strings r.val = List.replicate t ((told.val.map fun x => (bytes x.1.val, x.2.val)).flatMap (head 3)) ∧ Shorter r.val 2521 ⦄ := by
  unfold coordinator.closes coordinator.closes_loop
  refine index_loop _ (fun k (r : Messages) => strings r.val = List.replicate t (((told.val.map fun x => (bytes x.1.val, x.2.val)).take k).flatMap (head 3)) ∧
    Shorter r.val (10 * k + 1)) _ _ _ _ (by simp) ⟨by simpa using h, fun x hx => ?_⟩ ?_ ?_
  · have : bytes x.val ∈ strings m.val := List.mem_map_of_mem hx
    rw [h] at this
    rw [← bytes_length, List.eq_of_mem_replicate this]; simp
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < told.val.length := by simpa using hi
    simp only [coordinator.closes_loop.body, e, bind_tc_ok]
    step as ⟨g, k, hx⟩
    step as ⟨g', k', hx'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hx.trans hx'.symm)
    step with heads_spec r party.CLOSE g k _ h2 (by omega) as ⟨r', e1, s1⟩
    refine ⟨_, rfl, ?_, by rw [show 10 * (i.val + 1) + 1 = 10 * i.val + 1 + 10 by omega]; exact s1⟩
    rw [e1, h1, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, List.getElem_map, ← hx]
    simp [party.CLOSE]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [coordinator.closes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], fun x hx => (h2 x hx).trans_le (by simp; omega)⟩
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
  refine spec_mono (append_loop _ (fun i => head 1 (live f).of.key ++ (live f).common ++ (live f).sums.getD i [] ++ head 2 (live f).of.key)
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
  · refine fun r hr => ⟨hr.1.trans (List.ext_getElem (by simp) fun j h1 _ => ?_), hr.2⟩
    have : j < m.val.length := by simpa [strings] using h1
    simp [this]
@[step] theorem by_signer_spec (answers : Messages) (t : Usize) (ht : 0 < t.val ∧ t.val ≤ 9) (a : ℕ) (ha : a ≤ 32)
    (h : Sizes (strings answers.val) a (32 * t.val)) :
    coordinator.by_signer answers t ⦃ r => strings r.val = (List.range t.val).map (fun i => (cut (strings answers.val) (32 * i) 32).flatten) ∧
      Shorter r.val 1025 ⦄ := by
  unfold coordinator.by_signer
  have big := usize_big
  have la : answers.val.length = a := by simpa [strings] using h.1
  have each : ∀ x ∈ answers.val, x.val.length = 32 * t.val := fun x hx => by simpa using h.2 _ (List.mem_map_of_mem hx)
  have part (l : List Bytes) (i : ℕ) : (cut l i 32).flatten.length ≤ 32 * l.length := by
    induction l with
    | nil => simp [cut]
    | cons x l ih => simp only [cut, List.map_cons, List.flatten_cons, List.length_append, List.length_take, List.length_cons] at *; omega
  step with alloc.vec.from_elem_spec as ⟨o, ho⟩
  · simp [vec_clone]
  have : t.val * answers.val.length ≤ 9 * 32 := Nat.mul_le_mul ht.2 (by omega)
  step as ⟨n, hn⟩
  unfold coordinator.by_signer_loop
  let F (k s : ℕ) : Bytes := (cut ((strings answers.val).take (k / t.val + if s < k % t.val then 1 else 0)) (32 * s) 32).flatten
  have short (k s) : (F k s).length ≤ 1024 := (part _ _).trans (by simp [strings]; omega)
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => strings x.val = (List.range t.val).map (F k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [ho, strings, F, cut]
  · intro i it it' x hi e h1
    have lx : x.val.length = t.val := by simpa [strings] using congrArg List.length h1
    have at' (s) (hs : s < t.val) : bytes x.val[s].val = F i.val s := by
      have := congrArg (·[s]?) h1
      simpa [strings, hs, lx] using this
    have hm : i.val % t.val < t.val := Nat.mod_lt _ ht.1
    have hd : i.val / t.val < answers.val.length := (Nat.div_lt_iff_lt_mul ht.1).2 (by rw [Nat.mul_comm]; scalar_tac)
    simp only [coordinator.by_signer_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨v, back, hv, hb⟩
    step as ⟨d, hd'⟩
    step as ⟨u, hu⟩
    have lu : u.val.length = 32 * t.val := each u (hu ▸ List.getElem_mem _)
    step as ⟨r', hr'⟩
    step as ⟨p, hp⟩
    have : p.val + 32 ≤ u.val.length := by rw [lu, hp, hr']; omega
    step as ⟨s, hs, hs'⟩
    have : 32 ≤ s.val.length := by simp [hs]; omega
    step as ⟨s1, hs1, hs1'⟩
    have ev : bytes v.val = F i.val (i.val % t.val) := by rw [← at' _ hm]; simp [hv, hr]
    have lv : v.val.length ≤ 1024 := by simpa [← ev] using short i.val (i.val % t.val)
    have : v.val.length + s1.val.length ≤ Usize.max := by simp only [Slice.length] at hs1'; simp [hs1']; omega
    step as ⟨w, hw⟩
    refine ⟨_, rfl, List.ext_getElem (by simp [strings, hb, lx]) fun j h2 h3 => ?_⟩
    have hj : j < t.val := by simpa using h3
    have step1 : ((i.val + 1) / t.val + if j < (i.val + 1) % t.val then 1 else 0) =
        (i.val / t.val + if j < i.val % t.val then 1 else 0) + if j = i.val % t.val then 1 else 0 := by
      rw [Nat.succ_div, Nat.add_mod i.val 1]
      have := Nat.div_add_mod i.val t.val
      by_cases c : i.val % t.val + 1 = t.val
      · have dv : t.val ∣ i.val + 1 := ⟨i.val / t.val + 1, by rw [Nat.mul_add]; omega⟩
        have z : (i.val % t.val + 1 % t.val) % t.val = 0 := by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd dv
        rw [if_pos dv, z]; split_ifs <;> omega
      · have z : (i.val % t.val + 1 % t.val) % t.val = i.val % t.val + 1 := by
          rw [Nat.add_mod_mod]; exact Nat.mod_eq_of_lt (by omega)
        have nd : ¬ t.val ∣ i.val + 1 := fun dv => by
          have := Nat.mod_eq_zero_of_dvd dv
          rw [Nat.add_mod] at this; omega
        rw [if_neg nd, z]; split_ifs <;> omega
    simp only [strings, hb, List.getElem_map, List.getElem_range, alloc.vec.Vec.set_val_eq]
    by_cases c : j = i.val % t.val
    · subst c
      simp only [hr, List.getElem_set_self, hw, bytes_append, ev, F, step1, lt_irrefl, if_false, if_true, Nat.add_zero]
      rw [List.take_add_one]
      simp [cut, strings, hd, hs1, hs, hp, hr', hu, hd', bytes_take, bytes_drop]
    · rw [List.getElem_set_ne (by omega), at' j hj]
      simp only [F, step1, if_neg c, Nat.add_zero]
  · intro it it' x e h1
    simp only [coordinator.by_signer_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1.trans (List.map_congr_left fun s _ => ?_), fun y hy => ?_⟩
    · have : n.val = t.val * answers.val.length := by scalar_tac
      simp [F, this, Nat.mul_div_cancel_left _ ht.1, strings, List.take_of_length_le]
    · have : bytes y.val ∈ strings x.val := List.mem_map_of_mem hy
      rw [h1] at this
      obtain ⟨s, -, es⟩ := List.mem_map.1 this
      have := short n.val s
      rw [es, bytes_length] at this; omega

end Refine.NunatakCores.Proof.Coord
