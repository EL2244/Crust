import Refine.Gyre.Proof.LeadFile
import Refine.Gyre.Proof.Links
/-! # coordinator.rs: the loops that add parts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)

/-- A request of the coordinator. It may name few active members, if the caller has put in another book. -/
structure Asked' (members : List ℕ) (f : ℕ) (m : Party.Request) : Prop where
  (rising : m.active.Pairwise (· < ·)) (f : f ≤ 64) (blocks : ∀ b ∈ m.blocks, 1 ≤ b ∧ b ≤ members.length)
  (short : m.active.length ≤ 255 ∧ m.blocks.length ≤ 255)
theorem Asked'.nodup {members f m} (h : Asked' members f m) (b : ℕ) : (m.group f b).Nodup := by
  refine (h.rising.imp ne_of_lt).sublist ?_
  unfold Party.Request.group
  have e : (List.range m.active.length).map (m.active.getD · 0) = m.active :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
  conv_rhs => rw [← e]
  exact List.filter_sublist.map _
theorem block_any [Ext] (r : links.Request) (m : Party.Request) (hr : RequestIs r m) (b : U32) (mm f n : Usize)
    (hb : 1 ≤ b.val) (hf : f.val ≤ 64) (ha : m.active.length < 2 ^ 31) (hm : 0 < mm.val) (hn : b.val * n.val < 2 ^ 32) :
    links.Request.block r b mm f n ⦃ k => k.start.val = (b.val - 1) * n.val / mm.val ∧ k.end.val = b.val * n.val / mm.val ∧
      nats k.group.val = m.group f.val b.val ⦄ := by
  unfold links.Request.block
  have hv := congrArg List.length hr.1
  simp only [nats, List.length_map] at hv
  have big := Rust.usize_big
  step as ⟨i, hi⟩
  have ei : i.val = b.val := by rw [hi]; exact cast_usize_u32 b
  step as ⟨fr, hfr⟩
  refine spec_bind (Pₘ := fun g : alloc.vec.Vec U32 => nats g.val = ((List.range r.active.len.val).filter fun k =>
    (k + r.active.len.val - fr.val % r.active.len.val) % r.active.len.val ≤ 2 * f.val).map fun k => (r.active.val.getD k 0#u32).val) ?_ fun g hg => ?_
  · by_cases z : 0 < r.active.len.val
    · exact block_loop_spec r.active f fr _ rfl (by omega) (by omega) z
    · unfold links.Request.block_loop
      refine index_loop _ (fun _ g => g.val = []) _ _ _ _ (by simp) rfl (fun _ _ _ _ h => by omega) fun it it' g e h => ?_
      simp only [links.Request.block_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h, show r.active.len.val = 0 by omega]; rfl⟩
  have h1 : fr.val * n.val < 2 ^ 32 := by rw [hfr, ei]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hn
  have h2 : (fr.val + 1) * n.val < 2 ^ 32 := by rw [hfr, ei, Nat.sub_add_cancel hb]; exact hn
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  refine ⟨by rw [ha2, ha1, hfr, ei], by rw [ha5, ha4, ha3, hfr, ei, Nat.sub_add_cancel hb], ?_⟩
  rw [hg]
  simp only [Party.Request.group, ← hr.1, nats, List.length_map, alloc.vec.Vec.len_val, hfr, ei]
  apply List.map_congr_left
  intro k hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.active.val[k]? <;> rfl
/-- The length of block `b` among `m` blocks of `n` values, and the values of party `i` in the listed blocks. -/
def blockLen (n m b : ℕ) : ℕ := b * n / m - (b - 1) * n / m
def owes (G : ℕ → List ℕ) (n m i : ℕ) (l : List ℕ) : ℕ := ((l.filter fun b => i ∈ G b).map (blockLen n m)).sum
theorem block_le (n m b : ℕ) : (b - 1) * n / m ≤ b * n / m := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le ..))
theorem block_end {n m b : ℕ} (h : b ≤ m) : b * n / m ≤ n :=
  (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)).trans (by
    rcases Nat.eq_zero_or_pos m with rfl | c
    · simp
    · rw [Nat.mul_div_cancel_left _ c])
theorem blocks_le {n m : ℕ} : ∀ (l : List ℕ) (lo : ℕ), lo ≤ m → l.Pairwise (· < ·) → (∀ b ∈ l, lo < b ∧ b ≤ m) →
    lo * n / m + (l.map (blockLen n m)).sum ≤ n
  | [], lo, h, _, _ => by simpa using block_end h
  | b :: l, lo, _, hp, hb => by
    have h1 := hb b (List.mem_cons_self ..)
    have h2 := blocks_le (n := n) l b h1.2 hp.of_cons fun x hx => ⟨List.rel_of_pairwise_cons hp hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    have h3 : lo * n / m ≤ (b - 1) * n / m := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have := block_le n m b
    simp only [List.map_cons, List.sum_cons, blockLen] at *
    omega
theorem owes_le {G n m i} {l : List ℕ} (h : Among l (Party.upTo m)) : owes G n m i l ≤ n := by
  have := blocks_le (n := n) (l.filter fun b => i ∈ G b) 0 (Nat.zero_le m) (h.1.filter _) fun b hb => by
    have := List.mem_range'_1.1 (h.2 b (List.mem_of_mem_filter hb)); omega
  simpa [owes] using this
theorem owes_concat (G n m i) (l : List ℕ) (b : ℕ) :
    owes G n m i (l ++ [b]) = owes G n m i l + if i ∈ G b then blockLen n m b else 0 := by
  by_cases c : i ∈ G b <;> simp [owes, List.filter_append, c]
theorem take_next {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
theorem split_at {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : ∃ A z B, l.take k = A ∧ l.take (k + 1) = A ++ [z] ∧
    l.drop k = z :: B ∧ l.drop (k + 1) = B ∧ l[k] = z ∧ A.length = k :=
  ⟨_, _, _, rfl, take_next l h, List.drop_eq_getElem_cons h, rfl, rfl, by simp [h.le]⟩
theorem owes_take {G n m i} {l : List ℕ} (k : ℕ) : owes G n m i (l.take k) ≤ owes G n m i l :=
  ((List.take_sublist k l).filter _).map _ |>.sum_le_sum fun _ _ => Nat.zero_le _
/-- In a rising list, the blocks below number `k` are those before it. -/
theorem below_take {l : List ℕ} (h : l.Pairwise (· < ·)) {k : ℕ} (hk : k < l.length) (G : ℕ → List ℕ) (i : ℕ) :
    (l.filter fun b => b < l[k] ∧ i ∈ G b) = (l.take k).filter fun b => i ∈ G b := by
  have split (p : ℕ → Bool) : l.filter p = (l.take k ++ l.drop k).filter p := by rw [List.take_append_drop]
  rw [split, List.filter_append, (List.filter_eq_nil_iff (l := l.drop k)).2, List.append_nil]
  · refine List.filter_congr fun b hb => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
    have := List.pairwise_iff_getElem.1 h j k (by omega) hk (by omega)
    simp [this]
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hb
    rcases Nat.eq_zero_or_pos j with rfl | c
    · simp
    · have := List.pairwise_iff_getElem.1 h k (k + j) hk (by omega) (by omega)
      simp; omega
theorem idx_lt {l : List U32} {x : U32} {r : Usize} (h : r.val = (nats l).idxOf x.val) : r.val < l.length ↔ x.val ∈ nats l := by
  rw [h, ← nats_length l, List.idxOf_lt_length_iff]
theorem nats_get {ty} (l : List (UScalar ty)) {j : ℕ} (h : j < l.length) : (nats l)[j]'(by simpa) = l[j].val := by simp [nats]

variable [Ext]
theorem whole_loop (parties g : alloc.vec.Vec U32) (hp : (nats parties.val).Nodup) :
    Coordinator.parts_loop1_loop0 ⟨0#usize, g.len⟩ parties g true ⦃ w => w = true ↔ ∀ i ∈ nats g.val, i ∈ nats parties.val ⦄ := by
  unfold Coordinator.parts_loop1_loop0
  refine spec_mono (all_loop _ (fun j => g.val[j]!.val ∈ nats parties.val) _ _ _ (by simp) ?_ ?_) fun w hw => ?_
  · intro j it it' x _ hj e
    have hj : j.val < g.val.length := by simpa using hj
    simp only [Coordinator.parts_loop1_loop0.body, e, bind_tc_ok]
    cases x
    · exact (spec_ok _).2 ⟨false, rfl, by simp⟩
    · simp only [if_true]
      step as ⟨x, hx⟩
      refine spec_bind (place_spec _ x (by simpa using hp)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Rust.deref_val] at hr
      rw [getElem!_pos g.val j.val hj, ← hx, ← idx_lt hr]
      simp
  · intro it it' x e
    simp only [Coordinator.parts_loop1_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [hw]
    refine ⟨fun h i hi => ?_, fun h => ⟨rfl, fun j _ hj => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
      have hj' : j < g.val.length := by simpa using hj
      have := h.2 j (by simp) (by simpa using hj')
      rwa [getElem!_pos g.val j hj', ← nats_get _ hj'] at this
    · have hj : j < g.val.length := by simpa using hj
      rw [getElem!_pos g.val j hj, ← nats_get _ hj]
      exact h _ (List.getElem_mem _)
theorem add_loop (hW : Words64) (s : alloc.vec.Vec U32) (parts : alloc.vec.Vec (alloc.vec.Vec U32)) (read : alloc.vec.Vec Usize)
    (a b j : Usize) {n : ℕ} {F : ℕ → Fq} {w : List Fq} (hs : Has s.val n F) (hab : a.val ≤ b.val) (hb : b.val ≤ n) (hn : n ≤ 2 ^ 23)
    (hj : j.val < parts.val.length) (hj' : j.val < read.val.length) (hw : Holds parts.val[j.val].val w)
    (hr : read.val[j.val].val + (b.val - a.val) ≤ w.length) (hl : w.length ≤ 2 ^ 23) :
    Coordinator.parts_loop1_loop1_loop0 ⟨a, b⟩ s parts read a j ⦃ r => Has r.val n fun t =>
      F t + if a.val ≤ t ∧ t < b.val then w.getD (read.val[j.val].val + (t - a.val)) 0 else 0 ⦄ := by
  unfold Coordinator.parts_loop1_loop1_loop0
  have big := links_max hW
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => a.val ≤ k ∧ Has x.val n fun t =>
    F t + if a.val ≤ t ∧ t < k then w.getD (read.val[j.val].val + (t - a.val)) 0 else 0) _ _ _ _ hab
    ⟨le_rfl, hs.congr fun t _ => by rw [if_neg (by omega), add_zero]⟩ ?_ ?_
  · rintro t it it' x ht e ⟨h0, h⟩
    simp only [Coordinator.parts_loop1_loop1_loop0.body, e, bind_tc_ok]
    have lx := h.1
    refine spec_bind (read_vec h.reads rfl (by omega)) fun y hy => ?_
    rw [if_neg (by omega), add_zero] at hy
    step as ⟨p, hp⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    refine spec_bind (read_vec (hp ▸ hw).reads (k := read.val[j.val].val + (t.val - a.val)) (by rw [hi4, hi3, hi2]; omega) (by omega))
      fun z hz => spec_bind (add_is hy hz) fun u hu => ?_
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hback]
    simp only [alloc.vec.Vec.set_val_eq]
    refine (h.set (i := t.val) hu).congr fun i hi => ?_
    by_cases ei : i = t.val
    · subst ei; rw [Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne ei]
      by_cases c1 : a.val ≤ i ∧ i < t.val
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]
  · rintro it it' x e ⟨-, h⟩
    simp only [Coordinator.parts_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The parts that came in: the parties, and their values. -/
structure Got (parties : alloc.vec.Vec U32) (parts : alloc.vec.Vec (alloc.vec.Vec U32)) (got : List (ℕ × List Fq)) : Prop where
  (who : nats parties.val = got.map (·.1)) (what : List.Forall₂ (fun (p : alloc.vec.Vec U32) x => Holds p.val x.2) parts.val got)
/-- The places at which the parties' parts are read. -/
def ReadAt (read : alloc.vec.Vec Usize) (got : List (ℕ × List Fq)) (rd : ℕ → ℕ) : Prop := nats read.val = got.map fun x => rd x.1
theorem block_loop (hW : Words64) (s parties g : alloc.vec.Vec U32) (parts : alloc.vec.Vec (alloc.vec.Vec U32))
    (read : alloc.vec.Vec Usize) (a b : Usize) (whole : Bool) {n : ℕ} {F : ℕ → Fq} {got} {rd : ℕ → ℕ} (hg : Got parties parts got)
    (hr : ReadAt read got rd) (hs : Has s.val n F) (hab : a.val ≤ b.val) (hb : b.val ≤ n) (hn : n ≤ 2 ^ 23) (hd : (nats g.val).Nodup)
    (hl : ∀ x ∈ got, x.2.length ≤ 2 ^ 23 ∧ (x.1 ∈ nats g.val → rd x.1 + (b.val - a.val) ≤ x.2.length)) :
    Coordinator.parts_loop1_loop1 ⟨0#usize, parties.len⟩ s parties parts read a b g whole ⦃ s' read' w => w = whole ∧
      ReadAt read' got (fun i => rd i + if i ∈ nats g.val then b.val - a.val else 0) ∧ Has s'.val n fun t =>
        F t + if whole = true ∧ a.val ≤ t ∧ t < b.val then
          ((got.filter (·.1 ∈ nats g.val)).map fun x => x.2.getD (rd x.1 + (t - a.val)) 0).sum else 0 ⦄ := by
  unfold Coordinator.parts_loop1_loop1
  have big := links_max hW
  have l1 : parties.val.length = got.length := by simpa using congrArg List.length hg.who
  have l2 : parts.val.length = got.length := hg.what.length_eq
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × alloc.vec.Vec Usize × Bool) => x.2.2 = whole ∧
    nats x.2.1.val = (got.take k).map (fun y => rd y.1 + if y.1 ∈ nats g.val then b.val - a.val else 0) ++ (got.drop k).map (rd ·.1) ∧
    Has x.1.val n fun t => F t + if whole = true ∧ a.val ≤ t ∧ t < b.val then
      (((got.take k).filter (·.1 ∈ nats g.val)).map fun x => x.2.getD (rd x.1 + (t - a.val)) 0).sum else 0) _ _ _ _ (by simp)
    ⟨rfl, by simpa [ReadAt] using hr, hs.congr fun t _ => by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, r, w⟩ hj e ⟨rfl, h1, h2⟩
    have hj : j.val < got.length := by simpa [l1] using hj
    dsimp only at h1 h2
    have lr : r.val.length = got.length := by have := congrArg List.length h1; simp at this; omega
    have rj : (r.val[j.val]'(by omega)).val = rd got[j.val].1 := by
      rw [← nats_get _ (by omega)]; simp only [h1]
      rw [List.getElem_append_right (by simp)]; simp [Nat.min_eq_left hj.le]
    simp only [Coordinator.parts_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    have ep : p.val = got[j.val].1 := by rw [hp, ← nats_get _ (by omega)]; simp [hg.who]
    refine spec_bind (place_spec _ p (by simpa using hd)) fun i3 hi3 => ?_
    rw [Rust.deref_val] at hi3
    have key := idx_lt hi3
    rw [ep] at key
    have hx := hl _ (List.getElem_mem hj)
    have hz := List.forall₂_iff_get.1 hg.what |>.2 j.val (by omega) hj
    rw [List.get_eq_getElem, List.get_eq_getElem] at hz
    obtain ⟨A, z, B, tA, tk, dr, dB, ez, lA⟩ := split_at got hj
    rw [tA] at h2; rw [tA, dr] at h1; rw [ez] at hx key rj hz; rw [tk, dB]
    have moved (y : Usize) (hy : y.val = rd z.1 + (b.val - a.val)) (hin : z.1 ∈ nats g.val) :
        nats (r.val.set j.val y) = (A ++ [z]).map (fun y => rd y.1 + if y.1 ∈ nats g.val then b.val - a.val else 0) ++ B.map (rd ·.1) := by
      have : nats (r.val.set j.val y) = (nats r.val).set j.val y.val := by simp [nats, List.map_set]
      rw [this, h1, List.set_append_right _ _ (by simp [lA])]
      simp [lA, hin, hy]
    split
    · rename_i hin
      have hin : z.1 ∈ nats g.val := key.1 (by simpa using hin)
      have hx2 := hx.2 hin
      cases w
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨i5, hi5⟩
        step as ⟨i6, back, h6, hback⟩
        step as ⟨i7, hi7⟩
        refine ⟨_, rfl, rfl, ?_, h2.congr fun t _ => by simp⟩
        simp only [hback, alloc.vec.Vec.set_val_eq]; exact moved i7 (by rw [hi7, h6, rj, hi5]) hin
      · simp only [if_true]
        refine spec_bind (add_loop hW x parts r a b j h2 hab hb hn (by omega) (by omega) hz (by rw [rj]; exact hx2) hx.1) fun x' hx' => ?_
        step as ⟨i5, hi5⟩
        step as ⟨i6, back, h6, hback⟩
        step as ⟨i7, hi7⟩
        refine ⟨_, rfl, rfl, ?_, hx'.congr fun t _ => ?_⟩
        · simp only [hback, alloc.vec.Vec.set_val_eq]; exact moved i7 (by rw [hi7, h6, rj, hi5]) hin
        · rw [rj]
          by_cases c : a.val ≤ t ∧ t < b.val <;> simp [c, List.filter_append, hin, add_assoc]
    · rename_i hin
      have hin : z.1 ∉ nats g.val := fun c => hin (by simpa using key.2 c)
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, h2.congr fun t _ => ?_⟩
      · rw [h1]; simp [hin]
      · simp [List.filter_append, hin]
  · rintro it it' ⟨x, r, w⟩ e ⟨rfl, h1, h2⟩
    simp only [Coordinator.parts_loop1_loop1.body, e, bind_tc_ok]
    have t : got.take parties.len.val = got := List.take_of_length_le (by simp [l1])
    have d : got.drop parties.len.val = [] := List.drop_eq_nil_of_le (by simp [l1])
    rw [t] at h2; rw [t, d] at h1
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [ReadAt] using h1, h2⟩
/-- What the blocks `l` add to value `t`. -/
def partsAdd (G : ℕ → List ℕ) (n m : ℕ) (all : List ℕ) (got : List (ℕ × List Fq)) (l : List ℕ) (t : ℕ) : Fq :=
  ((l.filter fun b => (∀ i ∈ G b, i ∈ got.map (·.1)) ∧ (b - 1) * n / m ≤ t ∧ t < b * n / m).map fun b => ((got.filter (·.1 ∈ G b)).map
    fun x => x.2.getD (((all.filter fun b' => b' < b ∧ x.1 ∈ G b').map (blockLen n m)).sum + (t - (b - 1) * n / m)) 0).sum).sum
theorem blocks_loop (hW : Words64) (sh : deal.Shape) (mem s act blk parties : alloc.vec.Vec U32) (parts : alloc.vec.Vec (alloc.vec.Vec U32))
    (read : alloc.vec.Vec Usize) {q : Party.Request} {members : List ℕ} {n : ℕ} {F : ℕ → Fq} {got} (hq : RequestIs ⟨act, blk⟩ q)
    (hok : Asked' members sh.f.val q) (hm : nats mem.val = members) (hb : Among q.blocks (Party.upTo members.length))
    (hfew : members.length ≤ 128) (hg : Got parties parts got) (hd : (got.map (·.1)).Nodup) (hr : ReadAt read got fun _ => 0)
    (hs : Has s.val n F) (hn : n ≤ 2 ^ 23) (hl : ∀ x ∈ got, x.2.length = owes (q.group sh.f.val) n members.length x.1 q.blocks) :
    Coordinator.parts_loop1 ⟨0#usize, blk.len⟩ sh mem s act blk parties parts read (alloc.vec.Vec.new U32) ⦃ sh' s' missing => sh' = sh ∧
      nats missing.val = q.blocks.filter (fun b => ¬ ∀ i ∈ q.group sh.f.val b, i ∈ got.map (·.1)) ∧
      Has s'.val n fun t => F t + partsAdd (q.group sh.f.val) n members.length q.blocks got q.blocks t ⦄ := by
  unfold Coordinator.parts_loop1
  have big := links_max hW
  have e2 : nats blk.val = q.blocks := hq.2
  have lb : blk.val.length = q.blocks.length := by rw [← e2]; simp
  have lm : mem.val.length = members.length := by rw [← hm]; simp
  have few := hok.short
  set G := q.group sh.f.val
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × alloc.vec.Vec Usize × alloc.vec.Vec U32) =>
    ReadAt x.2.1 got (fun i => owes G n members.length i (q.blocks.take k)) ∧
    nats x.2.2.val = (q.blocks.take k).filter (fun b => ¬ ∀ i ∈ G b, i ∈ got.map (·.1)) ∧
    Has x.1.val n fun t => F t + partsAdd G n members.length q.blocks got (q.blocks.take k) t) _ _ _ _ (by simp)
    ⟨by simpa [owes] using hr, by simp [nats], hs.congr fun t _ => by simp [partsAdd]⟩ ?_ ?_
  · rintro k it it' ⟨x, r, mi⟩ hk e ⟨h1, h2, h3⟩
    have hk : k.val < q.blocks.length := by simpa [lb] using hk
    dsimp only at h1 h2 h3
    simp only [Coordinator.parts_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb'⟩
    have eb : b.val = q.blocks[k.val] := by rw [hb', ← nats_get _ (by omega)]; simp [e2]
    have rb := hok.blocks _ (List.getElem_mem hk)
    have lx := h3.1
    have hbn : b.val * x.len.val < 2 ^ 32 := by
      have : b.val * x.len.val ≤ 128 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by simp; omega)
      omega
    refine spec_bind (block_any ⟨act, blk⟩ q hq b mem.len sh.f x.len (by omega) hok.f (by omega) (by simp; omega) hbn)
      fun at' ⟨a1, a2, a3⟩ => ?_
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lm, lx, eb] at a1 a2 a3
    have tk := take_next q.blocks hk
    refine spec_bind (whole_loop parties at'.group (hg.who ▸ hd)) fun whole hw => ?_
    rw [a3, hg.who] at hw
    have own (i : ℕ) : owes G n members.length i (q.blocks.take (k.val + 1)) = owes G n members.length i (q.blocks.take k.val) +
        if i ∈ nats at'.group.val then at'.end.val - at'.start.val else 0 := by rw [tk, owes_concat, a1, a2, a3]; rfl
    refine spec_bind (block_loop hW x parties at'.group parts r at'.start at'.end whole hg h1 h3 (by rw [a1, a2]; exact block_le ..)
      (by rw [a2]; exact block_end rb.2) hn (a3 ▸ hok.nodup _) fun y hy => ⟨by rw [hl y hy]; exact (owes_le hb).trans hn,
        fun c => by have := own y.1; rw [if_pos c] at this; rw [hl y hy, ← this]; exact owes_take _⟩) fun ⟨x', r', w⟩ ⟨ew, g1, g2⟩ => ?_
    have g1' : ReadAt r' got fun i => owes G n members.length i (q.blocks.take (k.val + 1)) := by simpa only [own] using g1
    have g2' : Has x'.val n fun t => F t + partsAdd G n members.length q.blocks got (q.blocks.take (k.val + 1)) t := g2.congr fun t _ => by
      rw [tk, add_assoc]; congr 1
      unfold partsAdd
      rw [List.filter_append, List.map_append, List.sum_append, a1, a2, a3]
      congr 1
      by_cases c : (∀ i ∈ G q.blocks[k.val], i ∈ got.map (·.1)) ∧ (q.blocks[k.val] - 1) * n / members.length ≤ t ∧
          t < q.blocks[k.val] * n / members.length
      · rw [if_pos ⟨hw.2 c.1, c.2⟩, List.filter_cons_of_pos (by simpa using c)]
        simp only [List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, below_take hb.1 hk, owes]
        rfl
      · rw [if_neg fun h => c ⟨hw.1 h.1, h.2⟩, List.filter_cons_of_neg (by simpa using c)]; rfl
    subst ew
    show (if w = true then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, g1', ?_, g2'⟩
      rw [h2, tk, List.filter_append, List.filter_cons_of_neg (by simpa using hw.1 c)]; simp
    · rename_i c
      have : mi.val.length ≤ 255 := by
        have := congrArg List.length h2
        have := List.length_filter_le (fun b => decide ¬ ∀ i ∈ G b, i ∈ got.map (·.1)) (q.blocks.take k.val)
        simp at *; omega
      step as ⟨b', hb''⟩
      step as ⟨mi', hmi⟩
      refine ⟨_, rfl, g1', ?_, g2'⟩
      rw [hmi, nats_append, h2, tk, List.filter_append, List.filter_cons_of_pos (by simpa using fun h => c (hw.2 h))]
      simp [nats, hb'', ← eb, hb']
  · rintro it it' ⟨x, r, mi⟩ e ⟨h1, h2, h3⟩
    simp only [Coordinator.parts_loop1.body, e, bind_tc_ok]
    have t : q.blocks.take blk.len.val = q.blocks := List.take_of_length_le (by simp [lb])
    rw [t] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, rfl, h2, h3⟩
theorem parts_loop_same : @Coordinator.parts_loop2 = @Coordinator.parts_loop1 := rfl
end Refine.Gyre
