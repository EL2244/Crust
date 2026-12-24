import Gyre.Party.Proof.ReplayRound
/-! # Naming: the replay names no honest member -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {w : World} {d : Lead} {i j : ℕ} {M : Plan Two} {a : Answers}

theorem fair_after {l : List ℕ} (h : d.book.Fair w.C w.x) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ∈ w.C) : (d.name l).book.Fair w.C w.x :=
  ⟨⟨(marks_length ..).trans h.1.1, h.1.2⟩, fun i hi hC => (marks_other _ _ fun j hj e => hC (by
    have := (mem_upTo.1 hi).1; have := (hl j hj).1
    rw [show i = j by omega]; exact (hl j hj).2)).trans (h.2.1 i hi hC), h.2.2⟩
theorem deal_congr {O : Oracles} {B : Batch} {seed : Bytes} {s s' : List Bytes} (hl : s.length = s'.length)
    (h : ∀ k (h1 : k < B.listed.length) (h2 : k < s.length), B.listed[k] ≠ i → s[k] = s'[k]) : B.deal O i seed s = B.deal O i seed s' := by
  unfold Batch.deal
  extract_lets key streams p dg p' dg'
  obtain e : p = p' := List.ext_getElem (by simp [p, p', hl]) fun k h1 h2 => by
    simp only [p, p', List.getElem_map, List.getElem_zip]
    split
    · rfl
    · rw [h k _ _ ‹_›]
  simp only [dg, dg', e]
/-- The seals from which the coordinator deals again. -/
def sealsAgain (O : Oracles) (d : Lead) (j : ℕ) (seed : Bytes) : List Bytes := d.batch.listed.mapIdx fun n l =>
  if (l, j) ∈ d.batch.objections then d.batch.fresh O seed j l else cut (d.seals.getD (d.members.idxOf j) []) (n * sealBytes) sealBytes
theorem dealtAgain_some {O : Oracles} (hj : j ∈ d.members) {y} (h : d.dealtAgain O a (d.members.idxOf j) = some y) :
    ∃ b, (j, b) ∈ a ∧ y.1 = b.tail ∧ y.2 = d.batch.deal O j y.1 (sealsAgain O d j y.1) ∧ d.dealtAgain O [(j, b)] (d.members.idxOf j) = some y := by
  unfold Lead.dealtAgain at h ⊢
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hj), List.getElem_idxOf] at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨j', b⟩, h1, h2⟩ := h
  have p := List.find?_some h1
  obtain rfl : j' = j := (of_decide_eq_true p).1
  refine ⟨b, List.mem_of_find?_eq_some h1, ?_, ?_, _, List.find?_cons_of_pos p, h2⟩ <;> split at h2 <;> cases h2 <;> rfl
section
variable (hw : w.Fine) (t : w.Takes d M a) (hm : d.mode = .seeds) (l : w.Logged d)
include hw t hm l
theorem again_honest (hj : j ∈ d.members) (hC : j ∉ w.C) {n} (nt : w.Notes d j n) {b} (hb : (j, b) ∈ a) :
    d.dealtAgain w.O a (d.members.idxOf j) = some ((w.cast d.batch).seed w.O j, (w.cast d.batch).deal w.O j) := by
  have gd := (t.good _ hb hC).2
  rw [hm] at gd
  obtain rfl : b = 6 :: (w.cast d.batch).seed w.O j := gd
  obtain ⟨h1, h2, -⟩ := l.honest j hj hC
  have f := t.sorted.toFirm
  have dl : d.batch.deal w.O j ((w.cast d.batch).seed w.O j) (sealsAgain w.O d j ((w.cast d.batch).seed w.O j)) = (w.cast d.batch).deal w.O j :=
    deal_congr (by simp [sealsAgain, Batch.seals, World.cast]) fun k k1 k2 ne => by
      have := h2 _ (List.getElem_mem k1) ne
      rw [Lead.place, f.sane.nodup.idxOf_getElem] at this
      simp only [sealsAgain, List.getElem_mapIdx, Batch.seals, World.cast, List.getElem_map, if_neg ne, this, sealOf]
      split <;> simp only [*, if_true, if_false] <;> rfl
  unfold Lead.dealtAgain
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hj), List.getElem_idxOf]
  have fd : a.find? (fun x => x.1 = j ∧ x.2.head? = some 6 ∧ x.2.length = 33) = some (j, 6 :: (w.cast d.batch).seed w.O j) := by
    have ls : ((w.cast d.batch).seed w.O j).length = 32 := hw.whole.short.2.2.2.2.1 ..
    cases hy : a.find? fun x => x.1 = j ∧ x.2.head? = some 6 ∧ x.2.length = 33 with
    | none => simpa [ls] using List.find?_eq_none.1 hy _ hb
    | some y =>
      have p := List.find?_some hy
      rw [List.inj_on_of_nodup_map t.sorted.ans.1.nodup (List.mem_of_find?_eq_some hy) hb (of_decide_eq_true p).1]
  simp only [fd, Option.bind_eq_bind, Option.bind_some, List.tail_cons]
  exact (if_pos ⟨(congrArg Dealing.header dl).trans h1.symm, fun o e he y hy => ((nt 2 (by omega) y (by
    rw [recorded, Option.mem_def.1 he]; exact hy)).2.1 rfl o).symm⟩).trans (congrArg (fun x => some (_, x)) dl)
theorem replay_ends {n : ℕ → ℕ} (nt : ∀ i ∈ d.members, i ∉ w.C → w.Notes d i (n i))
    (hb : ∀ y ∈ a, y.1 ∈ w.C → w.Binds d y.1 y.2) : (d.replay w.O w.H w.E w.Ends a).2.book.Fair w.C w.x := by
  have f := t.sorted.toFirm
  obtain ⟨e0, -, -, -, hB⟩ := f.start
  have F : Fit w.O (w.cast d.batch) := fit_of hw (t.task ▸ f.valid) (t.task ▸ hB)
  unfold Lead.replay
  extract_lets L e
  have zp : d.members.zip L = d.members.map fun j => (j, d.dealtAgain w.O a (d.members.idxOf j)) :=
    List.ext_getElem (by simp [L]) fun k h1 h2 => by simp [L, f.members.nodup.idxOf_getElem]
  have fe : e.book.Fair w.C w.x := List.foldlRecOn (motive := fun e : Lead => e.book.Fair w.C w.x) _ _ t.fair fun c h y hy => by
    rw [zp] at hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    split; · exact h
    unfold Lead.missed
    split
    · rename_i q m
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
      exact fair_after h fun j' e => by
        rw [List.mem_singleton.1 e]
        exact ⟨(f.entry (f.members.2 _ hj)).1, by_contra fun hC => q (by rw [again_honest hw t hm l hj hC (nt _ hj hC) hz]; rfl)⟩
    · split
      exacts [h, ⟨⟨h.1.1, List.length_set.trans h.1.2.1, h.1.2.2⟩, h.2⟩]
  show (if _ then e else _ : Lead).book.Fair w.C w.x
  split
  · exact fe
  rename_i all
  refine fair_after fe fun i hi' => ?_
  rw [zp] at hi'
  obtain ⟨_, hi, rfl⟩ := List.mem_map.1 hi'
  clear hi'
  obtain ⟨hi', q⟩ := List.mem_filter.1 hi
  clear hi
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
  clear hi'
  refine ⟨(f.entry (f.members.2 _ hi)).1, by_contra fun hC : i ∉ w.C => ?_⟩
  obtain ⟨y, hy, q⟩ := of_decide_eq_true q
  obtain ⟨b, hb', -⟩ := dealtAgain_some hi hy
  cases (again_honest hw t hm l hi hC (nt _ hi hC) hb').symm.trans hy
  refine q ?_
  dsimp only
  generalize hg : List.map _ (List.map _ d.members) = got
  have some' (j) (hj : j ∈ d.members) : ∃ y, d.dealtAgain w.O a (d.members.idxOf j) = some y ∧
      got.getD (d.members.idxOf j) [] = w.O.dealtKey y.1 d.batch.sid j i := by
    have ix := List.idxOf_lt_length_of_mem hj
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun c : d.dealtAgain w.O a (d.members.idxOf j) = none =>
      all (List.mem_map.2 ⟨_, List.mem_range.2 ix, c⟩)
    exact ⟨y, hy, by rw [← hg, List.getD_eq_getElem _ _ (by simpa using ix)]; simp [hy]⟩
  have li := f.members.2 i hi
  have bind (j) (hj : j ∈ d.members) (jC : j ∈ w.C) {y} (hy : d.dealtAgain w.O a (d.members.idxOf j) = some y) :
      y.2 = d.batch.deal w.O j y.1 (sealsAgain w.O d j y.1) ∧ d.brought j i = y.2.parcels.getD (d.place i) [] ∧ w.OpensAt d j i :=
    let ⟨b, h1, _, h3, h4⟩ := dealtAgain_some hj hy
    ⟨h3, hb _ h1 jC y h4 i hi hC⟩
  have keys : w.Keys d i got := ⟨by simp [← hg], fun j hj ne => by
    obtain ⟨y, hy, e⟩ := some' j hj
    simp only [e]
    refine ⟨(hw.whole.short.2.2.2.2.2.1 ..).1, ?_⟩
    by_cases jC : j ∈ w.C
    swap
    · obtain ⟨b, hb', -⟩ := dealtAgain_some hj hy
      cases (again_honest hw t hm l hj jC (nt _ hj jC) hb').symm.trans hy
      exact ⟨by rw [(l.honest j hj jC).2.2 i hi ne.symm]; exact (F.named li ne.symm).symm, fun _ => rfl⟩
    obtain ⟨b1, b2, -⟩ := bind j hj jC hy
    refine ⟨?_, fun c => absurd jC c⟩
    have ix := List.idxOf_lt_length_of_mem li
    rw [b2, b1, Lead.place, List.getD_eq_getElem _ _ (by simpa [Batch.deal, sealsAgain] using ix)]
    simp only [Batch.deal, List.getElem_map, List.getElem_zip, List.getElem_idxOf, if_neg ne.symm]
    refine (cut_mid _ _ _ ?_ (F.name ..).symm).symm
    simp only [sealsAgain, List.getElem_mapIdx, List.getElem_idxOf]
    split
    · obtain ⟨ct, s, e, hc⟩ := hw.whole.wraps (d.batch.spare.getD (d.batch.listed.idxOf i) []) (w.O.spareCoins y.1 d.batch.sid j i) (F.spare i li)
        (hw.whole.short.2.2.2.2.2.1 ..).2.2.1
      rw [Batch.fresh, e]
      simp [Batch.seal, xor, hc, F.mask, (hw.whole.short.2.2.2.2.2.1 ..).1]
    · obtain ⟨-, -, t1, t2⟩ := t.sorted.toOpen.tested (by rw [hm]; nofun)
      have jx := List.idxOf_lt_length_of_mem hj
      have := t2 _ (List.getElem_mem (t1 ▸ jx))
      have : (d.batch.listed.idxOf i + 1) * sealBytes ≤ d.batch.listed.length * sealBytes := Nat.mul_le_mul_right _ ix
      rw [List.getD_eq_getElem _ _ (t1 ▸ jx), cut, List.length_take, List.length_drop]
      simp only [sealBytes] at *
      omega⟩
  have opens : w.Opens d i := fun j hj jC => let ⟨_, hy, _⟩ := some' j hj; (bind j hj jC hy).2.2
  unfold Lead.Faithful
  rw [t.task]
  generalize d.log.length - 3 = m
  suffices k : let s := (List.range' 1 m).foldl _ (True, _); s.1 ∧ s.2 = w.again d i got m from k.1
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, again_succ, add_comm 1, one_mul]
    dsimp only at ih ⊢
    refine ⟨⟨ih.1, fun e he y hy => ?_⟩, by rw [← ih.2]; rfl⟩
    rw [ih.2]
    exact (nt i hi hC (m + 1) (by omega) y (by rw [recorded, Option.mem_def.1 he]; exact hy)).2.2 got keys opens
end
end Gyre.Party.Naming
