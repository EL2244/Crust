import Refine.Seed.Proof.Bridge.Games

/-! # A table read from bytes -/

namespace Refine.Seed.Bridge.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Classical
open Finset Refine.Seed.Proof Refine.Seed.Session.Proof Rust
attribute [local irreducible] rising

namespace Back

/-- Pieces of one width that a list holds in turn, laid side by side. -/
theorem pieces {α β : Type} (l : List β) (c : ℕ) (g : α → List β) : ∀ (xs : List α) (a : ℕ),
    (∀ k (hk : k < xs.length), g xs[k] = (l.drop (a + c * k)).take c) → xs.flatMap g = (l.drop a).take (c * xs.length)
  | [], _, _ => by simp
  | y :: xs, a, h => by
    have h0 : g y = (l.drop a).take c := h 0 (Nat.zero_lt_succ _)
    rw [List.flatMap_cons, h0, pieces l c g xs (a + c) fun k hk =>
      (h (k + 1) (Nat.succ_lt_succ hk)).trans (by rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm c]),
      List.length_cons, Nat.mul_succ, Nat.add_comm (c * _), List.take_add, List.drop_drop]

variable {st : setup.Setup}

theorem numbers_pts {l : List U16} (hr : l.Pairwise (·.val < ·.val)) (hb : ∀ x ∈ l, x.val < 3329) : nats l = numbers (pts l) := by
  have e : rising (pts l) = l.map pt := rising_eq
    (List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb' h => by rwa [pt_val (hb _ ha), pt_val (hb _ hb')]) hr))
    fun j => List.mem_toFinset.symm
  rw [numbers, e, List.map_map]
  exact List.map_congr_left fun x hx => (pt_val (hb x hx)).symm

variable (st) in
/-- The machine's table that a head, ciphertexts c and the values l of each row hold. -/
noncomputable def made (hd : table.Head) (c : List ℕ) (l : Session.Rows st → List F) : Bridge.Made st :=
  let D := pts hd.dealers.val
  let L := pts hd.helpers.val
  let place (j h : F) := (rising ((model st).committee () \ D)).idxOf j * #L + (rising L).idxOf h
  { s := (), run := (dig hd.run, ∅), dealers := D, listed := L, coin := fun i => (fvs hd.coin.val).getD i.val 0
    capsule := fun j h => some ((c.drop (1568 * place j h)).take 1568)
    entry := fun v j h =>
      let m := padLen st.plan (v.val + 1)
      let k := (rising D).idxOf j
      if h = 0 then (if k < st.t.val then 0 else (pairOf _ ((l v).drop (21 * #D + m * (k - st.t.val)))).1,
        fun i => (l v).getD (21 * k + i.val) 0)
      else pairOf _ (((l v).drop (21 * #D + m * (#D - st.t.val) + (m + 21) * place j h)).take (m + 21)) }

variable {hd : table.Head} {c : List ℕ} {l : Session.Rows st → List F} (hs : SetupOk st) (hh : HeadOk st hd)
include hs hh

theorem names : TableRead.Names (made st hd c l) hd := by
  obtain ⟨sd, -, sh⟩ := Model.small hs hh
  have d := numbers_pts hh.1 sd
  refine ⟨rfl, d, ?_, numbers_pts hh.2.2.2.1 sh, is_iff.2 ⟨hh.2.2.2.2.2.2.2.2, ?_⟩⟩
  · rw [hh.2.2.1, d]; exact (numbers_others hs.2.1 _).symm
  · have e : (fvs hd.coin.val).length = 246 := by rw [fvs, List.length_map]; exact hh.2.2.2.2.2.2.2.1
    apply List.ext_getElem (e.trans (coin_length _).symm)
    intro i h1 h2
    exact ((List.getElem_ofFn (f := fun i : Fin 246 => (fvs hd.coin.val).getD i.val 0) h2).trans
      (List.getD_eq_getElem _ _ h1)).symm

omit hs hh in
theorem place_lt {A B : List F} {j h : F} (hj : j ∈ A) (hh : h ∈ B) : A.idxOf j * B.length + B.idxOf h + 1 ≤ A.length * B.length :=
  calc _ ≤ (A.idxOf j + 1) * B.length := by have := List.idxOf_lt_length_of_mem hh; rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (List.idxOf_lt_length_of_mem hj)

theorem formed (hc : c.length = 1568 * hd.missing.val.length * hd.helpers.val.length) : Formed (made st hd c l) := by
  have hn := names (c := c) (l := l) hs hh
  have sub : ∀ {a : List U16}, (∀ j ∈ a, 1 ≤ j.val ∧ j.val ≤ st.n.val) → pts a ⊆ (model st).committee () := fun h j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact Play.party_mem hs (h x hx).1 (h x hx).2
  have c1 := TableRead.count_of hn.dealers
  have c2 := TableRead.count_of hn.missing
  have c3 := TableRead.count_of hn.helpers
  refine ⟨sub hh.2.1, sub hh.2.2.2.2.1, c1 ▸ hh.2.2.2.2.2.1, ?_, fun v j hj => ?_, fun j hj h hl => ⟨_, rfl, ?_⟩⟩
  · have e : hd.helpers.val.length = if hd.missing.val.length = 0 then 0 else 2 * st.f.val + 1 := hh.2.2.2.2.2.2.1
    rw [← c3, e, c2]
    exact if_congr card_eq_zero rfl rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_toFinset.1 hj)
    refine (congrArg Prod.fst (if_pos rfl)).trans (if_pos ?_)
    have := (rising_rises (made st hd c l).dealers).nodup.idxOf_getElem k (by omega)
    exact lt_of_eq_of_lt this (by omega)
  · have := Nat.mul_le_mul_left 1568 (place_lt (mem_rising.2 hj) (mem_rising.2 hl))
    rw [rising_length, rising_length, ← Nat.mul_assoc, ← c2, Nat.mul_add,
      ← show c.length = 1568 * hd.missing.val.length * #(made st hd c l).listed from c3 ▸ hc] at this
    refine List.length_take_of_le ?_
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le' this

theorem capsules (hc : c.length = 1568 * hd.missing.val.length * hd.helpers.val.length) :
    Session.capsuleBytes (made st hd c l) = c := by
  have hn := names (c := c) (l := l) hs hh
  rw [Session.capsuleBytes, pieces c (1568 * #(made st hd c l).listed) _ _ 0 fun k hk => ?_, List.drop_zero,
    List.take_of_length_le]
  · rw [rising_length, ← TableRead.count_of hn.missing, ← TableRead.count_of hn.helpers, hc]
    exact le_of_eq (by ring)
  · rw [pieces c 1568 _ _ (0 + 1568 * #(made st hd c l).listed * k) fun i hi => ?_, rising_length]
    show (c.drop (1568 * ((rising (others (made st hd c l))).idxOf _ * #(made st hd c l).listed +
      (rising (made st hd c l).listed).idxOf _))).take 1568 = _
    rw [(rising_rises _).nodup.idxOf_getElem k hk, (rising_rises _).nodup.idxOf_getElem i hi]
    congr 2; ring

theorem leaf (v : Session.Rows st) (hl : (l v).length = leafLen st hd (v.val + 1)) : leafList (made st hd c l) v = l v := by
  have hn := names (c := c) (l := l) hs hh
  have hT : st.t.val ≤ #(made st hd c l).dealers := TableRead.count_of hn.dealers ▸ hh.2.2.2.2.2.1
  have listed : (made st hd c l).listed ⊆ (model st).committee () := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact Play.party_mem hs (hh.2.2.2.2.1 x hx).1 (hh.2.2.2.2.1 x hx).2
  have ge := pad_ge st.plan (v.val + 1)
  rw [leafLen, ownLen, show hd.dealers.length = _ from TableRead.count_of hn.dealers,
    show hd.missing.length = _ from TableRead.count_of hn.missing,
    show hd.helpers.length = _ from TableRead.count_of hn.helpers] at hl
  have entry : ∀ j h, (made st hd c l).entry v j h =
      if h = 0 then (if (rising (made st hd c l).dealers).idxOf j < st.t.val then 0 else
        (pairOf _ ((l v).drop (21 * #(made st hd c l).dealers + padLen st.plan (v.val + 1) *
          ((rising (made st hd c l).dealers).idxOf j - st.t.val)))).1,
        fun i => (l v).getD (21 * (rising (made st hd c l).dealers).idxOf j + i.val) 0)
      else pairOf _ (((l v).drop (21 * #(made st hd c l).dealers + padLen st.plan (v.val + 1) *
        (#(made st hd c l).dealers - st.t.val) + (padLen st.plan (v.val + 1) + 21) *
        ((rising (others (made st hd c l))).idxOf j * #(made st hd c l).listed + (rising (made st hd c l).listed).idxOf h))).take
        (padLen st.plan (v.val + 1) + 21)) := fun _ _ => rfl
  generalize made st hd c l = t at *
  generalize hm : padLen st.plan (v.val + 1) = m at *
  have tl : 21 + (model st).t v = m := by show 21 + (padLen st.plan (v.val + 1) - 21) = m; omega
  rw [TableRead.leaf_eq, pieces (l v) 21 _ _ 0 fun k hk => ?_, pieces (l v) m _ _ (21 * #t.dealers) fun k hk => ?_,
    pieces (l v) ((m + 21) * #t.listed) _ _ (21 * #t.dealers + m * (#t.dealers - st.t.val)) fun k hk => ?_]
  · rw [List.length_drop, rising_length, rising_length, List.drop_zero, ← List.drop_drop, ← List.take_add,
      List.take_of_length_le (l := (l v).drop _) (by rw [List.length_drop, hl]; exact le_of_eq (by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring)), List.take_append_drop]
  · rw [pieces (l v) (m + 21) _ _ (21 * #t.dealers + m * (#t.dealers - st.t.val) + (m + 21) * #t.listed * k) fun i hi => ?_,
      rising_length]
    have ne : (rising t.listed)[i] ≠ 0 := fun e => by
      have := ((mem_committee hs.2.1).1 (listed (mem_rising.1 (List.getElem_mem hi)))).1
      rw [e] at this
      exact absurd this (by decide)
    have fit := Nat.mul_le_mul_left (m + 21) (place_lt (List.getElem_mem hk) (List.getElem_mem hi))
    rw [(rising_rises _).nodup.idxOf_getElem k hk, (rising_rises _).nodup.idxOf_getElem i hi, rising_length, rising_length,
      ← Nat.mul_assoc, Nat.mul_succ] at fit
    rw [entry, if_neg ne, (rising_rises _).nodup.idxOf_getElem k hk, (rising_rises _).nodup.idxOf_getElem i hi,
      show 21 * #t.dealers + m * (#t.dealers - st.t.val) + (m + 21) * #t.listed * k + (m + 21) * i =
        21 * #t.dealers + m * (#t.dealers - st.t.val) + (m + 21) * (k * #t.listed + i) by ring]
    exact Model.flat_pairOf _ (by rw [List.length_take_of_le (by rw [List.length_drop]; omega)]; omega)
  · have hk' : st.t.val + k < (rising t.dealers).length := by rw [List.length_drop] at hk; omega
    have fit : m * (k + 1) ≤ m * (#t.dealers - st.t.val) :=
      Nat.mul_le_mul_left _ (by rw [rising_length] at hk'; omega)
    rw [Nat.mul_succ] at fit
    rw [List.getElem_drop, entry, if_pos rfl, (rising_rises _).nodup.idxOf_getElem _ hk', if_neg (by omega),
      Nat.add_sub_cancel_left]
    exact (Model.padList_pairOf _ (by rw [List.length_drop]; omega)).trans (by rw [tl])
  · have fit : 21 * (k + 1) ≤ 21 * #t.dealers := Nat.mul_le_mul_left _ (by rw [rising_length] at hk; omega)
    rw [entry, if_pos rfl, (rising_rises _).nodup.idxOf_getElem k hk, Nat.zero_add]
    exact ofFn_getD _ _ 21 (by omega)

end Back

theorem from_bytes [varve.Ext] : FromBytes := by
  intro H hH st root b hs hb
  obtain ⟨r, ran, ha⟩ := spec_imp_exists (accepted_bytes _ hH st root b hs hb)
  have read := (reading _ hH).2 st root b hs hb
  rw [ran] at read ⊢
  obtain ⟨e, more⟩ := (spec_ok _).1 read
  refine ret fun x hx => ⟨ha x hx, ?_⟩
  obtain ⟨hh, len⟩ := ha x hx
  obtain ⟨⟨sid, ids⟩, us, tree⟩ := more x hx
  rw [Option.mem_def.1 hx, Option.map_some, Refine.Seed.tableOf] at e
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e.symm
  obtain ⟨⟨fit, ec⟩, e⟩ := Parse.ite_some e
  obtain ⟨⟨rs, stop⟩, er, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨-, e⟩ := Parse.ite_some e
  obtain ⟨rfl, e1, e2⟩ : h = headView x.head ∧ _ = nats x.capsules.val ∧
      rs.map (·.2) = x.rows.val.map fun rw => nats rw.values.val := by
    simpa only [Option.some.injEq, Prod.mk.injEq] using e
  obtain ⟨q1, q2, -⟩ := (Trees.rowsFrom_iff _ _ (nats_lt _) _ _ _ _ _ (by rw [Rust.nats_length]; exact fit)).1 er
  obtain ⟨l545, -, dc⟩ := Parse.headOf_digs st _ _ eh
  have count : x.rows.val.length = rowsOf st.plan := by simpa using congrArg List.length us
  have lr : rs.length = rowsOf st.plan := by simpa using congrArg List.length q1
  have lt : ∀ v : Session.Rows st, v.val < x.rows.val.length := fun v => (row_lt hs.2.2.2.2 v).trans_eq count.symm
  have lc : (nats x.capsules.val).length = 1568 * x.head.missing.val.length * x.head.helpers.val.length :=
    (Rust.nats_length _).trans len
  have row : ∀ v : Session.Rows st, (x.rows.val[v.val]'(lt v)).u.val = v.val + 1 ∧
      Reduced (x.rows.val[v.val]'(lt v)).values.val ∧
      (x.rows.val[v.val]'(lt v)).values.val.length = leafLen st x.head (v.val + 1) := fun v => by
    have l1 : v.val < rs.length := (row_lt hs.2.2.2.2 v).trans_eq lr.symm
    have a1 := congrArg (·[v.val]?) us
    have a2 := congrArg (·[v.val]?) q1
    have a3 := congrArg (·[v.val]?) e2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lt v), List.getElem?_eq_getElem l1, Option.map_some,
      List.getElem?_range' (row_lt hs.2.2.2.2 v), Option.some.injEq] at a1 a2 a3
    obtain ⟨w1, w2⟩ := q2 _ (List.getElem_mem l1)
    rw [a3] at w1 w2
    refine ⟨by omega, fun y hy => w2 _ (List.mem_map_of_mem hy), ?_⟩
    rw [a2, Rust.nats_length, show 1 + 1 * v.val = v.val + 1 by omega] at w1
    simpa only [headView, Rust.nats_length, leafLen, ownLen] using w1
  let l (v : Session.Rows st) := fvs (x.rows.val[v.val]'(lt v)).values.val
  have hn := Back.names (c := nats x.capsules.val) (l := l) hs hh
  have caps := Back.capsules (l := l) hs hh lc
  have rows : x.rows.val.map (fun x => (x.u.val, Session.words x.values)) =
      (Session.rows st).map fun v => (v.val + 1, residues (leafList (Back.made st x.head (nats x.capsules.val) l) v)) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_map, count, rows_length hs.2.2.2.2])
    intro k h1 h2
    rw [List.length_map] at h2
    obtain ⟨v, rfl⟩ : ∃ v : Session.Rows st, v.val = k := ⟨⟨k, by simpa [Session.rows] using h2⟩, rfl⟩
    obtain ⟨r1, r2, r3⟩ := row v
    rw [List.getElem_map, List.getElem_map, (Params.rows_at v).2,
      Back.leaf hs hh v (by rw [← r3]; exact List.length_map _), r1]
    exact congrArg _ (is_iff.2 ⟨r2, rfl⟩)
  refine ⟨Back.made st x.head (nats x.capsules.val) l, Back.formed hs hh lc, ?_, ⟨caps.symm, ids⟩, rows, ?_⟩
  · have ed : dig x.head.capsules = H.capsules (nats x.capsules.val) := by
      rw [← e1, ec, Parse.dig_of_take _ _ dc.symm (by rw [List.length_drop, l545])]
      funext i
      have := i.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take_of_lt (show 497 + i.val < 545 by omega)]
    rw [Session.headOf, caps, sid, ed, Session.words, Session.words, Session.words, Session.words,
      hn.dealers, hn.missing, hn.helpers,
      show nats x.head.coin.val = _ from hn.coin]
    rfl
  · have := congrArg (List.map fun p : ℕ × List ℕ => H.leaf (dig x.head.run) (p.1 % 2 ^ 32) (pack12 p.2)) rows
    rw [List.map_map, List.map_map] at this
    rw [tree]
    refine congrArg _ (this.trans (List.map_congr_left fun v _ => ?_))
    have := row_lt hs.2.2.2.2 v
    have := rows_le hs.2.2.2.2
    show H.leaf _ ((v.val + 1) % 2 ^ 32) _ = _
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl

end Refine.Seed.Bridge.Proof
