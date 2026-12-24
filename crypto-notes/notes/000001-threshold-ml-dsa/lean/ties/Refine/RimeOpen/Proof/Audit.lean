import Refine.RimeOpen.Proof.Cells
import Refine.Rime.Proof.SessionBase
import Refine.RimeOpen.Proof.Spread
/-! # audit.rs: the values of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Rime.Tie.Sess
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
variable (hX : Computes φ O) (h : Keyed O y g) {b s : U16} {i : Fin ℓ.n} {S : SignerSet (G φ κ)}
include h
theorem nonces_spec : audit.nonces y ⦃ n => n.val = ℓ.K + 4 ⦄ := by
  unfold audit.nonces audit.AUDITS
  have := line_sizes ℓ h.row.mem
  have ha : y.row.attempts.val ≤ 125 := by rw [h.row.attempts]; omega
  step as ⟨n, hn⟩
  rw [hn, h.row.attempts]
omit h X in
theorem cm_take (gid : Dig) (sd : Seed) : (cmBytes O gid i S sd).take 64 = (hs O (.cm gid i S sd)).1.bytes := by
  rw [cmBytes, first, cut_take _ (by omega)]; rfl
omit h X in
theorem hs_ns (gid : Dig) (i : Fin ℓ.n) (k : Index ℓ) (x : Seed) : hs O (.ns gid i k x) =
    let o := O.shake256 (frame "rime/open-65/nonce-seed" [gid.bytes, le16 (number (G := G φ κ) i), le16 k, x.bytes])
    (o.cut 0 64, o.cut 64 32, o.cut 96 64) := rfl
omit h X in
theorem hs_cs (gid : Dig) (i : Fin ℓ.n) (k : Index ℓ) (x : Seed) : hs O (.cs gid i k x) =
    let o := O.shake256 (frame "rime/open-65/coin-seed" [gid.bytes, le16 (number (G := G φ κ) i), le16 k, x.bytes])
    (o.cut 0 64, o.cut 64 8) := rfl
omit h X in
theorem hs_floor (ct : Dig) (i : Fin ℓ.n) (k : Index ℓ) : hs O (.floor ct i k) =
    (O.shake256 (frame "rime/open-65/excuse" [ct.bytes, le16 (number (G := G φ κ) i), le16 k])).cut 0 8 := rfl
omit h X in
theorem wrap_bytes (o : Stream) (a t : ℕ) (hb : bits t ≤ 25) : wrapBytes (o.wrap t a) = (o.cut a (192 * bits t)).bytes := by
  rw [wrapBytes, ← bitPack_field (n := 192) hb (o.cut a (192 * bits t)).bytes (by rw [length_B]; ring)]
  refine congrArg (bitPack (bits t)) (funext fun i => ?_)
  rw [Stream.wrap, ZMod.val_natCast, Nat.mod_eq_of_lt (field_lt ..)]
  refine field_congr (n := 192) hb i.isLt fun p hp => ?_
  rw [streamOf, Nat.zero_add, getD_B (o.cut a (192 * bits t)) ⟨p, by rw [Nat.mul_comm]; exact hp⟩]; rfl
omit h X in
theorem index_of_spec (l : Slice Usize) (c : Usize) : sets.index_of l c ⦃ r => r.val = (nats l.val).idxOf c.val ⦄ := by
  unfold sets.index_of sets.index_of_loop
  refine find_loop (nats l.val) c.val _ fun a => ?_
  unfold sets.index_of_loop.body
  dsimp only
  by_cases h : a.val < l.val.length
  · rw [if_pos (by scalar_tac)]
    refine spec_bind (slice_index l a h) fun x hx => ?_
    have hx' : (nats l.val)[a.val]! = x.val := by rw [nats_get, hx]
    by_cases e : x = c
    · rw [if_neg (by simp [e]), spec_ok, if_neg (by simp [hx', e])]
    · rw [if_pos (by simpa using e)]
      step as ⟨b, hb⟩
      rw [if_pos ⟨by simpa using h, by rw [hx']; exact fun z => e (UScalar.eq_of_val_eq z)⟩]; exact ⟨_, rfl, hb⟩
  · rw [if_neg (by scalar_tac), spec_ok, if_neg (by simp [h])]
omit h X in
theorem erase_step {α : Type} (l : List α) (at' k : ℕ) (hk : k < l.length) :
    (if k + 1 ≤ at' then l.take (k + 1) else l.take at' ++ (l.take (k + 1)).drop (at' + 1)) =
      (if k ≤ at' then l.take k else l.take at' ++ (l.take k).drop (at' + 1)) ++ (if k = at' then [] else [l[k]]) := by
  have e : l.take (k + 1) = l.take k ++ [l[k]] := by rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have lk : (l.take k).length = k := by simp; omega
  rw [e]
  by_cases h1 : k + 1 ≤ at'
  · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : k = at'
    · subst h2
      rw [if_pos le_rfl, if_pos rfl, List.append_nil, List.drop_of_length_le (by simp [lk]), List.append_nil]
    · rw [if_neg (by omega), if_neg h2, List.drop_append_of_le_length (by omega), List.append_assoc]
omit h X in
theorem without_spec (l : Slice Usize) (at' : Usize) : audit.without l at' ⦃ r => r.val = l.val.eraseIdx at'.val ⦄ := by
  unfold audit.without audit.without_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => x.val = if k ≤ at'.val then l.val.take k else
    l.val.take at'.val ++ (l.val.take k).drop (at'.val + 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hb : audit.without_loop.body l at' it x = (if (i != at') = true then do
        let v ← l.index_usize i; let out1 ← x.push v; ok (ControlFlow.cont (it', out1))
      else ok (ControlFlow.cont (it', x))) := by
      unfold audit.without_loop.body; rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok]
      rfl
    show (audit.without_loop.body l at' it x) ⦃ _ ⦄
    rw [hb]
    have hi' : i.val < l.val.length := by simpa using hi
    have st := erase_step l.val at'.val i.val hi'
    by_cases c : i = at'
    · subst c
      rw [if_neg (by simp)]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [st, ← hx, if_pos rfl, List.append_nil]
    · rw [if_pos (by simpa using c)]
      refine spec_bind (slice_index l i hi') fun a ha => ?_
      have hxl : x.val.length ≤ i.val := by
        rw [hx]; split
        · simp only [List.length_take]; omega
        · simp only [List.length_append, List.length_take, List.length_drop]; omega
      have : l.val.length ≤ Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec x a (by omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy, st, ← hx, if_neg (fun z => c (UScalar.eq_of_val_eq z)), ha, getElem!_pos l.val i.val hi']
  · intro it it' x e hx
    unfold audit.without_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hx]
    simp only [Slice.len_val, Slice.length] at *
    split
    · rw [List.take_of_length_le (by omega), List.eraseIdx_of_length_le (by omega)]
    · rw [List.take_of_length_le le_rfl, List.eraseIdx_eq_take_drop_succ]
omit h X in
theorem others_spec (count : Usize) (l : Slice Usize) :
    audit.others count l ⦃ r => nats r.val = (List.range count.val).filter (· ∉ nats l.val) ⦄ := by
  unfold audit.others audit.others_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => nats x.val = (List.range k).filter (· ∉ nats l.val) ∧ x.val.length ≤ k)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro i it it' x hi e ⟨hx, hxl⟩
    have hb : audit.others_loop.body l it x = (do
        let a ← sets.index_of l i
        if a = l.len then do let out1 ← x.push i; ok (ControlFlow.cont (it', out1))
        else ok (ControlFlow.cont (it', x))) := by
      unfold audit.others_loop.body; rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok]
      rfl
    show (audit.others_loop.body l it x) ⦃ _ ⦄
    rw [hb]
    refine spec_bind (index_of_spec l i) fun a ha => ?_
    have hn : (nats l.val).length = l.val.length := by simp [nats]
    have iff : a = l.len ↔ i.val ∉ nats l.val := by
      constructor
      · intro z m; have := List.idxOf_lt_length_iff.2 m; rw [← ha, hn, z] at this; simp at this
      · intro z; exact UScalar.eq_of_val_eq (by rw [ha, List.idxOf_eq_length z, hn]; simp)
    by_cases c : i.val ∈ nats l.val
    · rw [if_neg (fun z => iff.1 z c)]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [hx, List.range_succ, List.filter_append]; simp [c]
    · rw [if_pos (iff.2 c)]
      have : i.val < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec x i (by omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_, by rw [hy]; simp; omega⟩
      rw [hy, nats_append, hx, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa using c)]; rfl
  · intro it it' x e ⟨hx, _⟩
    have hb : audit.others_loop.body l it x = ok (ControlFlow.done x) := by
      unfold audit.others_loop.body; rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok]
      rfl
    show (audit.others_loop.body l it x) ⦃ _ ⦄
    rw [hb]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
omit h X in
theorem cut_160 (o : Stream) : (o.cut 0 160).bytes = (o.cut 0 64).bytes ++ (o.cut 64 32).bytes ++ (o.cut 96 64).bytes := by
  have e1 := cut_add o 0 64 96; have e2 := cut_add o 64 32 64
  simp only [Nat.reduceAdd, Nat.zero_add] at e1 e2
  rw [e1, e2, List.append_assoc]
omit h X in
theorem cut_72 (o : Stream) : (o.cut 0 72).bytes = (o.cut 0 64).bytes ++ (o.cut 64 8).bytes := by
  have e1 := cut_add o 0 64 8
  simp only [Nat.reduceAdd, Nat.zero_add] at e1
  exact e1
omit h X in
theorem flat_len {ι : Type} (l : List ι) (f : ι → Bytes) (c : ℕ) (hf : ∀ x, (f x).length = c) :
    (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring
omit h X in
theorem digests_length (l : Digests ℓ) : (listBytes l).length = 128 * (ℓ.K + 4) := by
  rw [listBytes, flat_len _ _ 128 (fun x => by simp [B.bytes]), List.length_ofFn]
omit h X in
/-- The list after m of the four audits. -/
def leftAt (K : ℕ) (pick : Key) (m : ℕ) : List (Fin (K + 4)) :=
  (List.range m).foldl (fun idx m => idx.eraseIdx (Rime.le (B.slice (4 * m) 4 pick) % idx.length)) (List.finRange (K + 4))
omit h X in
theorem leftAt_succ (K : ℕ) (pick : Key) (m : ℕ) : leftAt K pick (m + 1) =
    (leftAt K pick m).eraseIdx (Rime.le (B.slice (4 * m) 4 pick) % (leftAt K pick m).length) := by
  simp only [leftAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
omit h X in
theorem leftAt_facts (K : ℕ) (pick : Key) : ∀ m ≤ 4, (leftAt K pick m).length = K + 4 - m ∧ (leftAt K pick m).Nodup
  | 0, _ => ⟨by simp [leftAt], by simpa [leftAt] using List.nodup_finRange _⟩
  | m + 1, hm => by
    obtain ⟨a, b⟩ := leftAt_facts K pick m (by omega)
    rw [leftAt_succ]
    exact ⟨by rw [List.length_eraseIdx_of_lt (Nat.mod_lt _ (by omega)), a]; omega, b.sublist (List.eraseIdx_sublist ..)⟩
omit h X in
theorem left_length (K : ℕ) (pick : Key) : (left K pick).length = K := by
  exact (leftAt_facts K pick 4 le_rfl).1
omit h in
theorem audited_spec (n : Usize) (hn : n.val = ℓ.K + 4) (hK : ℓ.K ≤ 125) (l : Slice Usize) {pick : Key} (hl : AreLive l.val ℓ.K pick) :
    audit.others n l ⦃ r => nats r.val = (audited ℓ.K pick).map (·.val) ∧ r.val.length = 4 ⦄ := by
  refine spec_mono (others_spec n l) fun r hr => ?_
  have e : nats r.val = (audited ℓ.K pick).map (·.val) := by
    rw [hr, hn, hl, audited, ← List.map_coe_finRange_eq_range, List.filter_map]
    congr 1
    refine List.filter_congr fun j _ => ?_
    simp only [Function.comp_apply, List.mem_map_of_injective Fin.val_injective]
  refine ⟨e, ?_⟩
  have p := List.length_eq_length_filter_add (l := List.finRange (ℓ.K + 4)) (· ∈ left ℓ.K pick)
  have q : ((List.finRange (ℓ.K + 4)).filter (· ∈ left ℓ.K pick)).length = ℓ.K := by
    refine (List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (leftAt_facts ℓ.K pick 4 le_rfl).2).2 fun a => ?_)).trans (left_length ℓ.K pick)
    simp; rfl
  have u : r.val.length = (audited ℓ.K pick).length := by simpa [nats] using congrArg List.length e
  rw [u, audited]
  simp only [List.length_finRange, q, decide_not] at p ⊢
  omega
theorem live_spec (aud : Array U8 32#usize) : audit.live y aud ⦃ r => AreLive r.val ℓ.K (key aud) ⦄ := by
  have := line_sizes ℓ h.row.mem
  unfold audit.live
  refine spec_bind (nonces_spec h) fun n hn => ?_
  unfold audit.live_of audit.live_of_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (others_spec n _) fun l hl => ?_
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => nats x.val = (leftAt ℓ.K (key aud) k).map (·.val)) _ _ _ _
    (by simp [audit.AUDITS]) ?_ ?_ ?_
  · rw [hl, hn]; simp [leftAt, nats, List.map_coe_finRange_eq_range, List.length_eq_zero_iff.1 (Std.Array.empty Usize).property]
  · intro i it it' x hi e hx
    have h4 : i.val < 4 := by simpa [audit.AUDITS] using hi
    have lx : x.val.length = ℓ.K + 4 - i.val := by
      simpa [nats, (leftAt_facts ℓ.K (key aud) i.val h4.le).1] using congrArg List.length hx
    unfold audit.live_of_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨a0, e0⟩
    refine spec_bind (array_index aud a0 (by simp; omega)) fun b0 c0 => ?_
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    refine spec_bind (array_index aud a2 (by simp; omega)) fun b1 c1 => ?_
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    refine spec_bind (array_index aud a4 (by simp; omega)) fun b2 c2 => ?_
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    refine spec_bind (array_index aud a6 (by simp; omega)) fun b3 c3 => ?_
    step as ⟨m, hm⟩
    refine spec_bind (without_spec _ m) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have w : (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))).val =
        Rime.le (B.slice (4 * i.val) 4 (key aud)) := by
      rw [show ∀ v : U32, (UScalar.cast .Usize v).val = v.val from fun v => by scalar_tac, u32_from_le, le_number, key,
        slice_fixed (n := 32) _ aud.property (a := 4 * i.val) (m := 4) (by omega), ← bytes_drop, ← bytes_take]
      congr 2
      refine List.ext_getElem (by simp; omega) fun p h1 h2 => ?_
      have hp : p < 4 := by simpa using h1
      rw [List.getElem_take, List.getElem_drop, ← getElem!_pos aud.val _ (by simp; omega)]
      interval_cases p <;> simp only [Array.make, List.getElem_cons_zero, List.getElem_cons_succ, c0, c1, c2, c3, e0, e1, e2, e3, e4, e5, e6] <;> rfl
    rw [hz, deref_val, leftAt_succ, ← List.eraseIdx_map, ← hx, hm, w, (leftAt_facts ℓ.K (key aud) i.val h4.le).1, ← lx]
    simp [nats, List.eraseIdx_map]
  · intro it it' x e hx
    unfold audit.live_of_loop.body
    simp only [e, bind_tc_ok]
    rw [show audit.AUDITS.val = 4 by simp [audit.AUDITS]] at hx
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem live_pad_spec (stream : Slice U8) {sd : Seed} (hs' : bytes stream.val = cmBytes O g.gid i S sd) (l : Slice Usize) {pick : Key}
    (hl : AreLive l.val ℓ.K pick) : audit.live_pad y stream l ⦃ r => ∃ h : Dig,
      bytes r.val = h.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid i S sd)).2 (live ℓ.K pick m) ⦄ := by
  have := line_sizes ℓ h.row.mem; have := big
  obtain ⟨o, ho⟩ : ∃ o, o = O.shake256 (inputOpen (W := φ.world κ) (.cm g.gid i S sd)) := ⟨_, rfl⟩
  have hp (k : Index ℓ) : wrapBytes ((hs O (.cm g.gid i S sd)).2 k) = (o.cut (64 + 192 * bits ℓ.t * k) (192 * bits ℓ.t)).bytes :=
    ho ▸ wrap_bytes _ _ _ (by omega)
  have hs2 : bytes stream.val = (o.cut 0 (64 + 192 * bits ℓ.t * (ℓ.K + 4))).bytes := ho ▸ hs'
  have ls : stream.val.length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) := by rw [of_bytes hs2, length_B]
  have ll : l.val.length = ℓ.K := by simpa [nats, left_length] using congrArg List.length hl
  have lv (m : Fin ℓ.K) : (l.val[m.val]!).val = (live ℓ.K pick m).val := by
    have := m.isLt
    rw [← nats_get, hl, live, getElem!_pos _ _ (by simp [left_length]), List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [left_length]), Option.getD_some]
  unfold audit.live_pad
  refine spec_bind (part_len_open h.row) fun len hlen => ?_
  have bd (a : ℕ) (ha : a ≤ ℓ.K + 4) : len.val * a ≤ len.val * (ℓ.K + 4) ∧ len.val * (ℓ.K + 4) ≤ 192 * 13 * 129 :=
    ⟨Nat.mul_le_mul_left _ ha, by rw [hlen]; exact Nat.mul_le_mul (by omega) (by omega)⟩
  rw [← hlen] at ls hs2 hp
  have b0 := bd l.len.val (by simp [ll])
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨out, eo⟩
  step as ⟨s0, es, _⟩
  step as ⟨v, ev⟩
  · simp [eo, es, with_capacity_val]
  unfold audit.live_pad_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = (o.cut 0 64).bytes ++
      ((List.ofFn fun m : Fin ℓ.K => (hs O (.cm g.gid i S sd)).2 (live ℓ.K pick m)).take k).flatMap wrapBytes ∧ x.val.length = 64 + len.val * k)
    (fun x => bytes x.val = (o.cut 0 64).bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid i S sd)).2 (live ℓ.K pick m))
    _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_) fun r hr => (spec_ok _).2 ⟨_, hr⟩
  · rw [ev, eo, with_capacity_val, List.nil_append, es]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    rw [bytes_take, hs2, cut_take _ (by omega)]; simp
  · rw [ev, eo, with_capacity_val, es]; simp; omega
  · intro m it it' x hm e ⟨hx, lx⟩
    have hm' : m.val < ℓ.K := by simpa [ll] using hm
    have lk := lv ⟨m.val, hm'⟩
    have kl := (live ℓ.K pick ⟨m.val, hm'⟩).isLt
    have b1 := bd (live ℓ.K pick ⟨m.val, hm'⟩).val kl.le
    have b2 := bd ((live ℓ.K pick ⟨m.val, hm'⟩).val + 1) kl
    have b3 := bd (m.val + 1) (by omega)
    unfold audit.live_pad_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index l m (by omega)) fun c hc => ?_
    have ec : c.val = (live ℓ.K pick ⟨m.val, hm'⟩).val := hc ▸ lk
    rw [← ec] at b1 b2 kl
    rw [Nat.mul_add, Nat.mul_one] at b2 b3
    step as ⟨p1, q1⟩
    step as ⟨p2, q2⟩
    refine spec_bind (slice_index l m (by omega)) fun c' hc' => ?_
    obtain rfl : c' = c := hc'.trans hc.symm
    step as ⟨p3, q3⟩
    have q3' : len.val * p3.val = len.val * c'.val + len.val := by rw [q3, Nat.mul_add, Nat.mul_one]
    step as ⟨p4, q4⟩
    step as ⟨p5, q5⟩
    step as ⟨z, ez, lz⟩
    step as ⟨u, eu⟩
    · have : z.val.length = p5.val - p2.val := lz
      simp only [Slice.length, alloc.vec.Vec.length] at *; omega
    have bz : bytes z.val = wrapBytes ((hs O (.cm g.gid i S sd)).2 (live ℓ.K pick ⟨m.val, hm'⟩)) := by
      rw [hp, ← ec, ez, List.slice, bytes_take, bytes_drop, hs2, show p5.val - p2.val = len.val by omega, show p2.val = 64 + len.val * c'.val by omega,
        show 64 + len.val * (ℓ.K + 4) = (64 + len.val * c'.val) + (len.val * (ℓ.K + 4) - len.val * c'.val) by omega, cut_drop, Nat.zero_add]
      refine List.ext_getElem (by simp; omega) fun p h1 h2 => ?_
      simp [B.bytes, Stream.cut]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [eu, bytes_append, hx, bz, List.take_add_one, List.flatMap_append, List.getElem?_ofFn, dif_pos hm', List.append_assoc]; simp
    · rw [eu, List.length_append, lx, of_bytes bz, hp, length_B, Nat.mul_add, Nat.mul_one]; omega
  · intro it it' x e ⟨hx, _⟩
    unfold audit.live_pad_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hx, List.take_of_length_le (by simp [ll])]; rfl
omit X in
theorem session_message_spec (hb : IsParty b i) (ssid : Array U8 64#usize) : audit.session_message y b ssid ⦃ r =>
    bytes r.val = signed g.gid (number (G := G φ κ) i) (dig ssid) ∧ r.val.length = 130 ⦄ := by
  have := big
  unfold audit.session_message
  simp only [lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun v v_post => ?_
  refine spec_mono (pack_join_spec _ _ (by simp [v_post]; omega)) fun r r_post => ?_
  have e : bytes v.val = g.gid.bytes ++ le16 (number (G := G φ κ) i) := by
    rw [v_post, bytes_append, to_slice_val, to_slice_val, ← dig_bytes, h.gid, u16_to_le, ← le16_eq,
      show (b.val : ℕ) = i.val + 1 from hb]; rfl
  refine ⟨?_, ?_⟩
  · rw [r_post, bytes_append, deref_val, e, to_slice_val, ← dig_bytes]; rfl
  · rw [r_post, List.length_append, deref_val, v_post]; simp
include hX
theorem handle_spec (list : Slice U8) {l : Digests ℓ} (hl : bytes list.val = listBytes l) :
    audit.handle y list ⦃ r => dig r = hs O (.handle l) ⦄ := by
  have := big; have := line_sizes ℓ h.row.mem
  have ll : list.val.length = 128 * (ℓ.K + 4) := by rw [← Rust.bytes_length, hl, digests_length]
  unfold audit.handle
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "handle" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_mono (public_frame hX a1 _) fun r hr => dig_of ?_
  rw [hr, hl]; rfl
theorem token_spec (hb : IsParty b i) (hs' : IsSet s S.1) (hd : Array U8 64#usize) (salt : Array U8 32#usize) :
    audit.token y b hd salt s ⦃ r => dig r = hs O (.tau g.gid i (dig hd) (key salt) S) ⦄ := by
  have := big
  unfold audit.token
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "token" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at *; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at *; omega)) fun f ⟨a4, l4⟩ => ?_
  refine spec_bind (word_frame a4 _ (by simp at *; omega)) fun f ⟨a5, _⟩ => ?_
  refine spec_mono (public_frame hX a5 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, to_slice_val, ← dig_bytes, ← dig_bytes, ← key_bytes, h.gid, hb, hs']
  rfl
theorem commitment_spec (hb : IsParty b i) (hs' : IsSet s S.1) (sd : Slice U8) {x : Seed} (hx : bytes sd.val = x.bytes) :
    audit.commitment y b s sd ⦃ r => bytes r.val = cmBytes O g.gid i S x ⦄ := by
  have := big; have := line_sizes ℓ h.row.mem; have hl := of_bytes hx
  unfold audit.commitment
  refine spec_bind (nonces_spec h) fun m hm => ?_
  unfold audit.commitment_of
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "commit" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at *; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at *; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_bind (part_len_open h.row) fun n hn => ?_
  have : n.val * m.val ≤ 192 * 13 * 129 := by
    rw [hn, hm]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  step as ⟨p, hp⟩
  step as ⟨k, hk⟩
  refine spec_mono (stream_frame hX a4 k) fun r hr => ?_
  rw [hr, hk, hp, hm, hn, hx, to_slice_val, ← dig_bytes, h.gid, hb, hs']
  rfl
theorem session_id_spec (mu : Array U8 64#usize) (hs' : IsSet s S.1) (aud : Array U8 32#usize) (cms sum : Slice U8) {c : Fin ℓ.n → Dig}
    {x : Fin ℓ.K → Wrap ℓ.t} (hc : bytes cms.val = members S.1 (c ·)) (hx : bytes sum.val = wraps x) :
    audit.session_id y mu s aud cms sum ⦃ r => dig r = hs O (.ct g.gid (bytes mu.val) S (key aud) (c ·) x) ⦄ := by
  have := big; have := line_sizes ℓ h.row.mem
  have l3 : cms.val.length ≤ 64 * ℓ.n := by
    rw [← Rust.bytes_length, hc, members]; simp only [List.length_flatMap]
    calc _ ≤ ∑ _ : Fin ℓ.n, 64 := List.sum_le_sum fun j _ => by split <;> simp [B.bytes]
      _ = 64 * ℓ.n := by simp [Nat.mul_comm]
  have l4 : sum.val.length ≤ 192 * 13 * 125 := by
    rw [← Rust.bytes_length, hx, wraps_len]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  unfold audit.session_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "session" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at *; omega)) fun f ⟨a3, l3'⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at *; omega)) fun f ⟨a4, l4'⟩ => ?_
  refine spec_bind (part_frame a4 _ (by simp at *; omega)) fun f ⟨a5, l5⟩ => ?_
  refine spec_bind (part_frame a5 _ (by simp at *; omega)) fun f ⟨a6, _⟩ => ?_
  refine spec_mono (public_frame hX a6 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, to_slice_val, ← dig_bytes, ← key_bytes, h.gid, hs', hc, hx]
  rfl
theorem nonce_seed_spec (hb : IsParty b i) (j : Usize) {k : Index ℓ} (hj : j.val = k.val) (ns : Slice U8) {x : Seed} (hx : bytes ns.val = x.bytes) :
    audit.nonce_seed y b j ns ⦃ r => bytes r.val = nsBytes (hs O (.ns g.gid i k x)) ⦄ := by
  have := big; have := line_sizes ℓ h.row.mem; have hl := of_bytes hx
  have hk := k.isLt
  unfold audit.nonce_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "nonce-seed" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  have e : (UScalar.cast .U16 j).val = k.val := by
    have : j.val < 2 ^ 16 := by omega
    rw [← hj]; scalar_tac
  refine spec_bind (word_frame a2 _ (by simp at *; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at *; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_mono (secret_frame hX a4 _) fun r hr => ?_
  rw [hr, e, hx, to_slice_val, ← dig_bytes, h.gid, hb]
  rw [hs_ns, show "rime/open-65/" ++ "nonce-seed" = "rime/open-65/nonce-seed" from rfl]
  rw [show ((160#usize : Usize).val) = 160 from rfl]
  simp only [nsBytes, first, Rime.number, List.nil_append, List.cons_append, List.singleton_append, List.append_assoc]
  exact cut_160 _
theorem coin_seed_spec (hb : IsParty b i) (j : Usize) {k : Index ℓ} (hj : j.val = k.val) (cs : Slice U8) {x : Seed} (hx : bytes cs.val = x.bytes) :
    audit.coin_seed y b j cs ⦃ r => bytes r.val = csBytes (hs O (.cs g.gid i k x)) ⦄ := by
  have := big; have := line_sizes ℓ h.row.mem; have hl := of_bytes hx
  have hk := k.isLt
  unfold audit.coin_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "coin-seed" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  have e : (UScalar.cast .U16 j).val = k.val := by
    have : j.val < 2 ^ 16 := by omega
    rw [← hj]; scalar_tac
  refine spec_bind (word_frame a2 _ (by simp at *; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at *; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_mono (secret_frame hX a4 _) fun r hr => ?_
  rw [hr, e, hx, to_slice_val, ← dig_bytes, h.gid, hb]
  rw [hs_cs, show "rime/open-65/" ++ "coin-seed" = "rime/open-65/coin-seed" from rfl]
  rw [show ((72#usize : Usize).val) = 72 from rfl]
  simp only [csBytes, first, Rime.number, List.nil_append, List.cons_append, List.singleton_append, List.append_assoc]
  exact cut_72 _
theorem nonce_spec {m : Usize} {P : Place} (hm : AtPlace ℓ m P) (j : Usize) {k : Index ℓ} (hj : j.val = k.val) (opened : Array U8 160#usize)
    {c : Dig × Key × Dig} (hc : bytes opened.val = nsBytes c) (tk : Array U8 64#usize) : audit.nonce y m j opened tk ⦃ r =>
      let w := hs O (.nonce (dig tk) k); let x := nonceOf (W := φ.world κ) P (xor c.2.1 w.1, xor c.2.2 w.2)
      r.2 = x.isSome ∧ IsPair (2 ^ 21) r.1 (x.getD 0) ⦄ := by
  have := big; have hk := k.isLt; have := line_sizes ℓ h.row.mem
  obtain ⟨lm, em⟩ := List.getElem?_eq_some_iff.1 hm
  have ln := h.nonce.length_eq
  have sh := List.Forall₂.get h.nonce (i := m.val) (by omega) lm
  simp only [List.get_eq_getElem, em] at sh
  unfold audit.nonce
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "nonce" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  have e : (UScalar.cast .U16 j).val = k.val := by
    have : j.val < 2 ^ 16 := by omega
    rw [← hj]; scalar_tac
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (secret_frame hX a2 _) fun w hw => ?_
  have ew : bytes w.val = (hs O (.nonce (dig tk) k)).1.bytes ++ (hs O (.nonce (dig tk) k)).2.bytes := by
    rw [hw, e, to_slice_val, ← dig_bytes]
    exact cut_add _ 0 32 64
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  step as ⟨s3, e3, _⟩
  have b3 : bytes s3.val = c.2.1.bytes ++ c.2.2.bytes := by
    rw [e3, bytes_drop, to_slice_val, hc, nsBytes, List.append_assoc, List.drop_left' (length_B _)]
  have l3 : s3.val.length = 96 := by rw [of_bytes b3]; simp
  refine spec_bind (xor_spec _ s3 (by simp [l3])) fun s4 e4 => ?_
  have b4 : bytes s4.val = (xor c.2.1 (hs O (.nonce (dig tk) k)).1).bytes ++ (xor c.2.2 (hs O (.nonce (dig tk) k)).2).bytes := by
    rw [e4, to_slice_val, ew, b3, xorBytes_comm, xorBytes_append (by simp), bytes_xor, bytes_xor]
  have l4 : s4.val.length = 96 := by rw [of_bytes b4]; simp
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  have ea : (w.from_slice s4).to_slice.val = s4.val := by rw [to_slice_val, Array.from_slice_val _ _ l4]
  refine spec_bind (cut_spec _ _ _ (by rw [ea, l4]; simp)) fun kk ek => spec_bind (cut_spec _ _ _ (by rw [ea, l4]; simp)) fun lb el => ?_
  step as ⟨sp, esp⟩
  subst esp
  refine spec_mono (gaussian_spec hX h.row.level sh kk _ lb) fun r hr => ?_
  have k1 : key kk = xor c.2.1 (hs O (.nonce (dig tk) k)).1 := inj_B.1 (by
    rw [key_bytes, ek, ea, bytes_take, bytes_drop, b4]; exact List.take_left' (length_B _))
  have k2 : dig lb = xor c.2.2 (hs O (.nonce (dig tk) k)).2 := dig_of (by
    rw [el, ea, bytes_take, bytes_drop, b4]
    exact (congrArg _ (List.drop_left' (length_B _))).trans (List.take_of_length_le (by simp)))
  rw [k1, k2, show frame.NONCE.val = 2 by unfold frame.NONCE; rfl] at hr
  exact hr
theorem coin_spec (hb : IsParty b i) (j : Usize) {k : Index ℓ} (hj : j.val = k.val) (opened : Array U8 72#usize) {c : Dig × B 8}
    (hc : bytes opened.val = csBytes c) (ssid : Array U8 64#usize) :
    audit.coin y b j opened ssid ⦃ r => r.val = Rime.le (xor c.2 (hs O (.floor (dig ssid) i k))) ⦄ := by
  have := big; have hk := k.isLt; have := line_sizes ℓ h.row.mem
  unfold audit.coin
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "excuse" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at *; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at *; omega)) fun f ⟨a2, l2⟩ => ?_
  have e : (UScalar.cast .U16 j).val = k.val := by
    have : j.val < 2 ^ 16 := by omega
    rw [← hj]; scalar_tac
  refine spec_bind (word_frame a2 _ (by simp at *; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (public_frame hX a3 _) fun w hw => ?_
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  step*
  have l3 : s3.val.length = 8 := by rw [s3_post]; simp
  have l4 : s4.val.length = 8 := by
    rw [← Rust.bytes_length, s4_post, xorBytes_length, Rust.bytes_length, Rust.bytes_length, l3]; simp
  have e3 : bytes s3.val = c.2.bytes := by
    rw [s3_post, bytes_drop, to_slice_val, hc, csBytes, List.drop_left' (length_B _)]
  have ew : bytes w.to_slice.val = (hs O (.floor (dig ssid) i k)).bytes := by
    rw [to_slice_val, hw, hs_floor, dig_bytes, show "rime/open-65/" ++ "excuse" = "rime/open-65/excuse" from rfl,
      show ((8#usize : Usize).val) = 8 from rfl]
    simp only [first, Rime.number, List.nil_append, List.cons_append, List.singleton_append, to_slice_val, e]
    rw [show (b.val : ℕ) = i.val + 1 from hb]
  rw [u64_from_le, Array.from_slice_val _ _ l4, s4_post, ew, e3, le_number, bytes_xor, xorBytes_comm]
theorem sign_session_spec (hb : IsParty b i) (ssid : Array U8 64#usize) (seed rnd : Array U8 32#usize) :
    audit.sign_session y b ssid seed rnd ⦃ r => r.map (bytes ·.val) =
      (φ.sign (key seed) (ascii "rime/open-65/session") (signed g.gid (number (G := G φ κ) i) (dig ssid)) (key rnd)).map B.bytes ⦄ := by
  unfold audit.sign_session
  simp only [lift, bind_tc_ok]
  refine spec_bind (session_message_spec h hb ssid) fun v ⟨hv, _⟩ => ?_
  refine spec_mono (hX.sign _ _ _ _ (by simp [audit.CONTEXT])) fun r hr => ?_
  rw [hr, deref_val, hv, to_slice_val, show bytes audit.CONTEXT.val = ascii "rime/open-65/session" from by
    unfold audit.CONTEXT; simp only [Array.make]; decide]
theorem signed_session_spec (hb : IsParty b i) (ssid : Array U8 64#usize) (sig : Slice U8) {x : B 4627} (hx : bytes sig.val = x.bytes) :
    audit.signed_session y b ssid sig ⦃ r => r = true ↔
      ∃ v ∈ g.vs i, φ.verify v (ascii "rime/open-65/session") (signed g.gid (number (G := G φ κ) i) (dig ssid)) x = true ⦄ := by
  obtain ⟨e, vk, he, hv, le, ev⟩ := h.ids i
  have hl := of_bytes hx
  have hlen : i.val < y.ids.val.length := (List.getElem?_eq_some_iff.1 he).1
  have hb' : b.val = i.val + 1 := hb
  have fb : (core.convert.num.FromUsizeU16.from b).val = i.val + 1 := by simp [hb']
  unfold audit.signed_session
  simp only [lift, bind_tc_ok]
  step as ⟨i1, i1_post⟩
  have ei : i1.val = i.val := by rw [i1_post, fb]; simp
  step as ⟨w0, w0_post⟩
  have ew : w0 = e := by rw [w0_post]; simp only [ei]; exact (List.getElem?_eq_some_iff.1 he).2
  subst ew
  step as ⟨s, s_post, _⟩
  have sl : s.val.length = 2592 := by rw [s_post, ← Rust.bytes_length, bytes_drop, ev, length_B]
  have sv : fixed 2592 s.val = vk := by rw [fixed, s_post, bytes_drop, ev, fix_B]
  have gl : sig.val.length = 4627 := by rw [hl, length_B]
  have gx : fixed 4627 sig.val = x := by rw [fixed, hx, fix_B]
  refine spec_bind (session_message_spec h hb ssid) fun w ⟨hw, _⟩ => ?_
  refine spec_mono (hX.verify _ _ _ _) fun r hr => ?_
  rw [hr, deref_val, hw, sv, gx, to_slice_val, show bytes audit.CONTEXT.val = ascii "rime/open-65/session" from by
    unfold audit.CONTEXT; simp only [Array.make]; decide]
  simp only [Slice.length, sl, gl, true_and, hv, Option.mem_def, Option.some.injEq, exists_eq_left']
end Rime.Tie.OpenTie
