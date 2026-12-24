import Refine.GlazeKeygen.Proof.Store.Load
import Refine.GlazeKeygen.Proof.Store.Admit
import Refine.GlazeKeygen.Proof.Store.Test
import Refine.GlazeKeygen.Proof.Direct
/-! # Keys -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow
open Glaze.Play (Keeps)
open Glaze.Start (reciprocal root)
set_option maxRecDepth 8000
namespace Sto
/-- The share and the rest that the text reads for a set. -/
def both (st : Store) (set : List ℕ) : V × V := let S := set.toFinset; let n := (st.c.mine st.i).idxOf (word S)
  if st.c.sets = [] then (fun e => (st.held.share S e : Fq).valMinAbs, st.held.rest S) else (st.entry (2 * n), st.entry (2 * n + 1))
theorem key_run (st : Store) (r set) (m : Bytes) : (st.key r set m).run = some
    (match Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf st.c.polys (both st set).2) st.c.D with
      | .ok y => .ok (⟨r, set, (both st set).1, (both st set).2, y.1⟩, m) | .error _ => .error .Own) := by
  show ((Pingo.orElse .Own (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf st.c.polys (both st set).2) st.c.D).toOption >>= fun y =>
    pure (⟨r, set, (both st set).1, (both st set).2, y.1⟩ : Key) : P Key) m).run = _
  rw [run_bind, run_orElse]
  cases Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf st.c.polys (both st set).2) st.c.D <;> rfl
/-- The packed share and the rest of a set. -/
def Has2 (st : Store) (set : List ℕ) (y : Z (Vec U8) × Z (Vec Ints)) : Prop := y.1.val.length = 736 * st.c.polys ∧
  (∀ e < 256 * st.c.polys, ((number (text y.1.val) / 2 ^ (23 * e) % 2 ^ 23 : ℕ) : Fq).valMinAbs = (both st set).1 e) ∧
  Holds y.2.val.val st.c.polys (both st set).2
/-- All that the proofs know of a key. -/
structure Full (reciprocal root) (st : Store) (K : glaze.session.Key) (y : Key) : Prop where
  is : IsKey reciprocal root st K y
  within : Glaze.Nonce.KeyIn st.c.par.l st.c.par.k (Glaze.Nonce.restOf K.tested)
  ok : (keyOf K).Ok
  admitted : Admitted st (y.row.1.number.val, y.set) y.row
theorem Holds.congr {ty} {v : List (Std.Array (IScalar ty) 256#usize)} {n f g} (h : Holds v n f) (e : ∀ x < 256 * n, f x = g x) : Holds v n g :=
  ⟨h.1, fun x hx => (h.2 x hx).trans (e x hx)⟩
theorem held_length {k : Held} (f : Facts k.c) (hi : k.i < k.c.N) : k.held.length = (k.c.N - 1).choose (k.c.m - 1) := by
  rw [held_eq f.sizes.2.2.1 hi (by simp [Class.m]), List.length_map, Held.level, lex_length]
variable [pingo.Keys] (hw : Words64) {s : store.Store} {st : Store} (h : IsStore s st)
include h
/-- The pair keys of a key, from the head of the body. -/
theorem pairs_spec (pairs : Slice U8) (hp : bytes pairs.val = st.body.take (32 * (st.c.N - 1))) (n : Usize) (hn : n.val = st.c.N - 1)
    (v : Vec (Std.Array U8 32#usize)) (hv : v.val = .replicate st.c.N (Array.repeat 32#usize 0#u8)) :
    store.Store.key_loop s ⟨0#usize, n⟩ pairs v ⦃ r => r.val.length = st.c.N ∧ ∀ j < st.c.N, j ≠ st.i → bytes (r.val[j]!).val = st.pair j ⦄ := by
  have N := h.record.setup.cls.facts.sizes
  have lb : 32 * (st.c.N - 1) ≤ st.body.length := by rw [h.kept.2, Class.body]; omega
  have lp : pairs.val.length = 32 * (st.c.N - 1) := by rw [← bytes_length, hp, List.length_take]; omega
  have hi := h.i
  have N : st.c.N ≤ 25 := N.2.2.1
  unfold store.Store.key_loop
  refine index_loop _ (fun k (r : Vec (Std.Array U8 32#usize)) => r.val.length = st.c.N ∧ ∀ j < st.c.N, bytes (r.val[j]!).val =
    if j ≠ st.i ∧ (if j < st.i then j else j - 1) < k then st.pair j else .replicate 32 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [hv], fun j hj => ?_⟩
    rw [if_neg (by simp), hv, getElem!_pos _ j (by simpa using hj), List.getElem_replicate]; decide
  · rintro j it it' r hj e ⟨l, q⟩
    simp only [store.Store.key_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    have eb : (core.convert.num.FromUsizeBool.from (decide (j ≥ s.i))).val = if j.val < st.i then 0 else 1 := by
      rw [← hi.1]; by_cases c : j.val < s.i.val
      · rw [if_pos c, decide_eq_false (by scalar_tac)]; rfl
      · rw [if_neg c, decide_eq_true (by scalar_tac)]; rfl
    refine spec_bind (Usize.add_spec (x := j) (y := core.convert.num.FromUsizeBool.from (decide (j ≥ s.i))) (by
      have := usize_big; rw [eb]; split <;> omega)) fun p ep => ?_
    rw [eb] at ep
    have lp' : p.val < st.c.N := by split at ep <;> omega
    step with Pingo.Kg.umut r p (by omega) as ⟨a, back, _, eback⟩
    simp only [Array.to_slice_mut]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨u, eu, lu⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, by simpa [eback] using l, fun x hx => ?_⟩
    rw [eback, Pingo.Sto.bang_set _ _ _ _ (by omega)]
    split
    · subst x
      have c1 : p.val ≠ st.i := by split at ep <;> omega
      have c2 : (if p.val < st.i then p.val else p.val - 1) = j.val := by split at ep <;> split <;> omega
      rw [if_pos ⟨c1, by omega⟩, Pingo.back_val _ _ (by rw [ew]; simp at lu ⊢; omega), ew, eu, Pingo.Kg.cut_slice _ 32 j.val _ _ e2 (by omega), hp,
        Store.pair, if_neg c1, c2, slice, slice, List.drop_take, List.take_take, min_eq_left (by omega)]
    · rw [q x hx]
      refine if_congr (and_congr_right fun c => ?_) rfl rfl
      split at ep <;> split <;> omega
  · rintro it it' r e ⟨l, q⟩
    simp only [store.Store.key_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, l, fun j hj c => by rw [q j hj, if_pos ⟨c, by split <;> omega⟩]⟩
theorem own_spec (pairs : Slice U8) (hp : bytes pairs.val = st.body.take (32 * (st.c.N - 1))) :
    store.own_key s.record.kid s.i pairs ⦃ r => bytes r.val.val = st.pair st.i ⦄ := by
  unfold store.own_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (number_spec s.i) fun a ha => spec_bind (hash_spec "glaze/key-own" _ (labels _ (by decide)) _) fun x hx => ?_
  refine spec_mono (secret_spec hx _) fun r hr => ?_
  rw [hr, Store.pair, if_pos rfl, ← hp, ← h.record.names.1, ← h.i.1, ← ha]
  simp
include hw
theorem key_does {y} (set : Slice Usize) {n}
    (a : Admitted st (n, nats set.val) y) (held) (hh : Has2 st (nats set.val) held) (pairs : Slice U8)
    (hp : bytes pairs.val = st.body.take (32 * (st.c.N - 1))) (g : Digest) (hg : bytes g.val = st.x.«name») :
    Doing (Full reciprocal root st) (s.key y.1 set held pairs g) (st.key y (nats set.val)) := by
  intro m
  obtain ⟨share, rest⟩ := held
  obtain ⟨h1, h2, h3⟩ := hh
  dsimp only at h1 h2 h3
  have cl := h.record.setup.cls
  have f := cl.facts
  have N := f.sizes
  have fl := centred_le f
  obtain ⟨li, de, ef, -⟩ := f.rows y a.row.1
  have er : rest.val.val.map ip = polysOf st.c.polys (both st (nats set.val)).2 := polysOf_iff.2 h3
  rw [key_run]
  unfold store.Store.key
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, de]
  refine spec_bind cl.scale fun D eD => ?_
  have test := Glaze.Play.test_listed hw li de ⟨rest.val, D⟩ ⟨by rw [ef]; exact h3.1, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only at test
  rw [er, eD] at test
  refine spec_bind test fun t ht => ?_
  cases e : Glaze.Listed.check (Glaze.Listed.rowOf y.2) (polysOf st.c.polys (both st (nats set.val)).2) st.c.D with
  | error _ =>
    rw [e] at ht
    obtain ⟨_, rfl⟩ := ht
    exact (spec_ok _).2 rfl
  | ok κ =>
  rw [e] at ht
  obtain ⟨T, rfl, t1, t2, t3, t4⟩ := ht
  dsimp only
  refine spec_bind cl.n fun n1 e1 => ?_
  refine spec_bind (Pingo.Rp.zeros_spec _ _ n1 (Pingo.Rp.clone_array _ _ fun _ => rfl)) fun v ev => spec_bind cl.n fun n2 e2 => ?_
  step as ⟨n3, e3⟩
  refine spec_bind (pairs_spec h pairs hp n3 (by rw [e3, e2]) v (by rw [ev, e1])) fun ks ek => spec_bind (own_spec h pairs hp) fun z ez => ?_
  refine spec_bind (Pingo.Sto.umut ks s.i (by rw [ek.1, h.i.1]; exact h.i.2)) ?_
  rintro ⟨_, back⟩ ⟨-, eb⟩
  have ek : strs (back z.val).val = (range st.c.N).map st.pair := by
    refine List.ext_getElem (by simp [strs, eb, ek.1]) fun j h1 h2 => ?_
    have hj : j < st.c.N := by simpa using h2
    simp only [strs, List.getElem_map, List.getElem_range, eb, List.getElem_set, h.i.1]
    split
    · subst j; exact ez
    · rw [← ek.2 j hj (Ne.symm ‹_›), getElem!_pos _ j (ek.1 ▸ hj)]
  simp only [uncurry_apply_pair]
  refine spec_bind (unpack_long_spec hw share.val.deref st.c.polys (by simpa using h1) (by show st.x.s.c.polys ≤ _; omega)) fun sh es => ?_
  rw [deref_val] at es
  have es : sh.val.map ip = polysOf st.c.polys (both st (nats set.val)).1 := polysOf_iff.2 (Holds.congr es h2)
  refine spec_bind (Glaze.Dealer.copy_set set) fun se ee => ?_
  simp only [glaze.list.List.Insts.CoreCloneClone.clone, vec_clone, Glaze.Dealer.clone_vec core.clone.CloneU32 fun _ => rfl, bind_tc_ok]
  have c1 := t2.copied.1
  refine (spec_ok _).2 ⟨⟨⟨⟨h.i.1, by rw [ee], hg, ?_⟩, ⟨es, by rw [c1]; exact er, eD, by rw [c1], ek⟩, t1, c1 ▸ t2⟩, by rw [ef] at t4; exact t4, ⟨?_, t3⟩, a.row.2 ▸ a⟩, rfl⟩
  · simp only [keyOf, Option.map_some, cl.names.1, cl.names.2]
  · show ∀ x ∈ sh.val.map ip, _
    rw [es]
    refine fun x hx => Glaze.Dealer.small_mono (by decide) (polys_small (e := 23) (fun e => ?_) x hx)
    unfold both; dsimp only; split <;> exact min_abs_lt _
theorem entry_spec (hne : st.c.sets ≠ []) (own : Slice U32) (ho : nats own.val = st.c.mine st.i) {a y} (ad : Admitted st a y) (w : U32)
    (ew : w.val = word a.2.toFinset) (body : Slice U8) (hb : bytes body.val = st.tail) :
    s.entry own w body ⦃ r => ∃ z, r = .Ok z ∧ Has2 st a.2 z ⦄ := by
  have cl := h.record.setup.cls
  have f := cl.facts
  have fl := centred_le f
  have pv := packed_val
  have mx := Pingo.Words64.max hw
  have mem : w.val ∈ st.c.mine st.i := by
    have := ad.set.2.2.2.2
    rw [if_neg hne] at this
    rw [ew, Class.mine, List.mem_filter]
    exact ⟨this, (testBit_word ..).2 (List.mem_toFinset.2 ad.set.2.1)⟩
  set n := (st.c.mine st.i).idxOf w.val with en
  have ln : n < (st.c.mine st.i).length := List.idxOf_lt_length_of_mem mem
  have lm : (st.c.mine st.i).length ≤ 2 ^ 25 := (List.length_filter_le ..).trans f.counts.2.2.1
  have lo : own.val.length = (st.c.mine st.i).length := by rw [← ho, nats_length]
  have lb : body.val.length = 2 * 736 * st.c.polys * (st.c.mine st.i).length := by
    rw [← bytes_length, hb, Store.tail, List.length_drop, h.kept.2, Class.body, if_neg hne]; omega
  have pl : store.place own w ⦃ o => ∃ x, o = some x ∧ x.val = n ⦄ := by
    unfold store.place store.place_loop
    refine span_scan stepsSize _ (fun k => k ≤ n) _ _ _ (by simp) ?_ ?_
    · intro x it it' _ hx e q
      have hx : x.val < own.val.length := by simpa using hx
      simp only [store.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, eu⟩
      have eu : u.val = (st.c.mine st.i)[x.val]'(by omega) := by rw [eu, Pingo.Kg.nats_get ho _ hx, getElem!_pos]
      split
      · rename_i c
        refine (spec_ok _).2 (.inr ⟨_, rfl, x, rfl, ?_⟩)
        rw [en, ← c, eu, List.Nodup.idxOf_getElem (show (st.c.mine st.i).Nodup from f.counts.2.2.2.filter _)]
      · rename_i c
        refine (spec_ok _).2 (.inl ⟨rfl, lt_of_le_of_ne q fun z => c (UScalar.eq_of_val_eq ?_)⟩)
        rw [eu]; simp only [z, en, List.getElem_idxOf]
    · intro it it' e q
      simp at q; omega
  have P : st.x.s.c.polys = st.c.polys := rfl
  have big : 2 * 736 * st.c.polys * (n + 1) ≤ 2 * 736 * st.c.polys * (st.c.mine st.i).length := Nat.mul_le_mul_left _ ln
  have top : 2 * 736 * st.c.polys * (st.c.mine st.i).length ≤ 2 * 736 * 15 * 2 ^ 25 := Nat.mul_le_mul (by omega) lm
  have ex : 2 * 736 * st.c.polys * (n + 1) = 2 * (736 * st.c.polys) * n + 2 * (736 * st.c.polys) := by ring
  unfold store.Store.entry
  refine spec_bind cl.polys fun p ep => ?_
  step as ⟨half, e1⟩
  step as ⟨i1, e2⟩
  have e1 : half.val = 736 * st.c.polys := by rw [e1, pv, ep]
  refine spec_bind pl ?_
  rintro _ ⟨x, rfl, ex'⟩
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, zeroize.Zeroizing.new, to_vec_eq]
  refine spec_bind (Usize.mul_spec (x := i1) (y := x) (by rw [e2, e1, ex']; omega)) fun p0 e3 => ?_
  rw [e2, e1, ex'] at e3
  step as ⟨p1, e4⟩
  step as ⟨u, eu, lu⟩
  step as ⟨p2, e5⟩
  step as ⟨p3, e6⟩
  step as ⟨p4, e7⟩
  step as ⟨v, ev, lv⟩
  refine spec_bind (unpack_long_spec hw v st.c.polys (by simp at lv ⊢; omega) (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
  have eu : bytes u.val = slice st.tail (736 * st.c.polys) (2 * n) := by
    rw [eu, Pingo.Kg.cut_slice _ (736 * st.c.polys) (2 * n) _ _ (by rw [e3]; ring) (by rw [e4, e3, e1]; ring), hb]
  have ev : bytes v.val = slice st.tail (736 * st.c.polys) (2 * n + 1) := by
    rw [ev, Pingo.Kg.cut_slice _ (736 * st.c.polys) (2 * n + 1) _ _ (by rw [e5, e3, e1]; ring) (by rw [e7, e6, e3, e1]; ring), hb]
  rw [ev] at hr
  have eb : both st a.2 = (st.entry (2 * n), st.entry (2 * n + 1)) := by rw [both]; simp only [if_neg hne, en, ew]
  rw [Has2, eb]
  exact ⟨by simp at lu ⊢; omega, fun e _ => by rw [show text (⟨u⟩ : Vec U8) = _ from eu]; rfl, hr⟩
theorem packed_spec (he : st.c.sets = []) {d} {L : List (List ℕ)} (hd : IsDirect d st.held (L.map (·.toFinset))) (hl : L.length ≤ 2 ^ 30)
    (x : Usize) (hx : x.val < L.length) {n y} (ad : Admitted st (n, L[x.val]) y) : store.packed d x ⦃ z => Has2 st L[x.val] z ⦄ := by
  have cl := h.record.setup.cls
  have f := cl.facts
  have fl := centred_le f
  have pv := packed_val
  have mx := Pingo.Words64.max hw
  obtain ⟨g1, g2⟩ := IsDirect.get hw _ (by simpa using hl) hd fl.2.1 x (by simpa using hx)
  rw [getElem!_pos _ x.val (by simpa using hx), List.getElem_map] at g1 g2
  obtain ⟨a, ea, ha⟩ := spec_imp_exists g1
  have la : a.val.length = st.x.s.c.polys := ha.1
  have size : L[x.val].toFinset.card ∈ st.c.sizes := by rw [ad.card]; exact (f.rows y ad.row.1).2.2.2.2.2.2
  have bd := (bounds _ _ st.held cl.listed h.i.2).2.2 _ ad.set.2.2.2.1 (List.mem_toFinset.2 ad.set.2.1) size
  unfold store.packed
  simp only [ea, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  step as ⟨i, _⟩
  refine spec_bind (pack_long_spec hw a ha (fun e _ => (bd e).1.trans (by norm_num)) _ (by simp; show 736 * st.x.s.c.polys < _; omega)) fun p ep => ?_
  refine spec_bind g2 fun b hb => ?_
  obtain ⟨⟨b'⟩, eb, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneArray 256#usize core.clone.CloneI64) b
    fun z _ => Pingo.Rp.clone_array _ z fun _ => rfl)
  have ep : text p = pack st.c.polys (st.held.share L[x.val].toFinset ·) := ep
  have e2 : both st L[x.val] = (fun e => (st.held.share L[x.val].toFinset e : Fq).valMinAbs, st.held.rest L[x.val].toFinset) := by
    rw [both]; simp only [if_pos he]
  rw [eb, bind_tc_ok, spec_ok, Has2, e2]
  refine ⟨by simpa [text, pack_length] using congrArg List.length ep, fun e he => ?_, hb⟩
  dsimp only
  rw [ep, pack_digit he, ZMod.natCast_zmod_val]
theorem redraw_spec (he : st.c.sets = []) (a b : Digest) (ha : bytes a.val = st.x.sid) (hb : bytes b.val = st.x.salt) (body : Slice U8)
    (eb : bytes body.val = st.tail) (masks : Slice U32) (sets : List (Finset ℕ)) (hm : nats masks.val = sets.map word) (hl : sets.length ≤ 2 ^ 30)
    (hs : ∀ S ∈ sets, S ⊆ Finset.range st.c.N ∧ st.i ∈ S ∧ S.card ∈ st.c.sizes) {W} {I : Workers W} {w} (hI : Returns I w) :
    s.redraw I (Std.Array.make 2#usize [a, b]) body masks w ⦃ r => if st.held.Good ∧ st.held.drawn = st.tail.drop (st.tail.length - 32) then
      ∃ d, r = .Ok d ∧ IsDirect d st.held sets else r = .Err .Test ⦄ := by
  have cl := h.record.setup.cls
  have f := cl.facts
  have ll : st.held.held.length = (st.c.N - 1).choose (st.c.m - 1) := held_length (k := st.held) f h.i.2
  have lt : st.tail.length = 32 * st.held.held.length + 32 := by
    rw [Store.tail, List.length_drop, h.kept.2, Class.body, if_pos he, ll]; omega
  have lb : body.val.length = st.tail.length := by rw [← eb, bytes_length]
  unfold store.Store.redraw
  step as ⟨i1, e1⟩
  step as ⟨seeds, es, _⟩
  step as ⟨i3, e3⟩
  step as ⟨dg, ed, _⟩
  have a0 : Array.index_usize (Std.Array.make 2#usize [a, b]) 0#usize = ok a := rfl
  have a1 : Array.index_usize (Std.Array.make 2#usize [a, b]) 1#usize = ok b := rfl
  simp only [a0, a1, bind_tc_ok]
  have es : bytes seeds.val = st.tail.take (32 * st.held.held.length) := by
    rw [es]; simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes_take, eb]; congr 1; simp at e1; omega
  have ed : bytes dg.val = st.tail.drop (st.tail.length - 32) := by rw [ed, bytes_drop, eb]; congr 1; simp at e3; omega
  have sd : Seeded seeds.val st.held := by
    have nd : st.held.held.Nodup := held_nodup (k := st.held) f.sizes.2.2.1 h.i.2
    have fs := Pingo.Kg.flat_slices st.held.held nd (st.tail.take (32 * st.held.held.length)) (by rw [List.length_take]; omega)
    have same (H) (m : H ∈ st.held.held) : st.held.seed H = slice (st.tail.take (32 * st.held.held.length)) 32 (st.held.held.idxOf H) := by
      have := List.idxOf_lt_length_of_mem m
      rw [slice, List.drop_take, List.take_take, min_eq_left (by omega)]; rfl
    exact ⟨by rw [es, ← fs.1, Held.seeds]; exact List.flatMap_congr fun H m => (same H m).symm, fun H m => same H m ▸ fs.2 H m⟩
  refine spec_bind (source_spec (k := st.held) cl a b s.i ha hb h.i.1 h.i.2) fun src ⟨hsrc, _⟩ => ?_
  refine spec_bind (direct_spec hw hsrc hI masks sets hm hl hs seeds sd) fun r hr => ?_
  by_cases g : st.held.Good
  swap
  · rw [if_neg g] at hr
    subst hr
    exact (spec_ok _).2 (by rw [if_neg fun z => g z.1])
  rw [if_pos g] at hr
  obtain ⟨d, rfl, hd⟩ := hr
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Pingo.Nm.full_index]
  refine spec_bind (drawn_spec hd.totals h.i.2 b hb s.i h.i.1 _ (deref_val _)) fun z ez => ?_
  refine spec_bind (same_spec z.val.to_slice dg (by have := congrArg List.length ed; simp at this ⊢; omega)) fun t ht => ?_
  rw [to_slice_val, ez, ed] at ht
  by_cases q : t = true
  · rw [if_pos q, spec_ok, if_pos ⟨g, ht.1 q⟩]; exact ⟨d, rfl, hd⟩
  · rw [if_neg q, spec_ok, if_neg fun z => q (ht.2 z.2)]
end Sto

end Refine.GlazeKeygen
