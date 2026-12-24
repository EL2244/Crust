import Refine.OutsideTables.Proof.Signer.Close
import Refine.OutsideTables.Proof.Keys.Macs
/-! # Take -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

theorem verdict_spec (W : Words64) (key : Array U8 32#usize) (rid : Digest) (shown : Slice U8) (a j : Usize) (without) :
    hand.verdict key rid shown (a, j) without ⦃ r => bytes r.val = verdictMac (bytes key.val) (bytes rid.val) (bytes shown.val) a.val j.val ⦄ := by
  simp only [hand.verdict, show rule.VERDICT = ok 2#u64 by unfold rule.VERDICT; rfl, holds_eq, bind_tc_ok, if_true, lift]
  refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun d hd => ?_
  refine spec_mono (mac_spec W key _ _ d a j (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, hd, verdictMac]; simp [joined, Rust.parts]
theorem chunk_piece (b : Bytes) {i n k : ℕ} (h : 64 * k + 64 ≤ n) : chunk 64 (piece b i n) k = ((b.drop i).drop (64 * k)).take 64 := by
  simp only [chunk, piece, List.drop_take, List.take_take]; congr 1; omega
theorem sort_spec (K : Slice Usize) (shown : Slice U8) (l : Slice (alloc.vec.Vec U8)) {O n f c} (e : nats K.val = O) (once : O.Nodup) (lt : ∀ a ∈ O, a < n)
    (ls : 64 * O.length ≤ shown.val.length) (small : O.length < 64) (h : owned l.val = (List.range n).map f) (b : ∀ a, (f a).length ≤ c) (hc : c < 2 ^ 20) :
    signer.sort K shown l ⦃ r => owned r.val = (List.range n).map fun a =>
      f a ++ if a ∈ O then ((bytes shown.val).drop (64 * O.idxOf a)).take 64 else [] ⦄ := by
  have big := usize_big
  have lK : K.val.length = O.length := by rw [← e, nats_length]
  unfold signer.sort signer.sort_loop
  refine index_loop _ (fun k (r : Slice (alloc.vec.Vec U8)) => owned r.val = (List.range n).map fun a =>
    f a ++ if a ∈ O.take k then ((bytes shown.val).drop (64 * O.idxOf a)).take 64 else []) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' r hk q h
    have hk : k.val < O.length := by simpa [lK] using hk
    have lr : r.val.length = n := by simpa [owned] using congrArg List.length h
    simp only [signer.sort_loop.body, q, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = O[k.val] := by rw [ha, nats_at e, getElem!_pos]
    have := lt _ (ea ▸ List.getElem_mem hk)
    have new : a.val ∉ O.take k.val := fun c => by
      rw [← List.take_append_drop k.val O, List.drop_eq_getElem_cons hk] at once
      exact (List.nodup_append.1 once).2.2 _ c _ List.mem_cons_self ea
    step as ⟨v, back, hv, hb⟩
    have ev : bytes v.val = f a.val := by rw [hv, owned_at h, if_neg new, List.append_nil]
    have := b a.val
    rw [← ev, bytes_length] at this
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine spec_bind (slice_range shown i1 i3 (len := 64) (by omega) (by omega)) fun t ⟨ht, lt⟩ => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, show owned (r.set a w).val = (owned r.val).set a.val (bytes w.val) by simp [owned, List.map_set], h, List.take_add_one,
      List.getElem?_eq_getElem hk, ← ea]
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp only [List.getElem_set, List.getElem_map, List.getElem_range, List.mem_append, Option.toList_some, List.mem_singleton]
    split
    · subst_vars
      rw [if_pos (.inr rfl), hw, bytes_append, ev, ht, h1, ea, once.idxOf_getElem]
    · exact congrArg _ (if_congr (or_iff_left (Ne.symm ‹_›)).symm rfl rfl)
  · intro it it' r q h
    simp only [signer.sort_loop.body, q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lK])] at h⟩
/-- The commitments of helper a for the first n items. -/
def shownTo (p : Profile) (o : Order) (b : Bytes) (n a : ℕ) : Bytes := (List.range n).flatMap fun i =>
  let O := keepersOf p o.turn.val (if i < count o 0 then i else i - count o 0)
  if a ∈ O then chunk 64 (toldShown p o b i) (O.idxOf a) else []
theorem shownTo_le (p o b n a) : (shownTo p o b n a).length ≤ 64 * n := by
  induction n with
  | zero => simp [shownTo]
  | succ n ih =>
    rw [shownTo, List.range_succ, List.flatMap_append, ← shownTo, List.flatMap_singleton, List.length_append]
    have : ∀ (c : Prop) [Decidable c] x k, (if c then chunk 64 x k else []).length ≤ 64 := fun c _ x k => by split <;> simp [chunk]
    exact (Nat.add_le_add ih (this ..)).trans_eq (by omega)
theorem sort_item (W : Words64) {p} (row : Row p) {o} (f : Fits p o) (b : Slice U8) (i : Usize) (n : ℕ) (at' : Usize) (l : alloc.vec.Vec (alloc.vec.Vec U8))
    (hi : i.val = if n < count o 0 then n else n - count o 0) (hn : n < count o 0 + count o 2)
    (ha : at'.val = if n < count o 0 then n * (2688 + 64 * keepers p) + 2688 else count o 0 * 2688 + n * (64 * keepers p))
    (lb : at'.val + 64 * keepers p ≤ b.val.length) (h : owned l.val = (List.range p.m.val).map (shownTo p o (bytes b.val) n))
    (K : alloc.vec.Vec Usize) (e : nats K.val = keepersOf p o.turn.val i.val) {β} {k : alloc.vec.Vec (alloc.vec.Vec U8) → Result β} {P}
    (next : ∀ l' : alloc.vec.Vec (alloc.vec.Vec U8), owned l'.val = (List.range p.m.val).map (shownTo p o (bytes b.val) (n + 1)) → k l' ⦃ P ⦄) : (do
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b { start := at' }
      let (s2, back) ← lift (alloc.vec.Vec.deref_mut l)
      let s3 ← signer.sort K.deref s1 s2
      k (back s3)) ⦃ P ⦄ := by
  have z := sizes row
  have lO : (keepersOf p o.turn.val i.val).length = keepers p := arc_length ..
  step as ⟨t, ht, lt⟩
  refine spec_bind (lend _) fun ⟨u, back⟩ ⟨eu, bu⟩ => spec_bind (sort_spec K.deref t u (O := keepersOf p o.turn.val i.val) (by rw [deref_val]; exact e) (arc_nodup W row _ _ (by omega))
    (fun _ => arc_lt (by omega)) (by rw [lO, ht, List.length_drop]; omega) (by omega) (eu ▸ h) (shownTo_le p o _ n) (by have := f.1; have := f.2.2.1; omega))
    fun r hr => next _ ?_
  rw [bu, hr]
  refine List.map_congr_left fun a _ => ?_
  rw [shownTo, shownTo, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hi]
  congr 1
  dsimp only
  split
  · rw [toldShown, ← ha, chunk_piece, ht, bytes_drop]
    have := List.idxOf_lt_length_of_mem ‹_›; omega
  · rfl

theorem add_spec (W : Words64) (h : Held) (each i : Usize) (b : Slice U8) (lb : i.val * (2688 + each.val) + 2688 + each.val ≤ b.val.length)
    (hi : i.val < 128) (he : each.val < 1000) (lh : h.attempts.val.length < 128) : Held.add h (.Ok ()) each i b ⦃ r h' => r = .Ok () ∧ ∃ t : Attempt,
      h' = { h with attempts := h'.attempts } ∧ h'.attempts.val = h.attempts.val ++ [some t] ∧
      nats t.w.val = split 14 1536 (number (piece (bytes b.val) (i.val * (2688 + each.val)) 2688)) ∧
      bytes t.d.val = attemptDigest ⟨ridOf h, 0, i.val⟩ (piece (bytes b.val) (i.val * (2688 + each.val)) 2688) ∧
      bytes t.shown.val = piece (bytes b.val) (i.val * (2688 + each.val) + 2688) each.val ⦄ := by
  have big := usize_big
  have c : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
  have small : i.val * (2688 + each.val) ≤ 128 * 3688 := Nat.mul_le_mul (by omega) (by omega)
  simp only [Held.add, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (add_ok _ _ (by omega)) fun i1 h1 => spec_bind (mul_ok _ _ (by rw [h1, c]; omega)) fun i2 h2 => ?_
  rw [h1, c] at h2
  refine spec_bind (add_ok _ _ (by omega)) fun a ha => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (slice_range b i3 a (len := 2688) (by omega) (by omega)) fun t ⟨ht, lt⟩ => ?_
  rw [show i3.val = i.val * (2688 + each.val) by omega] at ht
  refine spec_bind (take_values_spec W t _ _ (by simp) (by simp)) fun r hr => ?_
  rw [unpack, if_pos ⟨by simp [lt], (number_lt _).trans_eq (by rw [bytes_length, lt, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact congrArg _ rfl)⟩] at hr
  obtain ⟨v, rfl⟩ : ∃ v, r = .Ok v := by
    cases r with
    | Ok v => exact ⟨_, rfl⟩
    | Err _ => exact hr.elim
  have hv : nats v.val = split 14 1536 (number (bytes t.val)) := hr
  have lv : v.val.length = 1536 := by rw [← nats_length, hv, split, List.length_map, List.length_range]
  simp only [bind_tc_ok]
  refine spec_bind (Pₘ := fun w => nats w.val = nats v.val) ?_ fun w hw => spec_bind (attempt_spec W ..) fun d hd => ?_
  · unfold Held.add_loop
    refine index_loop _ (fun k (w : alloc.vec.Vec U16) => nats w.val = (nats v.val).take k) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
    · intro k it it' w hk e q
      have hk : k.val < 1536 := hk
      have lw : w.val.length = k.val := by rw [← nats_length, q, List.length_take, nats_length]; omega
      simp only [Held.add_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (alloc.vec.Vec.index_usize_spec v k (show k.val < v.val.length by omega)) fun x hx => spec_bind (alloc.vec.Vec.push_spec w _ (by omega)) fun w' hw' =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      have lt : x.val < 2 ^ 14 := by
        have : x.val ∈ nats v.val := hx ▸ List.mem_map_of_mem (List.getElem_mem _)
        obtain ⟨_, -, q⟩ := List.mem_map.1 (hv ▸ this)
        exact q ▸ Nat.mod_lt _ (by norm_num)
      rw [hw', nats_append, q, List.take_add_one, List.getElem?_eq_getElem (by rw [nats_length]; omega)]
      congr 1
      simp only [nats, List.map_cons, List.map_nil, List.getElem_map, ← hx, Option.toList_some, UScalar.cast_val_eq, List.cons.injEq, and_true]
      exact Nat.mod_eq_of_lt (lt.trans (by decide))
    · intro it it' w e q
      simp only [Held.add_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q.trans (List.take_of_length_le (by rw [nats_length, lv]; rfl))⟩
  refine spec_bind (add_ok _ _ (by omega)) fun i4 h4 => spec_bind (slice_range b a i4 (len := each.val) h4 (by omega)) fun u ⟨hu, _⟩ => ?_
  refine spec_bind (to_vec_spec u) fun y hy => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun L hL => (spec_ok _).2 ⟨rfl, _, rfl, hL, ?_, ?_, ?_⟩
  · rw [hw, hv, ht]; rfl
  · rw [hd, ht]; simp only [item, show view.ATTEMPT.val = 0 by simp [view.ATTEMPT]]; rfl
  · rw [hy, hu, ha, h2, c]; rfl

theorem taken_spec (W : Words64) {p} (row : Row p) (rid : Digest) {o} (f : Fits p o) (b : Slice U8) (lb : b.val.length = takeLen p o) :
    signer.taken p (rid, o) b ⦃ r => ∃ h l, r = .Ok (h, l) ∧ Stocks p o (bytes b.val) (bytes rid.val) h ∧
      owned l.val = (List.range p.m.val).map (shownBy p o (bytes b.val)) ⦄ := by
  have z := sizes row
  have big := usize_big
  have c : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
  obtain ⟨f0, f1, f2, -, -, ft, -⟩ := id f
  simp only [signer.taken]
  refine spec_bind (keepers_spec W row) fun n hn => spec_bind (mul_ok _ _ (by simp; omega)) fun each he => spec_bind (strings_spec ..) fun l hl => ?_
  replace he : each.val = 64 * keepers p := by rw [he, hn]; rfl
  refine spec_bind (three _ _ (by simp)) fun a ha => spec_bind (three _ _ (by simp)) fun k hk => spec_bind (three _ _ (by simp)) fun q hq => ?_
  replace ha : a.val = count o 0 := ha
  replace hk : k.val = count o 1 := hk
  replace hq : q.val = count o 2 := hq
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  rw [takeLen, ← he] at lb
  generalize hQ : (fun (y : ℕ) (t : Attempt) => nats t.w.val = split 14 1536 (number (toldW p (bytes b.val) y)) ∧
    bytes t.d.val = attemptDigest ⟨bytes rid.val, 0, y⟩ (toldW p (bytes b.val) y) ∧ bytes t.shown.val = toldShown p o (bytes b.val) y) = Q
  refine spec_bind (Pₘ := fun r => owned r.1.val = (List.range p.m.val).map (shownTo p o (bytes b.val) (count o 0)) ∧ r.2.2 = .Ok () ∧
    r.2.1 = ⟨rid, o, r.2.1.attempts, v, .with_capacity _ q⟩ ∧ r.2.1.attempts.val.length = count o 0 ∧
      ∀ y < count o 0, ∃ t ∈ r.2.1.attempts.val[y]?.join, Q y t) ?_ fun ⟨l1, h, r⟩ ⟨e1, e2, e3, e4, e5⟩ => ?_
  · unfold signer.taken_loop0
    refine index_loop _ (fun n (r : alloc.vec.Vec (alloc.vec.Vec U8) × Held × core.result.Result Unit Abort) =>
      owned r.1.val = (List.range p.m.val).map (shownTo p o (bytes b.val) n) ∧ r.2.2 = .Ok () ∧ r.2.1 = ⟨rid, o, r.2.1.attempts, v, .with_capacity _ q⟩ ∧
        r.2.1.attempts.val.length = n ∧ ∀ y < n, ∃ t ∈ r.2.1.attempts.val[y]?.join, Q y t) _ _ _ _ (by simp)
      ⟨by rw [hl, show shownTo p o (bytes b.val) (0#usize).val = fun _ => [] from rfl]; simp [owned], rfl, rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨l, h, r⟩ hi e ⟨e1, rfl, e3, e4, e5⟩
      dsimp only at e1 e3 e4 e5
      have room : i.val * (2688 + each.val) + 2688 + each.val ≤ b.val.length := by
        have := Nat.mul_le_mul_right (2688 + each.val) (show i.val + 1 ≤ count o 0 by omega)
        rw [Nat.add_one_mul, Nat.mul_add (count o 0)] at this
        rw [lb, Nat.add_mul (count o 0)]; omega
      have small : i.val * (2688 + each.val) ≤ 128 * 3688 := Nat.mul_le_mul (by omega) (by omega)
      simp only [signer.taken_loop0.body, e, bind_tc_ok]
      refine spec_bind (keepers_of_spec W row _ _ (by omega) (by omega)) fun K hK => spec_bind (add_ok _ _ (by omega)) fun i7 h7 => ?_
      refine spec_bind (mul_ok _ _ (by rw [h7, c]; omega)) fun i8 h8 => ?_
      rw [h7, c] at h8
      refine spec_bind (add_ok _ _ (by omega)) fun i9 h9 => ?_
      refine sort_item W row f b i i.val i9 l (by rw [if_pos (by omega)]) (by omega) (by rw [if_pos (by omega), ← he]; omega) (by omega) e1 K hK
        (k := fun l' => do let (r, h1) ← Held.add h (.Ok ()) each i b; ok (cont (it', l', h1, r))) fun l' el => ?_
      refine spec_bind (add_spec W h each i b room (by omega) (by omega) (by omega)) fun ⟨r, h'⟩ ⟨q1, t, q2, q3, q4⟩ => (spec_ok _).2
        ⟨_, rfl, el, q1, by rw [q2, e3], by simp [q3, e4], fun y hy => ?_⟩
      dsimp only at q3 ⊢
      rw [q3]
      by_cases d : y < i.val
      · rw [List.getElem?_append_left (by omega)]; exact e5 y d
      · obtain rfl : y = i.val := by omega
        refine ⟨t, by simp [← e4], ?_⟩
        rw [← hQ]
        dsimp only
        rw [toldShown, if_pos (by omega), toldW, ← he, ← show ridOf h = bytes rid.val by rw [e3]; rfl]; exact q4
    · rintro it it' ⟨l, h, r⟩ e q
      simp only [signer.taken_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ha ▸ q⟩
  dsimp only at e1 e2 e3 e4 e5
  subst e2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => owned r.1.val = (List.range p.m.val).map (shownTo p o (bytes b.val) (count o 0 + count o 2)) ∧
    r.2 = { h with coins := r.2.coins } ∧ r.2.coins.val.map (·.map (bytes ·.val)) =
      (List.range (count o 2)).map fun i => some (toldShown p o (bytes b.val) (count o 0 + i))) ?_ fun ⟨l2, h2⟩ ⟨q1, q2, q3⟩ => ?_
  swap
  · dsimp only at q2
    subst hQ
    exact (spec_ok _).2 ⟨h2, l2, rfl, ⟨by rw [q2, e3]; exact ⟨rfl, rfl⟩, by rw [q2]; exact ⟨e4, e5⟩, by rw [q2, e3, ← hk]; exact hv.1, q3⟩, q1⟩
  unfold signer.taken_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec (alloc.vec.Vec U8) × Held) =>
    owned r.1.val = (List.range p.m.val).map (shownTo p o (bytes b.val) (count o 0 + n)) ∧ r.2 = { h with coins := r.2.coins } ∧
      r.2.coins.val.map (·.map (bytes ·.val)) = (List.range n).map fun i => some (toldShown p o (bytes b.val) (count o 0 + i))) _ _ _ _ (by simp)
    ⟨e1, rfl, by rw [e3]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨l, g⟩ hi e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have lg : g.coins.val.length = i.val := by simpa using congrArg List.length q3
    have room := Nat.mul_le_mul_right each.val (show count o 0 + i.val + 1 ≤ count o 0 + count o 2 by omega)
    have small : (count o 0 + i.val) * each.val ≤ 256 * 1000 := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.add_one_mul] at room
    simp only [signer.taken_loop1.body, e, bind_tc_ok]
    refine spec_bind (mul_ok _ _ (by rw [c]; omega)) fun i7 h7 => spec_bind (add_ok _ _ (by omega)) fun i8 h8 => ?_
    refine spec_bind (mul_ok _ _ (by rw [h8, ha]; omega)) fun i9 h9 => ?_
    rw [ha, c] at h7; rw [h8, ha] at h9
    refine spec_bind (add_ok _ _ (by omega)) fun t ht => spec_bind (keepers_of_spec W row _ _ (by omega) (by omega)) fun K hK => ?_
    have et : t.val = count o 0 * 2688 + (count o 0 + i.val) * (64 * keepers p) := by rw [← he]; omega
    refine sort_item W row f b i (count o 0 + i.val) t l (by rw [if_neg (by omega)]; omega) (by omega) (by rw [if_neg (by omega), et]) (by omega) q1 K hK
      (k := fun l' => do
        let i10 ← t + each
        let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := t, «end» := i10 }
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        let v2 ← alloc.vec.Vec.push g.coins (some v1)
        ok (cont (it', l', { g with coins := v2 }))) fun l' el => ?_
    refine spec_bind (add_ok _ _ (by omega)) fun i10 h10 => spec_bind (slice_range b t i10 h10 (by omega)) fun u ⟨hu, _⟩ => ?_
    refine spec_bind (to_vec_spec u) fun y hy => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun L hL => (spec_ok _).2 ⟨_, rfl, el, by rw [q2], ?_⟩
    rw [hL, List.map_append, q3, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, Option.map_some, hy, hu, toldShown,
      if_neg (by omega), ← et, he]; rfl
  · rintro it it' ⟨l, g⟩ e q
    simp only [signer.taken_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hq ▸ q⟩

end Refine.OutsideTables.Proof.Sign
