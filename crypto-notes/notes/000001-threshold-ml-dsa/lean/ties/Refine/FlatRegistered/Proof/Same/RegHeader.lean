-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Words
import Refine.Flat203.Proof.Math.Pack
import Refine.FlatRegistered.Statement.Registered
import Refine.Aggregate.Proof.FramesBytes
import Refine.Flat.Proof.Scalars
/-! # The header that registration writes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Common (Bytes)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Refine.FlatRegistered.Listed (suite frames)
open Refine.Flat203.Reg (digit digit_put digit_zero)
open Refine.Aggregate.Oracle (bytes_append wds_append bytesOf_append bytesOf_one ofFn_fn cast64 or_shift shift_spec)

theorem bytes_of_spec (w : Slice U64) (h : w.length ≤ 2 ^ 20) :
    registered.header.bytes_of w ⦃ b => bytes b.val = bytesOf (wds w.val) ⦄ := by
  have := Rust.usize_big
  unfold registered.header.bytes_of registered.header.bytes_of_loop
  refine Rust.range_loop _ w.val.length (fun i s => bytes s.val = bytesOf (wds (w.val.take i))) _ _ _ (by simp) (by simp)
    (by simp [wds, bytes]) ?_ ?_
  · intro i it it' s hi e hI
    have hl := congrArg List.length hI
    simp only [bytes_length, Oracle.bytesOf_length, wds_length, List.length_take] at hl
    simp only [registered.header.bytes_of_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    step with Rust.extend_spec as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, hI, List.take_succ_eq_append_getElem hi, wds_append, bytesOf_append, ← hx]
    congr 1
    rw [Rust.to_slice_val]
    exact (Rust.u64_to_le x).trans (bytesOf_one (wd x)).symm
  · intro it s e hI
    simp only [registered.header.bytes_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

/-! ## Labels -/

theorem least_spec (a : Slice U64) (i : Usize) (hi : i.val < a.val.length) : registered.header.least a i ⦃ r =>
    r.val ≤ i.val ∧ a.val[r.val]! = a.val[i.val]! ∧ ∀ j < r.val, a.val[j]! ≠ a.val[i.val]! ⦄ := by
  unfold registered.header.least registered.header.least_loop
  refine loop.spec_decr_nat (fun it => i.val - it.start.val)
    (fun it => it.end = i ∧ it.start.val ≤ i.val ∧ ∀ j < it.start.val, a.val[j]! ≠ a.val[i.val]!) _ _ _ ?_ ⟨rfl, by simp, by simp⟩
  rintro it ⟨h1, h2, h3⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  simp only [registered.header.least_loop.body, e, bind_tc_ok]
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    rename_i c
    have c' : it.start.val < i.val := c
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x = a.val[it.start.val]! := by rw [hx, getElem!_pos]
    have ey : y = a.val[i.val]! := by rw [hy, getElem!_pos]
    split
    · rename_i d
      exact (spec_ok _).2 ⟨c'.le, by rw [← ex, ← ey, d], h3⟩
    · rename_i d
      refine (spec_ok _).2 ⟨e2, by omega, fun j hj => ?_, by omega⟩
      by_cases k : j = it.start.val
      · rw [k, ← ex, ← ey]; exact d
      · exact h3 j (by omega)
  · obtain ⟨rfl, -⟩ := e1
    rename_i c
    have c' : ¬ it.start.val < i.val := c
    exact (spec_ok _).2 ⟨le_rfl, rfl, fun j hj => h3 j (by omega)⟩

/-- The least index with the address of index i. -/
def leastOf (pks : List Bytes) (i : ℕ) : ℕ := sInf {j | addr ((listOf pks).key j) = addr ((listOf pks).key i)}

variable {pks : List Bytes} {a : Slice U64}
theorem same_address (ha : List.Forall₂ (fun pk (x : U64) => le 8 x.val = List.ofFn (addr pk)) pks a.val) {i j : ℕ}
    (hi : i < pks.length) (hj : j < pks.length) :
    addr ((listOf pks).key j) = addr ((listOf pks).key i) ↔ a.val[j]! = a.val[i]! := by
  have hl := ha.length_eq
  have at' (k : ℕ) (hk : k < pks.length) : le 8 a.val[k]!.val = List.ofFn (addr ((listOf pks).key k)) := by
    rw [getElem!_pos a.val k (hl ▸ hk), show (listOf pks).key k = pks[k] from List.getD_eq_getElem _ _ hk]
    exact (List.forall₂_iff_get.1 ha).2 k hk (hl ▸ hk)
  refine ⟨fun h => ?_, fun h => List.ofFn_injective (by rw [← at' i hi, ← at' j hj, h])⟩
  have lt (x : U64) : x.val < 256 ^ 8 := x.hBounds.trans_eq (by simp)
  exact UScalar.eq_of_val_eq (le_inj (lt _) (lt _) (by rw [at' i hi, at' j hj, h]))

theorem least_label (ha : List.Forall₂ (fun pk (x : U64) => le 8 x.val = List.ofFn (addr pk)) pks a.val) (i : Usize)
    (hi : i.val < pks.length) : registered.header.least a i ⦃ r => r.val = leastOf pks i.val ∧ r.val ≤ i.val ⦄ := by
  refine spec_mono (least_spec a i (ha.length_eq ▸ hi)) fun r ⟨h1, h2, h3⟩ => ⟨?_, h1⟩
  have mem : r.val ∈ {j | addr ((listOf pks).key j) = addr ((listOf pks).key i.val)} := (same_address ha hi (by omega)).2 h2
  refine le_antisymm (le_csInf ⟨_, mem⟩ fun j hj => ?_) (Nat.sInf_le mem)
  by_contra c
  exact h3 j (by omega) ((same_address ha hi (by omega)).1 hj)

theorem labels_of_spec (ha : List.Forall₂ (fun pk (x : U64) => le 8 x.val = List.ofFn (addr pk)) pks a.val)
    (h2 : pks.length ≤ 2 ^ 14) : registered.header.labels_of a ⦃ l own =>
      l.val.map (·.val) = (List.range pks.length).map (leastOf pks) ∧ (∀ i < pks.length, leastOf pks i ≤ i) ∧
        (own = true ↔ ∀ i < pks.length, leastOf pks i = i) ⦄ := by
  have := Rust.usize_big
  have hl := ha.length_eq
  unfold registered.header.labels_of registered.header.labels_of_loop
  refine Rust.range_loop _ pks.length (fun k (s : alloc.vec.Vec U16 × Bool) =>
    s.1.val.map (·.val) = (List.range k).map (leastOf pks) ∧ (∀ i < k, leastOf pks i ≤ i) ∧
      (s.2 = true ↔ ∀ i < k, leastOf pks i = i)) _ _ _ (by simp [hl]) (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨l, own⟩ hi e ⟨h1, h3, h4⟩
    dsimp only at h1 h3 h4 ⊢
    have ll : l.val.length = i.val := by simpa using congrArg List.length h1
    simp only [registered.header.labels_of_loop.body, e, bind_tc_ok]
    step with least_label ha i hi as ⟨r, hr, hr'⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    have c : (UScalar.cast .U16 r).val = r.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    refine ⟨_, rfl, by simp [hv, h1, c, hr, List.range_succ], ?_, ?_⟩
    · exact Nat.forall_lt_succ_right.2 ⟨h3, hr ▸ hr'⟩
    · simp only [Bool.and_eq_true, h4, decide_eq_true_iff, Nat.forall_lt_succ_right, ← hr, UScalar.eq_equiv]
  · rintro it ⟨l, own⟩ e hI
    simp only [registered.header.labels_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem labels_packed_spec (l : Slice U16) (n : Usize) (n1 : 1 ≤ n.val) (hn : n.val ≤ 14) (f : ℕ → ℕ) {k : ℕ} (hk : k ≤ 2 ^ 14)
    (hl : l.val.map (·.val) = (List.range k).map f) (hf : ∀ i < k, f i < 2 ^ n.val) : registered.header.packed l n ⦃ w =>
      w.val.length = (n.val * k + 63) / 64 + 1 ∧
        ∀ j < w.val.length, w.val[j]!.val = digit (∑ i ∈ Finset.range k, f i * 2 ^ (n.val * i)) j ⦄ := by
  have := Rust.usize_big
  have ll : l.val.length = k := by simpa using congrArg List.length hl
  have nk : n.val * k ≤ 14 * 2 ^ 14 := Nat.mul_le_mul hn hk
  unfold registered.header.packed registered.header.packed_loop
  step as ⟨i1, h1⟩
  rw [show l.len.val = k by simp [ll]] at h1
  step as ⟨i2, h2⟩
  have h2' : i2.val = (n.val * k + 63) / 64 := by rw [h2, h1]; rfl
  step as ⟨i3, h3⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i3 rfl as ⟨w0, hw0, _⟩
  refine Rust.range_loop _ k (fun m (w : alloc.vec.Vec U64) => w.val.length = (n.val * k + 63) / 64 + 1 ∧
    (∑ i ∈ Finset.range m, f i * 2 ^ (n.val * i)) < 2 ^ (n.val * m) ∧
    ∀ j < w.val.length, w.val[j]!.val = digit (∑ i ∈ Finset.range m, f i * 2 ^ (n.val * i)) j) _ _ _ (by simp [ll]) (by simp)
    ⟨by rw [hw0, List.length_replicate, h3, h2'], by simp, fun j hj => by
      rw [getElem!_pos _ j hj]; simp [hw0, digit_zero]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨w1, w2, w3⟩
    have ni : n.val * i.val + n.val ≤ n.val * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    have fi := hf i.val hi
    have f14 : f i.val < 2 ^ 14 := fi.trans_le (Nat.pow_le_pow_right (by norm_num) hn)
    simp only [registered.header.packed_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨x, hx⟩
    have ex : x.val = f i.val := by
      have := congrArg (·[i.val]?) hl
      simp only [List.getElem?_map, List.getElem?_eq_getElem (ll ▸ hi : i.val < l.val.length), List.getElem?_range hi,
        Option.map_some, Option.some.injEq] at this
      rw [hx, this]
    simp only [lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨s, hs⟩
    have s64 : s.val < 64 := by omega
    have c128 : (UScalar.cast .U128 x).val = f i.val := by
      rw [UScalar.cast_val_eq, ex]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨wide, hwide⟩
    have ew : wide.val = f i.val * 2 ^ s.val := by
      have : f i.val * 2 ^ s.val < 2 ^ 14 * 2 ^ 64 :=
        Nat.mul_lt_mul'' f14 (Nat.pow_lt_pow_right (by norm_num) s64)
      rw [hwide, c128, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)]
    step as ⟨q, hq⟩
    have hq1 : q.val + 1 < w.val.length := by omega
    step as ⟨y, back, hy, hback⟩
    step as ⟨hi', hhi⟩
    step as ⟨q', hq'⟩
    step as ⟨q1, hq1'⟩
    have eq1 : q1.val = q.val + 1 := by omega
    step with alloc.vec.Vec.index_mut_usize_spec (back (y ||| UScalar.cast .U64 wide)) q1 (by simp [hback]; omega) as ⟨z, back1, hz, hback1⟩
    have put := digit_put w2 (f14.trans (by norm_num : 2 ^ 14 < 2 ^ 64))
    refine ⟨_, rfl, by simp [hback1, hback, w1], ?_, fun j hj => ?_⟩
    · rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
      calc _ < 2 ^ (n.val * i.val) + f i.val * 2 ^ (n.val * i.val) := Nat.add_lt_add_right w2 _
        _ = 2 ^ (n.val * i.val) * (f i.val + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ fi
    · have hj' : j < w.val.length := by simpa [hback1, hback] using hj
      rw [Finset.sum_range_succ, put j, ← ht, ← hq, ← hs, ← ew, ← w3 j hj', hback1, getElem!_pos _ j (hback1 ▸ hj),
        getElem!_pos _ j hj']
      simp only [alloc.vec.Vec.set_val_eq, hback, List.getElem_set, hz, eq1]
      by_cases c1 : j = q.val
      · subst c1
        simp [UScalar.val_or, UScalar.cast_val_eq, hy]
      by_cases c2 : j = q.val + 1
      · subst c2
        simp [UScalar.val_or, UScalar.cast_val_eq, hhi, Nat.shiftRight_eq_div_pow]
      · rw [if_neg (Ne.symm c2), if_neg (Ne.symm c1), if_neg c1, if_neg c2]
  · rintro it w e ⟨w1, -, w3⟩
    simp only [registered.header.packed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, w1, w3⟩

theorem listOf_n (h : pks.length ≤ 2 ^ 14) : 6 ≤ (listOf pks).n ∧ (listOf pks).n ≤ 14 ∧ pks.length ≤ 2 ^ (listOf pks).n := by
  have e : (listOf pks).n = if pks.length ≤ 2 ^ 6 then 6 else if pks.length ≤ 2 ^ 8 then 8 else if pks.length ≤ 2 ^ 10 then 10
      else if pks.length ≤ 2 ^ 12 then 12 else 14 := by
    show (List.find? (fun n => decide (pks.length ≤ 2 ^ n)) [6, 8, 10, 12]).getD 14 = _
    split_ifs with c1 c2 c3 c4 <;> simp only [List.find?, *, decide_true, decide_false, Option.getD_some, Option.getD_none]
  rw [e]
  split_ifs <;> omega

theorem header_own (h : ∀ i < pks.length, leastOf pks i = i) (named : List Word) :
    (listOf pks).header named = .ofNat _ pks.length :: named := if_pos h
theorem header_labelled (h : ¬ ∀ i < pks.length, leastOf pks i = i) (named : List Word) :
    (listOf pks).header named = .ofNat _ (pks.length + 2 ^ 32) :: named ++
      (List.range (((listOf pks).n * pks.length + 63) / 64)).map fun a =>
        .ofNat _ ((∑ i ∈ Finset.range pks.length, leastOf pks i * 2 ^ ((listOf pks).n * i)) / 2 ^ (64 * a)) := if_neg h

theorem header_new_spec {pks : List Bytes} (at' : Slice U64)
    (ha : List.Forall₂ (fun pk (a : U64) => le 8 a.val = List.ofFn (addr pk)) pks at'.val) (h1 : 1 ≤ pks.length)
    (h2 : pks.length ≤ 2 ^ 14) (n : Usize) (hn : n.val = (listOf pks).n) (nm root) :
    registered.header.Header.new at' n nm root ⦃ h => h.words ⦃ w =>
      wds w.val = (listOf pks).header (wds nm.val ++ wds root.val) ∧ w.length ≤ 2 ^ 13 ⦄ ⦄ := by
  have := Rust.usize_big
  have hl := ha.length_eq
  obtain ⟨n6, n14, nk⟩ := listOf_n h2
  rw [← hn] at n6 n14 nk
  have small : nm.val.length ≤ 8 ∧ root.val.length ≤ 8 := by simp
  have word (k : Usize) (hk : k.val = pks.length) (f : U64) (b : ℕ) (hf : f.val = 2 ^ 32 * b) (hb : b ≤ 1) :
      wd (UScalar.cast .U64 k ||| f) = .ofNat _ (pks.length + 2 ^ 32 * b) := Fin.ext (by
    rw [wd_val, UScalar.val_or, cast64, hk, hf, or_shift _ (by omega), Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)])
  unfold registered.header.Header.new
  step with labels_of_spec ha h2 as ⟨l, own, e1, e2, e3⟩
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    unfold registered.header.Header.words
    step as ⟨b, hb⟩
    have hb' : b = true := by simpa [alloc.vec.Vec.new] using hb
    simp only [hb', if_true, bind_tc_ok]
    step with labels_packed_spec (alloc.vec.Vec.new U16).deref n (by omega) n14 id (k := 0) (by simp) (by simp [alloc.vec.Vec.new]) (by simp) as ⟨p, p1, _⟩
    simp only [lift, bind_tc_ok]
    step as ⟨w1, v1⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w1 nm.to_slice (by simp [v1]; omega) as ⟨w2, v2⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w2 root.to_slice (by simp [v2, v1]; omega) as ⟨w3, v3⟩
    step as ⟨m, hm⟩
    step as ⟨s, hs, ls⟩
    have m0 : s.val = [] := List.eq_nil_of_length_eq_zero (by simp at hm ls p1; omega)
    refine spec_mono (Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w3 s (by simp [m0, v3, v2, v1]; omega)) fun w hw => ?_
    refine ⟨?_, by simp only [Slice.length, alloc.vec.Vec.length, hw, m0, v3, v2, v1, List.length_append, Rust.to_slice_val]; simp⟩
    rw [header_own (e3.1 c), hw, m0, v3, v2, v1]
    have := word at'.len (by simp [hl]) 0#u64 0 (by simp) (by omega)
    simpa [wds, alloc.vec.Vec.new] using this
  · rename_i c
    refine (spec_ok _).2 ?_
    have ll : l.val.length = pks.length := by simpa using congrArg List.length e1
    have nk' : n.val * pks.length ≤ 14 * 2 ^ 14 := Nat.mul_le_mul n14 h2
    unfold registered.header.Header.words
    step as ⟨b, hb⟩
    have hb' : b = false := by
      cases b
      · rfl
      · have : l.val = [] := by simpa using hb
        rw [this, List.length_nil] at ll; omega
    simp only [hb', Bool.false_eq_true, if_false]
    step with shift_spec 1#u64 32#i32 32 rfl (by norm_num) (by decide) as ⟨f, hf⟩
    step with labels_packed_spec l.deref n (by omega) n14 (leastOf pks) h2 (by simpa using e1)
      (fun i hi => (e2 i hi).trans_lt (hi.trans_le nk)) as ⟨p, p1, p2⟩
    simp only [lift, bind_tc_ok]
    step as ⟨w1, v1⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w1 nm.to_slice (by simp [v1]; omega) as ⟨w2, v2⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w2 root.to_slice (by simp [v2, v1]; omega) as ⟨w3, v3⟩
    step as ⟨m, hm⟩
    step as ⟨s, hs, ls⟩
    have em : m.val = (n.val * pks.length + 63) / 64 := by simp at hm; omega
    have ls' : s.val.length = (n.val * pks.length + 63) / 64 := by rw [← em]; simpa using ls
    refine spec_mono (Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w3 s (by simp [ls', v3, v2, v1]; omega)) fun w hw => ?_
    refine ⟨?_, by simp [hw, ls', v3, v2, v1]; omega⟩
    rw [header_labelled (fun h => c (e3.2 h)), hw, v3, v2, v1, wds_append, wds_append, wds_append, ← hn]
    have := word at'.len (by simp [hl]) f 1 (by simpa using hf) le_rfl
    have es : wds s.val = (List.range ((n.val * pks.length + 63) / 64)).map fun a =>
        .ofNat _ ((∑ i ∈ Finset.range pks.length, leastOf pks i * 2 ^ (n.val * i)) / 2 ^ (64 * a)) := by
      refine List.ext_getElem (by simp [ls']) fun j j1 j2 => Fin.ext ?_
      have hj : j < (n.val * pks.length + 63) / 64 := by simpa using j2
      have := p2 j (by omega)
      rw [getElem!_pos _ j (by omega)] at this
      simp only [wds, List.getElem_map, wd_val, List.getElem_range, Fin.val_ofNat, hs, List.slice, List.drop_zero,
        List.getElem_take, this, digit]
    rw [es]
    simpa [wds, alloc.vec.Vec.new] using this

/-! ## The name and the identifier -/

variable [X : Ext] {G : Aggregate.Registered.In suite → Aggregate.Flat3.Val} {T : Addr → Stream}
theorem listed_cell (hU : frames.Frames X.sha512 (both G T)) (t : Word) (ht : t = 0 ∨ t = 1) (l : List Word)
    (h : l.length ≤ 2 ^ 17) {d : Array U64 8#usize}
    (hd : Hashes (begun (if t = 0 then "aggregate/flat-name" else "aggregate/flat-id") 0 ++ le 8 l.length ++ bytesOf l) d) :
    fn d = Aggregate.Flat3.cv (G (none, .keys (Aggregate.Reader.cut (t :: l)))) := by
  have hc : (Aggregate.Reader.cut (t :: l)).1 = t :: l :=
    List.take_of_length_le (by simp only [List.length_cons, Aggregate.Reader.Nw]; omega)
  funext j
  have hj : j.val < 8 := j.2
  have := hU (.inl (none, .keys (Aggregate.Reader.cut (t :: l)))) j.val (by
    show j.val < if _ then 8 else 0
    rw [hc, if_pos (by rcases ht with rfl | rfl <;> simp)]; exact hj)
  rw [Framing.read, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at this
  refine (hd j hj).trans (Eq.trans ?_ (this.symm.trans ?_))
  · congr 3
    show _ = begun (if (Aggregate.Reader.cut (t :: l)).1.head? = some 0 then _ else _) 0 ++
      le 8 (Aggregate.Reader.cut (t :: l)).1.tail.length ++ bytesOf (Aggregate.Reader.cut (t :: l)).1.tail
    simp [hc]
  · exact dif_pos (show j.val < 216 by omega)

theorem list_name_cell (hU : frames.Frames X.sha512 (both G T)) (w : Slice U64) (h : w.length ≤ 2 ^ 17) :
    oracle.plain.list_name w ⦃ nm =>
      fn nm = Aggregate.Flat3.cv (G (none, .keys (Aggregate.Reader.cut (0 :: wds w.val)))) ⦄ := by
  unfold oracle.plain.list_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (call_spec _ "aggregate/flat-name" (by unfold Spells oracle.plain.NAME; decide) _ _ _
    (h.trans (by norm_num))) fun d hd => listed_cell hU 0 (.inl rfl) _ (by simpa using h) ?_
  simpa [fn_noKey, cast64] using hd

theorem header_digest_spec (hU : frames.Frames X.sha512 (both G T)) (w : Slice U64) (h : w.length ≤ 2 ^ 17) :
    registered.header.digest w ⦃ i => bytes i.val = idOf suite G (wds w.val) ⦄ := by
  have id : oracle.plain.keyed.flat_id w ⦃ d =>
      fn d = Aggregate.Flat3.cv (G (none, .keys (Aggregate.Reader.cut (1 :: wds w.val)))) ⦄ := by
    unfold oracle.plain.keyed.flat_id
    simp only [lift, bind_tc_ok]
    refine spec_mono (call_spec _ "aggregate/flat-id" (by unfold Spells oracle.plain.keyed.ID; decide) _ _ _
      (h.trans (by norm_num))) fun d hd => listed_cell hU 1 (.inr rfl) _ (by simpa using h) ?_
    rw [if_neg (by decide)]
    simpa [fn_noKey, cast64] using hd
  unfold registered.header.digest
  step as ⟨s, back, hs, hback⟩
  step with id as ⟨d, hd⟩
  step as ⟨s1, hs1⟩
  step with bytes_of_spec s1 (by rw [hs1]; simp) as ⟨v, hv⟩
  have lv : v.val.length = 64 := by
    have := congrArg List.length hv
    simpa [hs1] using this
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s v.deref (by simp [hs, lv]) as ⟨s3, h3⟩
  rw [hback, Array.from_slice_val _ _ (by rw [h3, Rust.deref_val, lv]; rfl), h3, Rust.deref_val, hv, idOf, ← hd,
    ofFn_fn (k := 8) d rfl, hs1, Rust.to_slice_val]

end Refine.FlatRegistered.Code
