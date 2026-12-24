import Refine.OutsideTables.Proof.Signer.Take
import Refine.OutsideTables.Proof.Signer.Sign
import Refine.OutsideTables.Proof.Keys
import Refine.OutsideTables.Proof.Pairs
import Refine.SeedEngine.Proof.Name
import Refine.Frazil.Proof.Profile
/-! # The other calls of a signer -/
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

theorem take_bytes_spec (W : Words64) {p} (row : Row p) {o} (f : Fits p o) : signer.take_bytes p o ⦃ r => r.val = takeLen p o ⦄ := by
  have z := sizes row
  have c : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
  obtain ⟨f0, -, f2, -⟩ := f
  unfold signer.take_bytes
  refine spec_bind (three _ _ (by simp)) fun a ha => spec_bind (keepers_spec W row) fun n hn => spec_bind (mul_ok _ _ (by simp; omega)) fun e he => ?_
  replace ha : a.val = count o 0 := ha
  replace he : e.val = 64 * keepers p := by rw [he, hn]; rfl
  have s1 : a.val * (2688 + e.val) ≤ 128 * 3688 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (add_ok _ _ (by omega)) fun i3 h3 => spec_bind (mul_ok _ _ (by rw [h3, c]; omega)) fun i4 h4 => spec_bind (three _ _ (by simp)) fun q hq => ?_
  replace hq : q.val = count o 2 := hq
  refine spec_bind (mul_ok _ _ (by simp; omega)) fun i6 h6 => spec_bind (keepers_spec W row) fun n' hn' => ?_
  have s2 : i6.val * n'.val ≤ (128 * 64) * 9 := Nat.mul_le_mul (by simp at h6; omega) (by omega)
  rw [h3, c] at h4
  refine spec_bind (mul_ok _ _ (by omega)) fun i8 h8 => spec_bind (add_ok _ _ (by omega)) fun i9 h9 => spec_mono (add_ok _ _ (by simp; omega)) fun r hr => ?_
  rw [hr, h9, h8, h4, h6, hn', he, ha, hq, takeLen]; simp; ring
theorem below_me (n S me : ℕ) (h : me < n) (c : S.testBit me) (w : n ≤ 64) : ((List.range n).filter S.testBit).idxOf me =
    ((List.range 64).filter (S &&& (2 ^ me - 1)).testBit).length := by
  have e (k : ℕ) (hk : me < k) : List.range k = List.range me ++ me :: List.range' (me + 1) (k - me - 1) := by
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, show k = me + (k - me - 1 + 1) by omega, ← List.range'_append_1]; simp
  rw [e n h, e 64 (by omega), List.filter_append, List.filter_append, List.filter_cons_of_pos c, List.idxOf_append, if_neg (by simp),
    List.idxOf_cons_self, zero_add, List.filter_eq_nil_iff (l := me :: _) |>.2 fun x hx => ?_, List.append_nil]
  · exact congrArg _ (List.filter_congr fun x hx => by simp [List.mem_range.1 hx])
  · simp only [List.mem_cons, List.mem_range'_1] at hx
    simp; omega
theorem idx_add {l : List ℕ} (m j : ℕ) : (l.map (m + ·)).idxOf (m + j) = l.idxOf j := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih, show (m + a == m + j) = (a == j) by simp]
theorem full_lend {N : Usize} (a : Array U8 N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a ()
      ⦃ s back => s.val = a.val ∧ ∀ t : Slice U8, t.val.length = N.val → (back t).val = t.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (Pₘ := (· = (a.to_slice, fun o => o))) ((spec_ok _).2 rfl) fun _ e => ?_
  subst e
  exact (spec_ok _).2 ⟨by simp, fun t c => by simp [Array.from_slice, c]⟩
theorem all_set {p : Profile} (row : Row p) : frazil.profile.Profile.all p.inner ⦃ r => r.val = setOf (everyone p) ⦄ := by
  refine spec_mono (Frazil.Proof.all_spec row.base.1) fun r e => e.trans ?_
  have := row.base.2.2.2
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq] at this
  rw [Frazil.everyone, this.2.1, setOf, everyone, List.toFinset_range, Nat.geomSum_eq le_rfl]; simp

variable {G : Signer} {m : Memory}
theorem then_of (h : Is G m) {G' m'} (n : Next G G' m') (f : FitMemory G.s.record.profile m') : Then G G' m' :=
  ⟨n.1, n.1 ▸ h.1, n.2, n.1 ▸ f⟩
theorem join_spec (W : Words64) (h : Is G m) (b : Slice U8) : Signer.join G b ⦃ r G' => match m.joins G.s (bytes b.val) with
    | .ok y => r = .Ok () ∧ Then G G' { m with salt := none, live := some y }
    | .error e => r = .Err e ∧ G' = G ⦄ := by
  obtain ⟨hs, h', f⟩ := id h
  have row := hs.record.row
  have z := sizes row
  have me := hs.me
  have big := umax W
  have fit {y} := fit_join f (b := bytes b.val) (y := y)
  rw [joins_eq, ← h'.salt.1] at fit ⊢
  unfold Signer.join
  cases es : G.salt with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some salt =>
  simp only [es, Option.map_some, Option.elim_some] at fit ⊢
  refine spec_bind (decodeRequest_spec b) fun r hr => ?_
  cases r with
  | Err e =>
    obtain ⟨rfl, c⟩ := hr
    simp only [dif_neg c, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  | Ok r =>
  have ex : ∃ r, SeedEngine.Formed r ∧ requestBytes r = bytes b.val := ⟨r, hr⟩
  have er : ex.choose = r := (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 hr.1 (by rw [ex.choose_spec.2, hr.2])).1
  simp only [dif_pos ex, er, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at fit ⊢
  refine spec_bind (order_decode_spec W row _) fun o ho => ?_
  rw [deref_val] at ho
  generalize eo : orderOf _ _ = o' at ho fit
  rcases o' with e | o' <;> rcases o with o | _ <;> try exact ho.elim
  · cases ho; simp only [bind_tc_ok, passed_on]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain rfl : o = o' := ho
  have lb : r.body.val.length = 16 + 64 * G.s.record.profile.t.val := by
    by_contra c; simp [orderOf, c] at eo
  have ad := (order_fits eo).2.2.2.2.2.2
  simp only [Except.bind, bind_tc_ok, array_eq, ← apply_ite ok] at fit ⊢
  refine spec_mono (P₀ := fun x => (Joins G.s m (bytes salt.val) r o → ∃ d : Digest, bytes d.val = rid r [] ∧
    x = (.Ok (), { G with salt := none, live := some (d, o) })) ∧ (¬ Joins G.s m (bytes salt.val) r o → x = (.Err .Order, G))) ?_ fun x ⟨a, c⟩ => ?_
  swap
  · by_cases q : Joins G.s m (bytes salt.val) r o
    · obtain ⟨d, hd, rfl⟩ := a q
      rw [if_pos q] at fit ⊢
      exact ⟨rfl, then_of h ⟨rfl, ⟨rfl, h'.salt.2⟩, by simp [hd], h'.stock, h'.lists⟩ (fit rfl)⟩
    · rw [c q, if_neg q]; exact ⟨rfl, rfl⟩
  clear fit
  step as ⟨j, hj⟩
  have j64 : j.val < 64 := by omega
  have p64 : 2 ^ j.val < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two j64
  step as ⟨i, hi⟩
  replace hi : i.val = 2 ^ j.val := by rw [hi, Nat.one_shiftLeft, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt p64
  have := Nat.two_pow_pos j.val
  step as ⟨i1, h1⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i3, h3⟩
  have : i3.val ≤ 64 := h3 ▸ (List.length_filter_le _ _).trans (by simp)
  have cast : (UScalar.cast .Usize i3).val = i3.val := by scalar_tac
  refine spec_bind (mul_ok _ _ (by simp; omega)) fun i5 h5 => spec_bind (add_ok _ _ (by simp at h5 ⊢; omega)) fun a ha => ?_
  have mem : G.s.me.val ∈ numbers G.s.record.profile o.signers.val ↔ o.signers.val.testBit j.val := by
    simp only [numbers, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨x, c, e⟩ => (show x = j.val by omega) ▸ c.2, fun c => ⟨j.val, ⟨by omega, c⟩, by omega⟩⟩
  have place (c : o.signers.val.testBit j.val) : a.val = 16 + 64 * (numbers G.s.record.profile o.signers.val).idxOf G.s.me.val := by
    rw [ha, h5, cast, h3, UScalar.val_and, h1, hi, ← below_me _ _ _ (show j.val < G.s.record.profile.n.val by omega) c (by omega), numbers,
      show G.s.me.val = G.s.record.profile.m.val + j.val by omega, idx_add]; rfl
  rw [show ∀ (c : Prop) [Decidable c] (x y : Bool), (if c then (G.s.record.group, x) else (G.s.record.group, y)) = (G.s.record.group, if c then x else y) from
    fun c _ x y => by split <;> rfl]
  simp only [uncurry_apply_pair]
  generalize hn : (if decide (r.kid = G.s.record.kid) = true then decide (r.setup = G.s.record.group.setup) else false) = names
  replace hn : names = true ↔ r.kid = G.s.record.kid ∧ r.setup = G.s.record.group.setup := by rw [← hn]; by_cases c : r.kid = G.s.record.kid <;> simp [c]
  refine spec_bind (all_set row) fun all hall => spec_bind (Pₘ := fun s => s = true ↔ r.preparers.val = setOf (everyone G.s.record.profile) ∧
    r.outsiders.val = 0 ∧ o.signers.val.testBit j.val) ?_ fun sets hsets => ?_
  · split
    · split
      · step as ⟨x, hx⟩
        rw [← hall, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and, hx, Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two, bne_iff_ne]
        simp_all
      · exact (spec_ok _).2 (by simp; scalar_tac)
    · exact (spec_ok _).2 (by simp; scalar_tac)
  split
  swap
  · rename_i c
    exact (spec_ok _).2 ⟨fun q => (c (hn.2 ⟨q.1, q.2.1⟩)).elim, fun _ => by rw [← es]⟩
  split
  swap
  · exact (spec_ok _).2 ⟨fun q => (‹¬ _› (hsets.2 ⟨q.2.2.1, q.2.2.2.1, mem.1 q.2.2.2.2.1⟩)).elim, fun _ => by rw [← es]⟩
  obtain ⟨s1, s2, s3⟩ := hsets.1 ‹_›
  have ea := place s3
  have lt := List.idxOf_lt_length_of_mem (mem.2 s3)
  rw [ad.2] at lt
  refine spec_bind (add_ok _ _ (by simp; omega)) fun i7 h7 => spec_bind (vec_range _ a i7 (len := 64) h7 (by omega)) fun t ⟨ht, _⟩ => ?_
  have ne : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 t salt = ok (!decide (bytes t.val = bytes salt.val)) := by
    simp only [Slice.Insts.CoreCmpPartialEqArray.ne, bytes_inj, core.cmp.sameList,
      core.cmp.listEq_lawful core.cmp.PartialEqU8 fun x y => by simp [core.cmp.impls.PartialEqU8.eq]]
    split
    · exact bind_tc_ok ..
    · rw [decide_eq_false fun e => by simp_all]; exact bind_tc_ok ..
  rw [ne, bind_tc_ok, ht, ea]
  have c64 : signer.MOST_HELD.val = 64 := by simp [signer.MOST_HELD]
  have ls : G.stock.val.length = m.stock.length := congrArg _ h'.stock
  split
  · exact (spec_ok _).2 ⟨fun q => by have := q.2.2.2.2.2.1; simp_all [piece], fun _ => by rw [← es]⟩
  split
  · exact (spec_ok _).2 ⟨fun q => by have := q.2.2.2.2.2.2; scalar_tac, fun _ => by rw [← es]⟩
  rename_i c2 c3
  have all : Joins G.s m (bytes salt.val) r o :=
    ⟨(hn.1 ‹_›).1, (hn.1 ‹_›).2, s1, s2, mem.2 s3, by simpa [piece] using c2, by scalar_tac⟩
  have := requestBytes_length r
  rw [hr.2, bytes_length] at this
  exact spec_bind (nameRequest_spec r _ (this ▸ b.property)) fun d hd => (spec_ok _).2 ⟨fun _ => ⟨d, hd, rfl⟩, fun q => (q all).elim⟩
theorem take_step (W : Words64) (h : Is G m) (b : Slice U8) : Signer.take G b ⦃ r G' => match m.live with
    | none => r = .Err .Order ∧ G' = G
    | some (rid, o) => match m.taking G.s rid o (bytes b.val) with
      | .error e => r = .Err e ∧ Then G G' { m with live := none }
      | .ok _ => r = .Ok () ∧ ∃ h, Stocks G.s.record.profile o (bytes b.val) rid h ∧ Then G G' { m with live := none, stock := m.stock ++ [h] } ⦄ := by
  obtain ⟨hs, h', f⟩ := id h
  have row := hs.record.row
  have z := sizes row
  have big := usize_big
  have lv := h'.live
  simp only [Signer.take, live_eq, lasting_holds, bind_tc_ok, if_true, core.option.Option.take, uncurry_apply_pair]
  cases el : G.live with
  | none => rw [← lv, el]; exact (spec_ok _).2 ⟨rfl, by rw [← el]⟩
  | some y =>
  obtain ⟨rid, o⟩ := y
  rw [el, Option.map_some] at lv
  have fo := f.caps.2.2 _ lv.symm
  have drop : Then G { G with live := none } { m with live := none } := then_of h ⟨rfl, h'.salt, rfl, h'.stock, h'.lists⟩ (fit_drop f _)
  simp only [← lv, Memory.taking, takes, bytes_length, lift, bind_tc_ok]
  refine spec_bind (batch_spec _ _ (by simp)) fun x hx => ?_
  replace hx : x.isSome = (m.stock.find (bytes rid.val)).isSome := by rw [← h'.stock, ← Array.val_to_slice rid, ← hx, Option.isSome_map]
  rw [← hx]
  cases x with
  | some _ => exact (spec_ok _).2 ⟨rfl, drop⟩
  | none =>
  have new : bytes rid.val ∉ m.stock.map ridOf := fun q => by
    obtain ⟨y, a, c⟩ := List.mem_map.1 q
    rw [Store.find, List.findIdx?_isSome, eq_comm] at hx
    exact Bool.false_ne_true (hx.symm.trans (List.any_eq_true.2 ⟨y, a, by simp [c]⟩))
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  refine spec_bind (take_bytes_spec W row fo) fun n hn => ?_
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, drop⟩
  have lb : b.val.length = takeLen G.s.record.profile o := by scalar_tac
  rw [if_neg (not_not.2 lb)]
  refine spec_bind (taken_spec W row rid fo b lb) fun _ ⟨y, l, e, st, hl⟩ => ?_
  subst e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  generalize hg : (fun a => verdictMac (layerAt G.s)[a]! (bytes rid.val) (shownBy G.s.record.profile o (bytes b.val) a) a G.s.me.val) = g
  refine spec_bind (Pₘ := fun w => bytes w.val.val = xorAll ((everyone G.s.record.profile).map g)) ?_ fun w hw => ?_
  · unfold Signer.take_loop
    refine index_loop _ (fun k (w : zeroize.Zeroizing (Array U8 32#usize)) => bytes w.val.val = xorAll ((List.range k).map g)) _ _ _ _ (by simp)
      (by simp [xorAll, zeros, bytes]; rfl) ?_ ?_
    · intro a it it' w ha e q
      have ll : l.val.length = G.s.record.profile.m.val := by simpa [owned] using congrArg List.length hl
      simp only [Signer.take_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.index_slice_index, uncurry_apply_pair, lift]
      refine spec_bind (key_at _ a (by rw [hs.layer]; omega)) fun key hkey => spec_bind (alloc.vec.Vec.index_usize_spec l a (show a.val < l.val.length by omega))
        fun v hv => spec_bind (verdict_spec W ..) fun mac hm => ?_
      refine spec_bind (full_lend _) fun ⟨u, back⟩ ⟨eu, bu⟩ => ?_
      have lu : u.val.length = 32 := eu ▸ w.val.property
      refine spec_bind (xor_spec u _ (by simp [lu])) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have lt : t.val.length = 32 := by rw [← bytes_length, ht, xorBytes_length]; simp [lu]
      rw [bu t lt, ht, eu, q, List.range_succ, List.map_append, List.map_singleton, xorAll_concat, ← hg, Array.val_to_slice, hm, hkey, deref_val, hv, owned_at hl]
      rfl
    · intro it it' w e q
      simp only [Signer.take_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  refine spec_bind (Pₘ := fun x => x.val = w.val.val) ((spec_ok _).2 (by simp)) fun u eu => ?_
  have l32 : 32 ≤ b.val.length := by rw [lb, takeLen]; omega
  step as ⟨i4, h4⟩
  step as ⟨t, ht, _⟩
  refine spec_bind (same_spec u t) fun c hc => ?_
  rw [← bytes_inj, eu, hw, ht, bytes_drop, show i4.val = b.val.length - 32 by scalar_tac, eq_comm (b := List.drop _ _)] at hc
  split
  · rw [if_pos (hc.1 ‹_›)]
    have cap := f.caps.1
    have ls : G.stock.val.length = m.stock.length := congrArg _ h'.stock
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => (spec_ok _).2 ⟨rfl, y, st, rfl, hs,
      ⟨h'.salt, rfl, h'.stock ▸ hv, h'.lists⟩, fit_take f lv.symm (by simpa using lb) st new⟩
  · rw [if_neg fun q => ‹¬ _› (hc.2 q)]; exact (spec_ok _).2 ⟨rfl, drop⟩

end Refine.OutsideTables.Proof.Sign
