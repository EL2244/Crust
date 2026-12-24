import Refine.SeedEngine.Proof.Long.Pour
import Refine.SeedEngine.Proof.Long.Spares
/-! # The spares of refused strings -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

variable {S : Type} {inst : long.Strings S} {J : List ℕ → ℕ → S → Prop} {x : ℕ → ℕ} {short : Bool}

theorem Mends.listed (hm : Mends inst x J) {l i s} (h : J l i s) :
    ∃ r, inst.refused s = ok r ∧ r.val.length = l.length ∧ ∀ j (p : j < r.val.length), r.val[j].val = l[j]! ∧ l[j]! < 2 ^ 60 := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (hm l i s h).2.1
  refine ⟨r, e, by simp, fun j p => ?_⟩
  have p' : j < (nats r.val).length := by simpa using p
  exact ⟨by simp [nats, p], by rw [getElem!_pos (nats r.val) j p']; exact (hm _ i s h).1 _ (List.getElem_mem _)⟩
theorem numbers_aes (W : Words64) (hm : Mends inst x J) (hs : inst.SHORT = ok short) {l i s} (h : J l i s) (here done first : Usize)
    (v : alloc.vec.Vec (Array U8 16#usize)) (hv : here.val ≤ v.val.length) (hd : done.val + here.val ≤ l.length) (hf : first.val < 2 ^ 60) :
    long.Reader.pour_strings_loop0_loop0 inst ⟨0#usize, here⟩ v s done first ⦃ r => r.val.length = v.val.length ∧
      ∀ k < here.val, bytes (r.val[k]!).val = le 16 (2 ^ 64 * (1 + 8 * short.toNat) + (first.val + l[done.val + k]!)) ⦄ := by
  unfold long.Reader.pour_strings_loop0_loop0
  obtain ⟨r, er, hr, hl⟩ := Mends.listed hm h
  have hW : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  have := Bool.toNat_le short
  refine index_loop _ (fun n (y : alloc.vec.Vec (Array U8 16#usize)) => y.val.length = v.val.length ∧
    ∀ k < n, bytes (y.val[k]!).val = le 16 (2 ^ 64 * (1 + 8 * short.toNat) + (first.val + l[done.val + k]!))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' y hn e ⟨h1, h2⟩
    simp only [long.Reader.pour_strings_loop0_loop0.body, e, er, hs, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨a, ea⟩
    have ha := hl j.val (by omega)
    rw [← ea] at ha
    step as ⟨p, ep⟩
    step*
    refine ⟨_, rfl, by simp [index_mut_back_post, h1], fun k hk => ?_⟩
    rw [index_mut_back_post, alloc.vec.Vec.set_val_eq]
    by_cases c : k = n.val
    · rw [c, getElem!_pos _ n.val (by simp; omega), List.getElem_set_self, counter_bytes a_post i8_post i6_post i7_post (by omega),
        ep, ha.1, ej, i5_post, i4_post, i3_post]
    · rw [← h2 k (by omega)]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
  · rintro it it' y e h
    simp only [long.Reader.pour_strings_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem replace_aes (W : Words64) [X : Ext] {aes} (A : Aes X aes) (key : Array U8 64#usize) (here done first : Usize)
    (hm : Mends inst (fun n => spare aes .Aes (bytes key.val) short (first.val + n)) J) (hs : inst.SHORT = ok short) {l s} (h : J l done.val s)
    (v : alloc.vec.Vec (Array U8 16#usize)) (hv : here.val ≤ v.val.length) (hd : done.val + here.val ≤ l.length) (hf : first.val < 2 ^ 60)
    (hb : ∀ k < here.val, bytes (v.val[k]!).val =
      read (longTape aes .Aes (bytes key.val)) (16 * (2 ^ 64 * (1 + 8 * short.toNat) + (first.val + l[done.val + k]!))) 16) :
    long.Reader.pour_strings_loop0_loop1 inst ⟨0#usize, here⟩ v key s done first ⦃ J l (done.val + here.val) ⦄ := by
  unfold long.Reader.pour_strings_loop0_loop1
  have hW : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  refine index_loop _ (fun n y => J l (done.val + n) y) _ _ _ _ (by simp) h ?_ ?_
  · rintro n it it' y hn e h
    obtain ⟨r, er, hr, hl⟩ := Mends.listed hm h
    simp only [long.Reader.pour_strings_loop0_loop1.body, e, er, hs, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨a, ea⟩
    have ha := hl j.val (by omega)
    rw [← ea] at ha
    step as ⟨p, ep⟩
    step as ⟨b, eb⟩
    step as ⟨t, et⟩
    step with first_good_spec t short (by simp [et]) as ⟨o, eo⟩
    have hp : p.val = first.val + l[done.val + n.val]! := by rw [ep, ha.1, ej]
    cases o with
    | none =>
      dsimp only
      step as ⟨j', ej'⟩
      step with spare_spec A as ⟨z, ez⟩
      step with (hm l _ y h).2.2 j' z ej' (by omega) (by rw [ez, hp]) as ⟨y', hy⟩
      exact ⟨_, rfl, hy⟩
    | some z =>
      dsimp only
      step as ⟨j', ej'⟩
      have ez : z.val = spare aes .Aes (bytes key.val) short (first.val + l[done.val + n.val]!) := by
        rw [spare, spares, List.range_succ_eq_map, List.flatMap_cons, Nat.zero_add, ← hb _ hn,
          firstGood_append (x := z.val) _ (by simp) (by rw [← getElem!_pos v.val n.val (by omega)] at eb; rw [← eb, ← Array.val_to_slice b, ← et, ← eo]; rfl)]
        rfl
      step with (hm l _ y h).2.2 j' z ej' (by omega) ez as ⟨y', hy⟩
      exact ⟨_, rfl, hy⟩
  · rintro it it' y e h
    simp only [long.Reader.pour_strings_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem side_val : long.SIDE.val = 64 := by unfold long.SIDE; rfl
theorem page_val : long.PAGE.val = 68 := by unfold long.PAGE; rfl
theorem mend_aes (W : Words64) [X : Ext] {aes} (A : Aes X aes) (key : Array U8 64#usize) (first : Usize)
    (hm : Mends inst (fun n => spare aes .Aes (bytes key.val) short (first.val + n)) J) (hs : inst.SHORT = ok short) {l s} (h : J l 0 s)
    (v w : alloc.vec.Vec (Array U8 16#usize)) (hv : v.val.length = long.SIDE.val) (hw : w.val.length = long.SIDE.val) (hf : first.val < 2 ^ 60)
    (c : ext.Cipher) (hc : bytes c.key = (bytes key.val).take 32) :
    long.Reader.pour_strings_loop0 inst v w key s 0#usize first c ⦃ v' w' s' =>
      v'.val.length = long.SIDE.val ∧ w'.val.length = long.SIDE.val ∧ J l l.length s' ⦄ := by
  unfold long.Reader.pour_strings_loop0
  have := side_val
  refine loop.spec_decr_nat (fun x => l.length - x.2.2.2.val) (fun x => x.1.val.length = long.SIDE.val ∧ x.2.1.val.length = long.SIDE.val ∧
    x.2.2.2.val ≤ l.length ∧ J l x.2.2.2.val x.2.2.1) _ _ _ ?_ ⟨hv, hw, by simp, h⟩
  rintro ⟨v, w, s, d⟩ ⟨hv, hw, hd, h⟩
  dsimp only at hv hw hd h
  obtain ⟨r, er, hr, hl⟩ := Mends.listed hm h
  simp only [long.Reader.pour_strings_loop0.body, er, bind_tc_ok]
  split
  · step as ⟨i, ei⟩
    refine spec_bind (Pₘ := fun here : Usize => 0 < here.val ∧ here.val ≤ 64 ∧ d.val + here.val ≤ l.length) ?_ fun here ⟨k1, k2, k3⟩ => ?_
    · split
      · step*
        scalar_tac
      · refine (spec_ok _).2 (by scalar_tac)
    step with numbers_aes W hm hs h here d first v (by omega) k3 hf as ⟨v2, e1, e2⟩
    step as ⟨s2, e3, e4⟩
    step as ⟨s3, back, e5, e6, e7⟩
    step with A.encrypt c s2 s3 (by scalar_tac) as ⟨s4, e8⟩
    have l4 : s4.val.length = here.val := by simpa [← e4] using congrArg List.length e8
    have e9 : (back s4).val = s4.val ++ w.val.drop here.val := by
      rw [e7, ← l4]; simp [List.setSlice!, Nat.min_eq_left (show s4.val.length ≤ w.val.length by omega)]
    have l5 : (back s4).val.length = long.SIDE.val := by rw [e9]; simp; omega
    step with replace_aes W A key here d first hm hs h (back s4) (by omega) k3 hf (fun k hk => by
      have := List.getElem_of_eq e8 (i := k) (by simpa [l4] using hk)
      simp only [List.getElem_map, e3, List.slice, List.drop_zero, List.getElem_take] at this
      rw [longTape, counter_block, ← e2 k hk, ← hc, getElem!_pos v2.val k (by omega), ← this, e9,
        getElem!_pos _ k (by simp; omega), List.getElem_append_left]) as ⟨s', hs'⟩
    step as ⟨d', ed⟩
    exact ⟨by omega, l5, by omega, ed ▸ hs', by omega⟩
  · refine (spec_ok _).2 ⟨hv, hw, ?_⟩
    rwa [show l.length = d.val by scalar_tac]
theorem numbers_keccak (W : Words64) (hm : Mends inst x J) {l i s} (h : J l i s) (here done first : Usize)
    (v : Array U64 4#usize) (hv : here.val ≤ 4) (hd : done.val + here.val ≤ l.length) (hf : first.val < 2 ^ 60) :
    long.Reader.pour_strings_loop1_loop0 inst ⟨0#usize, here⟩ s done first v ⦃ r =>
      ∀ k < here.val, (r.val[k]!).val = first.val + l[done.val + k]! ⦄ := by
  unfold long.Reader.pour_strings_loop1_loop0
  obtain ⟨r, er, hr, hl⟩ := Mends.listed hm h
  have hW : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  refine spec_mono (fill_loop _ (fun k (y : U64) => y.val = first.val + l[done.val + k]!) _ _ _ (by simp) hv ?_ ?_)
    fun r h k hk => h.1 k (by simp) hk
  · intro n it it' y _ hn e _ _
    simp only [long.Reader.pour_strings_loop1_loop0.body, e, er, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨a, ea⟩
    have ha := hl j.val (by omega)
    rw [← ea] at ha
    step as ⟨p, ep⟩
    step as ⟨c, ec⟩
    step as ⟨z, ez⟩
    exact ⟨c, by rw [ec, usize_cast_u64, ep, ha.1, ej], by rw [ez]⟩
  · intro it it' y e
    simp [long.Reader.pour_strings_loop1_loop0.body, e]
theorem replace_keccak {aes} (key : Array U8 64#usize) (here done first : Usize)
    (hm : Mends inst (fun n => spare aes .Keccak (bytes key.val) short (first.val + n)) J) (hs : inst.SHORT = ok short) {l s} (h : J l done.val s)
    (r : long.Reader) (hr : r.pages.val.length = 4 * 1088) (hv : here.val ≤ 4) (hd : done.val + here.val ≤ l.length)
    (hb : ∀ k < here.val, ((bytes r.pages.val).drop (1088 * k)).take 128 =
      spares aes .Keccak (bytes key.val) short (first.val + l[done.val + k]!)) :
    long.Reader.pour_strings_loop1_loop1 inst ⟨0#usize, here⟩ r s done ⦃ r' s' => r' = r ∧ J l (done.val + here.val) s' ⦄ := by
  unfold long.Reader.pour_strings_loop1_loop1
  have := page_val
  refine index_loop _ (fun n y => J l (done.val + n) y) _ _ _ _ (by simp) h ?_ ?_
  · rintro n it it' y hn e h
    obtain ⟨t, -, ht, -⟩ := Mends.listed hm h
    simp only [long.Reader.pour_strings_loop1_loop1.body, e, hs, bind_tc_ok]
    step as ⟨j, ej⟩
    have hj : j.val = 1088 := by omega
    have hb' : j.val * n.val ≤ 1088 * 3 := by rw [hj]; omega
    step as ⟨a, ea⟩
    rw [hj] at ea
    step as ⟨u, eu, eu'⟩
    have hu : 128 ≤ u.val.length := by rw [eu, List.length_drop]; omega
    step as ⟨page, ep, ep'⟩
    step as ⟨j', ej'⟩
    step with first_good_spec page short (by scalar_tac) as ⟨o, eo⟩
    simp only [Std.lift, bind_tc_ok]
    have ez : (core.option.Option.unwrap_or o 0#u32).val = spare aes .Keccak (bytes key.val) short (first.val + l[done.val + n.val]!) := by
      rw [spare, ← hb _ hn, ← bytes_drop, ← bytes_take, ← ea, ← eu, show u.val.take 128 = page.val by simp [ep, List.slice], ← eo]
      cases o <;> rfl
    step with (hm l _ y h).2.2 j' _ ej' (by omega) ez as ⟨y', hy⟩
    exact ⟨_, rfl, hy⟩
  · rintro it it' y e h
    simp only [long.Reader.pour_strings_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
theorem mend_keccak (W : Words64) {aes} (key : Array U8 64#usize) (first : Usize)
    (hm : Mends inst (fun n => spare aes .Keccak (bytes key.val) short (first.val + n)) J) (hs : inst.SHORT = ok short) {l s} (h : J l 0 s)
    {r form} (hr : Reads r form) (hf : first.val < 2 ^ 60) :
    long.Reader.pour_strings_loop1 inst r key s 0#usize first ⦃ r' s' => Reads r' form ∧ J l l.length s' ⦄ := by
  unfold long.Reader.pour_strings_loop1
  have := lanes_val
  have := Bool.toNat_le short
  refine loop.spec_decr_nat (fun x => l.length - x.2.2.val) (fun x => Reads x.1 form ∧ x.2.2.val ≤ l.length ∧ J l x.2.2.val x.2.1)
    _ _ _ ?_ ⟨hr, by simp, h⟩
  rintro ⟨r, s, d⟩ ⟨hr, hd, h⟩
  dsimp only at hr hd h
  obtain ⟨t, et, ht, hl⟩ := Mends.listed hm h
  simp only [long.Reader.pour_strings_loop1.body, et, hs, bind_tc_ok]
  split
  · step as ⟨i, ei⟩
    refine spec_bind (Pₘ := fun here : Usize => 0 < here.val ∧ here.val ≤ 4 ∧ d.val + here.val ≤ l.length) ?_ fun here ⟨k1, k2, k3⟩ => ?_
    · split
      · step*
        scalar_tac
      · refine (spec_ok _).2 (by scalar_tac)
    step with numbers_keccak W hm h here d first (Array.repeat 4#usize 0#u64) k2 k3 hf as ⟨n, en⟩
    step as ⟨b, eb⟩
    step as ⟨high, eh⟩
    step with turn_spec hr key n high 1#usize (by simp) as ⟨r1, hr1, e1⟩
    step with replace_keccak key here d first hm hs h r1 hr1.pages k2 k3 (fun k hk => by
      have := congrArg (List.take 128) (e1 k (by omega))
      rw [List.take_take, ← List.drop_zero (l := read _ _ _), read_slice _ _ _ _ _ (by simp), eh, eb, en k hk] at this
      refine this.trans (read_congr fun j hj => ?_)
      simp only [longTape]
      rw [(Refine.Mldsa.Sponge.mul_add_div' 1088 _ j (by omega)).1, (Refine.Mldsa.Sponge.mul_add_div' 1088 _ j (by omega)).2]
      simp) as ⟨r2, s', e2, hs'⟩
    step as ⟨d', ed⟩
    exact ⟨e2 ▸ hr1, by omega, ed ▸ hs', by omega⟩
  · refine (spec_ok _).2 ⟨hr, ?_⟩
    rwa [show l.length = d.val by scalar_tac]
theorem pour_strings_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {r form} (h : Reads r form) (key : Array U8 64#usize)
    (first count : Usize) {S : Type} {I : ℕ → S → Prop} (sink : S) (hc : first.val + count.val < 2 ^ 56) (h0 : I 0 sink)
    (inst : long.Strings S) {short J} (hs : inst.SHORT = .ok short)
    (hk : Keeps inst.extSinkInst (longTape aes form (bytes key.val)) first.val count.val I) (hj : ∀ s, I count.val s → ∃ l, J l 0 s)
    (hm : Mends inst (fun n => spare aes form (bytes key.val) short ((if short then 12 else 4) * first.val + n)) J) :
    long.Reader.pour_strings inst r key first count sink ⦃ r' s => Reads r' form ∧ ∃ l, J l l.length s ⦄ := by
  unfold long.Reader.pour_strings
  have hW : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  rw [hs, bind_tc_ok]
  refine spec_bind (Pₘ := fun i : Usize => i.val = if short then 12 else 4) (by cases short <;> simp) fun i ei => ?_
  have hi : i.val ≤ 12 := by rw [ei]; split <;> omega
  have hb : first.val * i.val < 2 ^ 60 := by nlinarith
  step as ⟨f, ef⟩
  rw [← ei, Nat.mul_comm, ← ef] at hm
  have hf := h.form
  cases form
  · simp only [hf, keys.Long.Insts.CoreCmpPartialEqLong.eq, bind_tc_ok, decide_true, if_true]
    step as ⟨k, ek, ek'⟩
    rw [A.new k (by simpa using ek'), bind_tc_ok]
    have hkey : bytes k.val = (bytes key.val).take 32 := by simp [ek, List.slice, bytes_take]
    step as ⟨c, ec⟩
    obtain ⟨n, n1, n2, hp⟩ := A.pour
    have hc' : c.val = first.val := by rw [ec, usize_cast_u64]
    rw [hp _ _ _ _ _ _ (by omega), hc', hkey]
    refine spec_bind (handOver_spec W n1 n2 (by omega) hk h0) fun s1 h1 => ?_
    obtain ⟨l, hl⟩ := hj s1 h1
    step with mend_aes W A key f hm hs hl r.numbers r.blocks h.numbers h.blocks (by omega) ⟨k.val⟩ hkey as ⟨v, w, s2, e1, e2, e3⟩
    exact ⟨⟨rfl, h.start, h.pages, e1, e2⟩, l, e3⟩
  · have e : keys.Long.Insts.CoreCmpPartialEqLong.eq r.long .Aes = ok false := hf ▸ Reader.keccak_aes
    simp only [e, bind_tc_ok, Bool.false_eq_true, if_false]
    step with pour_spec W A h key first count sink hc h0 _ hk as ⟨r1, s1, e1, h1⟩
    obtain ⟨l, hl⟩ := hj s1 h1
    exact spec_mono (mend_keccak W key f hm hs hl e1 (by omega)) fun _ e => ⟨e.1, l, e.2⟩

end Refine.SeedEngine.Proof
