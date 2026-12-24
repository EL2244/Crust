import Refine.SeedEngineFirm.Proof.Dispute.Rings.Points
/-! # Laws on small values that follow from the others -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan} {b : field.Base} {m : ℕ}

/-! ## The calls -/
theorem IsBase.cases (A : Algebra C P) (h : IsBase C P b) : (C.cls = 0 ∧ b.«class» = .Bits) ∨ (C.cls = 1 ∧ b.«class» = .Long) ∨
    (C.cls = 2 ∧ b.«class» = .Short) ∨ (C.cls = 3 ∧ b.«class» = .Wide) := by
  have := A.shape.2.2.2.2.2.2.1
  rw [h.1, classAt, show classOf C.whole = C.cls from rfl]
  generalize C.cls = c at *
  interval_cases c <;> simp
theorem IsBase.deg (h : IsBase C P b) : 2 ≤ deg P ∧ deg P ≤ 8 ∧ b.e.m.val = deg P := by
  obtain ⟨d, e, -⟩ := h.2
  rcases d with d | d | d <;> omega
theorem Sizes.two (S : Sizes C (deg P)) (A : Algebra C P) (hb : IsBase C P b) : 1 < C.top ∧ C.top ≤ 2 ^ 24 := by
  have := hb.deg
  have h1 : 1 < 2 ^ deg P := Nat.one_lt_two_pow (by omega)
  have h2 : 2 ^ deg P ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [S.top]
  rcases hb.cases A with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  exacts [⟨h1, h2⟩, by norm_num [q], by norm_num, by norm_num]
theorem isPt_get (A : Algebra C P) {a y} (h : C.IsPt a y) (k : ℕ) : (nats a.val)[k]! = (C.coords y)[k]! := by
  obtain ⟨c, e⟩ := isPt_coords A h
  by_cases hk : k < C.parts
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (c.1 ▸ hk), List.getElem!_eq_getElem?_getD]
  · rw [isPt_clear h k (by omega), getElem!_neg (C.coords y) k (by rw [c.1]; exact hk)]; rfl
theorem isPt_lt (A : Algebra C P) {a y} (h : C.IsPt a y) (h0 : 0 < C.top) (k : ℕ) : (C.coords y)[k]! < C.top := by
  obtain ⟨c, -⟩ := isPt_coords A h
  by_cases hk : k < (C.coords y).length
  · rw [getElem!_pos (C.coords y) k hk]; exact c.2.1 _ (List.getElem_mem _)
  · rw [getElem!_neg (C.coords y) k hk]; exact h0
section
variable (S : Sizes C (deg P)) (A : Algebra C P) (hb : IsBase C P b)
include S A hb
theorem Sizes.coordinate {a x} (k n : Usize) (h : C.IsPt a x) (hk : k.val < 8) (hn : n.val ≤ 22) :
    field.Base.coordinate b a k n ⦃ r => r.val = C.coordinate x k.val n.val ∧ r.val < C.top ⦄ := by
  have t := (S.two A hb).1
  have lt := isPt_lt A h (by omega)
  unfold field.Base.coordinate Dead.coordinate Dead.Wide
  rcases hb.cases A with ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ <;> simp only [c, e, if_true, OfNat.ofNat_ne_zero, if_false, one_ne_zero,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff]
  · refine spec_bind (word_at a _ (by simp)) fun i ei => ?_
    step as ⟨j, ej⟩
    have : (j &&& 1#u64).val = j.val % 2 ^ 1 := Scalar.and_low (by simp)
    rw [this, ej, ei, isPt_get A h, Nat.shiftRight_eq_div_pow]
    exact ⟨rfl, by omega⟩
  · exact spec_mono (word_at a _ (by simp)) fun i ei => by rw [ei, isPt_get A h]; exact ⟨rfl, lt _⟩
  · exact spec_mono (word_at a _ (by simp)) fun i ei => by rw [ei, isPt_get A h]; exact ⟨rfl, lt _⟩
  · refine spec_bind (word_at a _ hk) fun i ei => spec_bind (Batch.Proof.mask_spec n (by omega)) fun j ej => (spec_ok _).2 ?_
    rw [Scalar.and_low ej, ei, isPt_get A h]
    exact ⟨rfl, (Nat.mod_le _ _).trans_lt (lt _)⟩
theorem Sizes.agree {a x} (n : Usize) (h : C.IsPt a x) (hn : n.val ≤ 22) :
    field.Base.cut b a n ⦃ r => (nats r.val = List.replicate 8 0 ↔ C.Agree n.val x 0) ⦄ := by
  obtain ⟨c, e⟩ := isPt_coords A h
  have p := A.shape.2.1
  have l := c.1
  unfold Dead.Agree
  rw [sub_zero]
  by_cases w : C.Wide
  · refine spec_mono (cut_wide (hb.wide.2 w) a n (by omega)) fun r er => ?_
    rw [er, e, List.eq_replicate_iff]
    simp only [if_pos w, List.map_append, List.map_replicate, Nat.zero_mod, List.length_append, List.length_map, List.length_replicate,
      List.mem_append, List.mem_map, List.mem_replicate]
    exact ⟨fun k c hc => k.2 _ (.inl ⟨c, hc, rfl⟩), fun k => ⟨by omega, fun y hy => hy.elim (fun ⟨c, hc, e⟩ => e ▸ k c hc) (·.2)⟩⟩
  · refine spec_mono (cut_plain (mt hb.wide.1 w) a n) fun r er => ?_
    rw [er, e, List.eq_replicate_iff]
    simp only [if_neg w, List.length_append, List.length_replicate, List.mem_append, List.mem_replicate]
    exact ⟨fun k c hc => k.2 _ (.inl hc), fun k => ⟨by omega, fun y hy => hy.elim (k y) (·.2)⟩⟩
theorem Sizes.size : field.Base.bytes b ⦃ r => r.val = C.parts * C.width ⦄ := by
  have := hb.deg
  unfold field.Base.bytes
  rw [S.parts, S.width, Dead.Wide]
  rcases hb.cases A with ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ <;> simp only [c, e]
  iterate 3 exact (spec_ok _).2 rfl
  step as ⟨r, er⟩
  simp at er ⊢; omega
omit S A hb in
theorem le_take {w n : ℕ} (h : w ≤ n) (x : ℕ) : (le n x).take w = le w x := by
  simp only [le, ← List.map_take, List.take_range, min_eq_left h]
theorem Sizes.put_loop (W : Words64) (a : Array U64 8#usize) (parts : Usize) (hp : parts.val = C.parts) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 60) : field.Base.put_loop { start := 0#usize, «end» := parts } b.«class» b.e out parts a ⦃ r =>
      bytes r.val = bytes out.val ++ ((nats a.val).take C.parts).flatMap (le C.width) ⦄ := by
  obtain ⟨p1, p8, w1, w3, -⟩ := A.shape
  have big := umax W
  unfold field.Base.put_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((nats a.val).take k).flatMap (le C.width) ∧
    r.val.length ≤ out.val.length + 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < 8 := by omega
    simp only [field.Base.put_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (word_at a i hi) fun y ey => spec_bind (S.size A hb) fun n en => spec_bind (Usize.div_spec _ (by omega)) fun d ed => ?_
    have ed : d.val = C.width := by rw [ed, en, hp, Nat.mul_div_cancel_left _ p1]
    refine spec_bind (Polys.Ring.array_head _ d (by simp; omega)) fun t et => ?_
    have lt : t.val.length = C.width := by rw [et, ed]; simp; omega
    refine spec_bind (extend_spec _ _ (by omega)) fun r er => (spec_ok _).2 ⟨_, rfl, ?_, by rw [er, List.length_append]; omega⟩
    have hi' : i.val < (nats a.val).length := by simpa using hi
    rw [er, bytes_append, h1, et, bytes_take, u64_to_le, ed, le_take (by omega), List.take_succ_eq_append_getElem hi', List.flatMap_append,
      ey, getElem!_pos (nats a.val) _ hi']
    simp
  · rintro it it' s e ⟨h1, -⟩
    simp only [field.Base.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp ▸ h1⟩
theorem Sizes.put (W : Words64) {a x} (out : alloc.vec.Vec U8) (h : Loose C a x) (ho : out.val.length < 2 ^ 60) :
    field.Base.put b a out ⦃ r => bytes r.val = bytes out.val ++ C.put False x ∧ (C.put False x).length = C.size False ⦄ := by
  have d := hb.deg
  have fin {l} (hl : C.Coords l x) : C.put False x = l.flatMap (le C.width) ∧ (C.put False x).length = C.size False := by
    simp only [Dead.put, Dead.size, if_false, A.coords l x hl, List.length_flatMap, le_length, true_and]
    simp [hl.1]
  unfold field.Base.put
  by_cases w : C.Wide
  · have c := hb.wide.2 w
    simp only [class_eq, c, decide_true, if_true, bind_tc_ok]
    refine spec_bind (cut_wide rfl a _ (by rw [bits_val]; norm_num)) fun y ey => ?_
    refine spec_mono (c ▸ S.put_loop A hb W y b.e.m (by rw [S.parts, if_pos w, d.2.2]) out ho) fun r er => ?_
    obtain ⟨f1, f2⟩ := fin (S.coords A w h)
    exact ⟨by rw [er, f1, ey, bits_val, List.map_take], f2⟩
  · have c := mt hb.wide.1 w
    simp only [class_eq, c, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (cut_plain c a _) fun y ey => ?_
    refine spec_mono (S.put_loop A hb W y 1#usize (by rw [S.parts, if_neg w]; rfl) out ho) fun r er => ?_
    obtain ⟨k, e⟩ := isPt_coords A (h.isPt w)
    obtain ⟨f1, f2⟩ := fin k
    exact ⟨by rw [er, f1, ey, e, List.take_left' k.1], f2⟩
end

/-! ## The reader of a small value -/
theorem take_words (x : Slice U8) (h : x.val.length ≤ 24) :
    field.Base.take_loop0 { start := 0#usize, «end» := x.len } x (Array.repeat 8#usize 0#u64) ⦃ r =>
      nats r.val = (List.range 8).map fun c => number (((bytes x.val).drop (3 * c)).take 3) ⦄ := by
  unfold field.Base.take_loop0
  let f (i c : ℕ) := number (((bytes x.val).drop (3 * c)).take (min 3 (i - 3 * c)))
  refine index_loop _ (fun i (r : Array U64 8#usize) => nats r.val = (List.range 8).map (f i)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [zeros_nats]; simp [f, show Rust.number [] = 0 from rfl, List.range_succ]
  · intro i it it' s hi e hs
    have hi : i.val < x.val.length := by simpa using hi
    simp only [field.Base.take_loop0.body, e, lift, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨r, er⟩
    step as ⟨k, ek⟩
    step as ⟨z, ez⟩
    step as ⟨c, ec⟩
    have c8 : c.val < 8 := by omega
    refine spec_bind (word_at s c c8) fun o eo => spec_bind (Array.update_spec s c _ (by simpa using c8)) fun s' es => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have d : r.val < ((bytes x.val).drop (3 * c.val)).length := by simp; omega
    have eo : o.val = number (((bytes x.val).drop (3 * c.val)).take r.val) := by
      rw [eo, hs, getElem!_pos _ _ (by simpa using c8), List.getElem_map, List.getElem_range]
      simp only [f]; rw [show min 3 (i.val - 3 * c.val) = r.val by omega]
    have lt : o.val < 2 ^ k.val := by
      rw [eo, ek, pow_mul]
      exact (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))
    have ez : z.val = y.val * 2 ^ k.val := by
      have : y.val * 2 ^ k.val < 2 ^ 8 * 2 ^ 16 :=
        Nat.mul_lt_mul_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
      rw [ez, Nat.shiftLeft_eq, show (UScalar.cast .U64 y).val = y.val by simp]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have j8 : j < 8 := by simpa using h1
    have hj := congrArg (·[j]?) hs
    simp only [nats, List.getElem?_map, List.getElem?_range j8, Option.map_some, List.getElem?_eq_getElem (show j < s.val.length by simpa using j8),
      Option.some.injEq] at hj
    simp only [nats, es, Array.set_val_eq, List.getElem_map, List.getElem_set, List.getElem_range]
    split
    · next k' =>
      subst k'
      simp only [f]
      rw [Scalar.or_high lt ez, show min 3 (i.val + 1 - 3 * c.val) = r.val + 1 by omega, List.take_succ_eq_append_getElem d, eo, Rust.number,
        Rust.number, List.map_append, Nat.ofDigits_append, ek, pow_mul, List.length_map, List.length_take, min_eq_left d.le, List.getElem_drop]
      simp only [show 3 * c.val + r.val = i.val by omega, bytes, List.getElem_map, ey]
      simp [mul_comm]
    · rw [hj]; simp only [f]; rw [show min 3 (i.val + 1 - 3 * j) = min 3 (i.val - 3 * j) by omega]
  · intro it it' s e hs
    simp only [field.Base.take_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.trans (List.map_congr_left fun c _ => congrArg Rust.number ?_)⟩
    rw [List.take_eq_take_iff]; simp
theorem all_under (a : Array U64 8#usize) (n : U32) : field.Base.take_loop1 { start := 0#usize, «end» := 8#usize } a n true ⦃ r =>
    (r = true ↔ ∀ c ∈ nats a.val, c < n.val) ⦄ := by
  unfold field.Base.take_loop1
  refine spec_mono (all_loop _ (fun j => (nats a.val)[j]! < n.val) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ?_
  · intro i it it' g _ hi e
    simp only [field.Base.take_loop1.body, e, lift, bind_tc_ok]
    refine spec_bind (word_at a i hi) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp [← ey, UScalar.lt_equiv]
  · intro it it' g e
    simp only [field.Base.take_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · refine ⟨fun k c hc => ?_, fun k => ⟨rfl, fun j _ hj => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have := k.2 j (by simp) (by simpa using hj)
      rwa [getElem!_pos (nats a.val) j hj] at this
    · have hj : j < (nats a.val).length := by simpa using hj
      rw [getElem!_pos (nats a.val) j hj]; exact k _ (List.getElem_mem _)
theorem Sizes.take (S : Sizes C (deg P)) (A : Algebra C P) (hb : IsBase C P b) (x : Slice U8) (h : x.val.length = C.size False ∨ x.val = []) :
    field.Base.take b x ⦃ r => (x.val = [] → r.isSome) ∧ (x.val ≠ [] → Option.Rel C.IsPt r (C.take False (bytes x.val))) ∧
      ∀ a ∈ r, ∃ y, C.IsPt a y ⦄ := by
  obtain ⟨p1, p8, w1, w3, -⟩ := A.shape
  have d := hb.deg
  have t := S.two A hb
  have sz : C.size False = C.parts * C.width := if_neg id
  have l24 : x.val.length ≤ C.parts * C.width := by rcases h with h | h <;> simp [h, sz]
  have pw : C.parts = 1 ∨ C.width = 3 := by
    by_cases w : C.Wide
    · exact .inr (by rw [S.width, show C.cls = 3 from w]; rfl)
    · exact .inl (by rw [S.parts, if_neg w])
  let l := (List.range C.parts).map fun c => number (((bytes x.val).drop (C.width * c)).take C.width)
  have el : ((List.range 8).map fun c => number (((bytes x.val).drop (3 * c)).take 3)) = l ++ List.replicate (8 - C.parts) 0 := by
    rw [show List.range 8 = List.range (C.parts + (8 - C.parts)) by congr 1; omega, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun c hc => ?_
      have hc := List.mem_range.1 hc
      rcases pw with k | k
      · obtain rfl : c = 0 := by omega
        rw [k, one_mul] at l24
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]; simp
      · rw [k]
    · refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      have := Nat.mul_le_mul_left C.parts w3
      rw [Function.comp, List.drop_of_length_le (by simp; omega)]; rfl
  unfold field.Base.take
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  · simp [bits_val]
  refine spec_bind (Pₘ := fun r => r.val = C.cls) ?_ fun c ec => spec_bind (Pₘ := fun r => r.val = C.top) ?_ fun n en => ?_
  · rcases hb.cases A with ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩ <;> rw [c, e] <;>
      rcases System.Platform.numBits_eq with k | k <;>
      simp [lift, read_discriminant, firm.pads.Class.read_discriminant, IScalar.hcast_val_eq, k]
  · have c4 := A.shape.2.2.2.2.2.2.1
    refine spec_mono (Array.index_usize_spec _ c (by simp; omega)) fun r er => ?_
    have m8 : 2 ^ deg P ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) d.2.1
    have ei : i.val = 2 ^ deg P := by
      rw [ei, d.2.2, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; simp; omega
    have ej : j.val = 2 ^ 22 := by rw [ej, bits_val]; simp [U32.size, U32.numBits, UScalarTy.numBits]
    rw [er, S.top, ← ei, ← ej, ← ec]
    obtain k | k | k | k : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    all_goals simp [k, Array.make, mldsa.ring.Q, fp.MOD, q]
  refine spec_bind (take_words x (l24.trans (by nlinarith))) fun o eo => spec_bind (all_under o n) fun g eg => ?_
  rw [eo, el, en] at eg
  have k (k : ∀ c ∈ l, c < C.top) : C.IsPt o (C.ofCoords l) := ⟨l, ⟨by simp [l], k, rfl⟩, eo.trans el⟩
  split
  · next g1 =>
    have u c hc := eg.1 g1 c (List.mem_append_left _ hc)
    refine (spec_ok _).2 ⟨fun _ => rfl, fun x0 => ?_, fun a ha => ⟨_, Option.some.inj ha ▸ k u⟩⟩
    rw [Dead.take, if_neg id, if_pos ⟨by simpa using h.resolve_right x0, u⟩]
    exact .some (k u)
  · next g1 =>
    have u : ¬ ∀ c ∈ l, c < C.top := fun u => g1 (eg.2 fun c hc => (List.mem_append.1 hc).elim (u c) fun hc => by
      rw [List.eq_of_mem_replicate hc]; omega)
    refine (spec_ok _).2 ⟨fun x0 => absurd (fun c hc => ?_) u, fun _ => ?_, by simp⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
      simp [x0, show Rust.number [] = 0 from rfl]; omega
    · rw [Dead.take, if_neg id, if_neg fun k => u k.2]
      exact .none

/-! ## Weights -/
theorem prod_listed (U j : ℕ) (f : ℕ → R) : (((listed U).filter (· ≠ j)).map f).prod = ∏ l ∈ (members U).erase j, f l := by
  rw [← List.prod_toFinset _ (l := (listed U).filter (· ≠ j)) ((List.nodup_range.filter _).filter _)]
  congr 1
  ext l
  simp [listed, SeedEngine.members, and_comm]
theorem listed_lt {U n l : ℕ} (h : U < 2 ^ n) (hl : l ∈ listed U) : l < n := by
  by_contra c
  have := (List.mem_filter.1 hl).2
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
  cases this
theorem Core.weight (h : Core C P b) (A : Algebra C P) (hb : IsBase C P b) (U : U32) (j : Usize) {a x} (hU : U.val < 2 ^ P.terms.n.val)
    (hj : j.val < P.terms.n.val) (ha : Near C a x) : field.Base.weight b U j a ⦃ r => C.IsPt r (C.at' U.val j.val x) ⦄ := by
  have S := h.toSizes
  have t := (S.two A hb).1
  have one : field.pt 1#u32 ⦃ r => C.IsPt r 1 ⦄ := spec_mono (S.pt A 1#u32 (.inr t)) fun r k => A.zero.2.2.1 ▸ k.2 t
  unfold field.Base.weight field.Base.weight_loop
  refine spec_bind (members_spec U) fun all e => spec_bind one fun u hu => spec_bind one fun d hd => ?_
  let g (f : ℕ → R) (k : ℕ) := ((((listed U.val).take k).filter (· ≠ j.val)).map f).prod
  refine spec_bind (index_loop _ (fun k (r : _ × _) => C.IsPt r.1 (g (x - C.point ·) k) ∧ C.IsPt r.2 (g (C.point j.val - C.point ·) k))
    (fun r => C.IsPt r.1 (g (x - C.point ·) all.val.length) ∧ C.IsPt r.2 (g (C.point j.val - C.point ·) all.val.length)) _ _ _ (by simp)
    ⟨hu, hd⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, d⟩ hi e' ⟨hu, hd⟩
    have hi : i.val < all.val.length := by simpa using hi
    have hi' : i.val < (listed U.val).length := by rw [← e]; simpa using hi
    have el : (listed U.val)[i.val] = all.val[i.val].val := by simp [← e, nats]
    have hl : all.val[i.val].val < P.terms.n.val := listed_lt hU (el ▸ List.getElem_mem hi')
    simp only [field.Base.weight_loop.body, e', bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨l, e1⟩
    rw [← e1] at el hl
    split
    · next c =>
      have c : l.val ≠ j.val := by simpa using c
      have eg f : g f (i.val + 1) = g f i.val * f l.val := by
        simp only [g]; rw [List.take_succ_eq_append_getElem hi', el]; simp [List.filter_append, c]
      step as ⟨l2, e2⟩
      obtain rfl : l2 = l := e2.trans e1.symm
      refine spec_bind (h.holder l2 hl) fun p hp => spec_bind (h.sub _ _ _ _ ha (S.near hp)) fun y hy => ?_
      refine spec_bind (h.mul _ _ _ _ (S.near hu) (S.near hy)) fun u' hu' => spec_bind (h.holder j hj) fun p' hp' => ?_
      step as ⟨l3, e3⟩
      obtain rfl : l3 = l2 := e3.trans e1.symm
      refine spec_bind (h.holder l3 hl) fun p2 hp2 => spec_bind (h.sub _ _ _ _ (S.near hp') (S.near hp2)) fun z hz => ?_
      exact spec_bind (h.mul _ _ _ _ (S.near hd) (S.near hz)) fun d' hd' => (spec_ok _).2 ⟨_, rfl, eg _ ▸ hu', eg _ ▸ hd'⟩
    · next c =>
      have c : l.val = j.val := by simpa using c
      have eg f : g f (i.val + 1) = g f i.val := by
        simp only [g]; rw [List.take_succ_eq_append_getElem hi', el]; simp [List.filter_append, c]
      exact (spec_ok _).2 ⟨_, rfl, eg _ ▸ hu, eg _ ▸ hd⟩
  · rintro it it' ⟨u, d⟩ e' k
    simp only [field.Base.weight_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩
  rintro ⟨u, d⟩ ⟨hu, hd⟩
  refine spec_bind (h.inverse _ _ (S.near hd)) fun v hv => spec_mono (h.mul _ _ _ _ (S.near hu) (S.near hv)) fun r hr => ?_
  simp only [g, ← nats_length all.val, e, List.take_length, prod_listed] at hr
  have inv (s : Finset ℕ) (f : ℕ → R) : Ring.inverse (∏ l ∈ s, f l) = ∏ l ∈ s, Ring.inverse (f l) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Ring.mul_inverse_rev, ih, mul_comm]
  rwa [inv, ← prod_mul_distrib] at hr

theorem Core.smalls (W : Words64) (A : Algebra C P) (hb : IsBase C P b) (h : Core C P b) : Smalls C P b :=
  have S := h.toSizes
  { h with
    near := fun _ _ => S.near
    pt := S.pt A
    add := fun a a' x y hx hy => spec_bind (h.sub _ _ _ _ (S.near (isPt_zero A zeros_nats)) hy) fun _ k =>
      spec_mono (h.sub _ _ _ _ hx (S.near k)) fun _ k => by rwa [zero_sub, sub_neg_eq_add] at k
    coordinate := fun _ _ k n => S.coordinate A hb k n
    agree := fun _ _ n => S.agree A hb n
    weight := fun U j _ _ => h.weight A hb U j
    size := spec_mono (S.size A hb) fun _ e => e.trans (if_neg id).symm
    put := fun _ _ out => S.put A hb W out
    take := S.take A hb }

end Refine.SeedEngineFirm.Dispute
