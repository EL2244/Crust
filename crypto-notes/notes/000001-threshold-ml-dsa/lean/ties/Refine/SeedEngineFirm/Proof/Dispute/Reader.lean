import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngine.Proof.Ring.Loans
import Refine.SeedEngine.Proof.Hash
/-! # The reader of messages, and questions in bytes -/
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
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}

/-- The reader stands at place a of the message, or has met a fault. -/
def Reads (r : field.Reader) (x : Slice U8) (a : Option ℕ) : Prop := r.at.val ≤ x.val.length ∧ match a with
  | some a => r.good = true ∧ r.at.val = a
  | none => r.good = false
/-- The next n bytes from place a on, if they are there. -/
def nextBytes (x : Bytes) (a : Option ℕ) (n : ℕ) : Option Bytes := a.bind fun a => if a + n ≤ x.length then some ((x.drop a).take n) else none
theorem reader_new (x : Slice U8) : field.Reader.new ⦃ r => Reads r x (some 0) ⦄ := (spec_ok _).2 ⟨by simp, rfl, rfl⟩
theorem reader_take {r x a} (h : Reads r x a) (n : Usize) : field.Reader.take r x n ⦃ y r' =>
    (y.val.length = n.val ∨ y.val = [] ∧ r'.good = false) ∧ (∀ z ∈ nextBytes (bytes x.val) a n.val, bytes y.val = z) ∧
    Reads r' x ((nextBytes (bytes x.val) a n.val).bind fun _ => a.map (· + n.val)) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := x.property
  unfold field.Reader.take
  refine spec_bind (Usize.sub_spec (by simpa using h1)) fun i ⟨ei, _⟩ => ?_
  simp only [Slice.len_val, Slice.length] at ei
  split
  · next c =>
    have c : i.val < n.val := by scalar_tac
    have e : nextBytes (bytes x.val) a n.val = none := by
      cases a with
      | none => rfl
      | some a => simp only [nextBytes, Option.bind_some, bytes_length]; rw [if_neg (by omega)]
    rw [e]
    exact spec_bind (Pₘ := fun s => s.val = []) ((spec_ok _).2 rfl) fun s es => (spec_ok _).2 ⟨.inr ⟨es, rfl⟩, by simp, h1, rfl⟩
  · next c =>
    have c : n.val ≤ i.val := by scalar_tac
    refine spec_bind (Usize.add_spec (by omega)) fun j ej => spec_bind (Usize.sub_spec (by omega)) fun k ⟨ek, _⟩ => ?_
    refine spec_bind (Polys.Ring.slice_part x k j (by omega) (by omega)) fun y ⟨ey, ly⟩ => (spec_ok _).2 ⟨.inl (by omega), ?_, ?_⟩
    · cases a with
      | none => simp [nextBytes]
      | some a =>
        simp only [nextBytes, Option.bind_some, bytes_length]
        rw [if_pos (by omega), ey, List.slice, bytes_take, bytes_drop]
        simp only [Option.mem_def, Option.some.injEq, forall_eq']
        congr 2 <;> omega
    · cases a with
      | none => exact ⟨by dsimp only; omega, h2⟩
      | some a =>
        simp only [nextBytes, Option.bind_some, bytes_length]
        rw [if_pos (by omega)]
        exact ⟨by dsimp only; omega, h2.1, by dsimp only; omega⟩
theorem reader_ends {r x a} (h : Reads r x a) : field.Reader.ends r x ⦃ e => (e = true ↔ a = some x.val.length) ⦄ := by
  unfold field.Reader.ends
  cases a with
  | none => simp [show r.good = false from h.2]
  | some a => simp [h.2.1, ← h.2.2, UScalar.eq_equiv]
theorem nextBytes_length {x a n z} (h : nextBytes x a n = some z) : z.length = n ∧ a.isSome := by
  obtain ⟨a, rfl, e⟩ := Option.bind_eq_some_iff.1 h
  split at e
  · cases e; simp; omega
  · cases e
theorem Reads.bad {r x a} (h : Reads r x a) : Reads { r with good := false } x none := ⟨h.1, rfl⟩
/-- The next value, and the place after it. -/
def nextValue (C : Dead R T) (whole : Prop) (x : Bytes) (a : Option ℕ) : Option R := (nextBytes x a (C.size whole)).bind (C.take whole)
theorem zero_pt {P} (A : Algebra C P) : C.IsPt (Array.repeat 8#usize 0#u64) 0 := by
  refine ⟨_, A.zero.1, ?_⟩
  rw [← List.replicate_add, Nat.add_sub_cancel' A.shape.2.1]; rfl
theorem reader_small {P base r x a} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (h : Reads r x a) :
    field.Reader.small r x base ⦃ y r' => (∃ z, C.IsPt y z ∧ ∀ z' ∈ nextValue C False (bytes x.val) a, z = z') ∧
      Reads r' x ((nextValue C False (bytes x.val) a).bind fun _ => a.map (· + C.size False)) ⦄ := by
  have S := L.smalls hP base hb
  have pos : 0 < C.size False := by simpa [Dead.size] using ⟨L.shape.1, L.shape.2.2.1⟩
  unfold field.Reader.small
  refine spec_bind S.size fun n en => spec_bind (reader_take h n) ?_
  rintro ⟨y, r'⟩ ⟨k1, k2, k3⟩
  rw [en] at k1 k2 k3
  refine spec_bind (S.take y (k1.imp_right (·.1))) fun o ⟨_, m2, m3⟩ => ?_
  simp only [lift, bind_tc_ok, spec_ok, core.option.Option.is_some, nextValue]
  cases e : nextBytes (bytes x.val) a (C.size False) with
  | none =>
    rw [e] at k3
    refine ⟨?_, k3.1, by simp [show r'.good = false from k3.2]⟩
    cases o with
    | none => exact ⟨0, zero_pt L.toAlgebra, by simp⟩
    | some o => obtain ⟨z, hz⟩ := m3 o rfl; exact ⟨z, hz, by simp⟩
  | some z =>
    obtain rfl := k2 z e
    obtain ⟨l, s⟩ := nextBytes_length e
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 s
    rw [e] at k3
    have m := m2 (List.ne_nil_of_length_pos (by rw [bytes_length] at l; omega))
    rw [Option.bind_some]
    generalize C.take False (bytes y.val) = w at m
    cases m with
    | none => exact ⟨⟨0, zero_pt L.toAlgebra, by simp⟩, k3.1, by simp⟩
    | some m => exact ⟨⟨_, m, by simp⟩, k3.1, by simp [k3.2.1], k3.2.2⟩
theorem reader_whole {P r x a} (W : Words64) (L : Laws C P I) (h : Reads r x a) :
    field.Reader.whole I r x ⦃ y r' => C.good y ∧ (∀ z ∈ nextValue C True (bytes x.val) a, C.el y = z) ∧
      Reads r' x ((nextValue C True (bytes x.val) a).bind fun _ => a.map (· + C.size True)) ⦄ := by
  have ok' : RingOk C.whole := by
    rcases L.shape.2.2.2.2.2.2.2.2 with e | e | ⟨n, e, k⟩ | e | e | e <;> simp [RingOk, PlainRing, WideRing, ShortRing, *]
  obtain ⟨z0, hz, zero⟩ := L.whole.zero
  unfold field.Reader.whole
  simp only [L.rings.1, bind_tc_ok]
  refine spec_bind (ringBytes_spec W _ 1#usize ok' (by simp)) fun n en => spec_bind (reader_take h n) ?_
  rintro ⟨y, r'⟩ ⟨k1, k2, k3⟩
  have en : n.val = C.size True := by simpa [Dead.size] using en
  rw [en] at k1 k2 k3
  simp only [nextValue]
  cases e : nextBytes (bytes x.val) a (C.size True) with
  | none =>
    rw [e] at k3
    refine spec_bind (Pₘ := fun p => p = (false, none)) (by simp [show r'.good = false from k3.2]) ?_
    rintro _ rfl
    exact spec_bind (Pₘ := C.good) (hz ▸ (spec_ok _).2 zero.1 :) fun t ht => (spec_ok _).2 ⟨ht, by simp, k3.1, rfl⟩
  | some z =>
    obtain rfl := k2 z e
    obtain ⟨l, s⟩ := nextBytes_length e
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 s
    rw [e] at k3
    refine spec_bind (Pₘ := fun p => p.1 = true ∧ Option.Rel C.Is p.2 (C.take True (bytes y.val))) ?_ ?_
    · rw [if_pos k3.2.1]
      exact spec_bind (L.take y (by simpa using l)) fun o m => (spec_ok _).2 ⟨rfl, m⟩
    rintro ⟨_, o⟩ ⟨rfl, m⟩
    rw [Option.bind_some]
    generalize C.take True (bytes y.val) = w at m
    cases m with
    | none => exact spec_bind (Pₘ := C.good) (hz ▸ (spec_ok _).2 zero.1 :) fun t ht => (spec_ok _).2 ⟨ht, by simp, k3.1, rfl⟩
    | some m => exact spec_bind (Pₘ := (C.Is · _)) ((spec_ok _).2 m) fun t ht => (spec_ok _).2 ⟨ht.1, by simpa using ht.2, k3.1, rfl, k3.2.2⟩
theorem reader_number {r x a} (h : Reads r x a) : field.Reader.number r x ⦃ y r' =>
    (∀ z ∈ nextBytes (bytes x.val) a 4, y.val = number z) ∧ Reads r' x ((nextBytes (bytes x.val) a 4).bind fun _ => a.map (· + 4)) ⦄ := by
  unfold field.Reader.number
  refine spec_bind (reader_take h 4#usize) ?_
  rintro ⟨y, r'⟩ ⟨k1, k2, k3⟩
  have ly : y.val.length ≤ 4 := by rcases k1 with k | k <;> simp [k]
  refine spec_bind (Polys.Ring.array_to _ y.len (by simpa using ly)) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  refine spec_bind (Polys.copy_spec _ s y (by simp [es, ly])) ?_
  rintro _ rfl
  simp only [lift, bind_tc_ok, spec_ok]
  refine ⟨fun z hz => ?_, k3⟩
  have l := (nextBytes_length hz).1
  rw [← k2 z hz, bytes_length] at l
  rw [← k2 z hz, U32.cast_Usize_val_eq, u32_from_le, eb _ (by simp)]
  simp [l]

theorem decode_spec (x : Slice U8) : asks.Ask.decode x ⦃ r => r.map askOf = Ask.decode (bytes x.val) ⦄ := by
  unfold asks.Ask.decode asks.Ask.decode_loop
  refine spec_bind (reader_new x) fun r hr => spec_bind (reader_take hr 2#usize) ?_
  rintro ⟨head, r1⟩ ⟨-, k2, k3⟩
  let inv (k : ℕ) (s : field.Reader × Array Usize 5#usize) : Prop := Reads s.1 x (if 2 + 4 * k ≤ x.val.length then some (2 + 4 * k) else none) ∧
    (2 + 4 * k ≤ x.val.length → ∀ i < k, (nats s.2.val)[i]! = number (((bytes x.val).drop (2 + 4 * i)).take 4))
  refine spec_bind (index_loop _ inv (inv 5) _ _ _ (by simp) ⟨?_, by simp⟩ ?_ ?_) ?_
  · by_cases c : 2 ≤ x.val.length <;> simpa [nextBytes, c] using k3
  · rintro i it it' ⟨r, n⟩ hi e ⟨m1, m2⟩
    have hi : i.val < 5 := hi
    simp only [asks.Ask.decode_loop.body, e, bind_tc_ok]
    refine spec_bind (reader_number m1) ?_
    rintro ⟨y, r'⟩ ⟨m3, m4⟩
    refine spec_bind (Polys.Ring.array_put n i y hi) fun n' en => (spec_ok _).2 ⟨_, rfl, ?_, fun c j hj => ?_⟩
    · by_cases c : 2 + 4 * (i.val + 1) ≤ x.val.length
      · rw [if_pos (by omega)] at m4
        simpa [nextBytes, c, Nat.mul_succ, Nat.add_assoc, show 2 + (4 * i.val + 4) ≤ x.val.length by omega] using m4
      · rw [if_neg c]
        split at m4
        · simpa [nextBytes, show ¬ 2 + 4 * i.val + 4 ≤ x.val.length by omega] using m4
        · exact m4
    · rw [if_pos (by omega)] at m3
      have l := n.property
      have := m3 _ (by simp [nextBytes]; exact ⟨by omega, rfl⟩)
      by_cases d : j = i.val
      · subst d; simp [nats, en, ← this, hi, l]
      · rw [← m2 (by omega) j (by omega)]; simp [nats, en, Ne.symm d]
  · rintro it it' ⟨r, n⟩ e m
    simp only [asks.Ask.decode_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m⟩
  rintro ⟨r2, n⟩ ⟨m1, m2⟩
  refine spec_bind (reader_ends m1) fun b hb => ?_
  have hb : b = true ↔ x.val.length = 22 := by
    rw [hb]; by_cases c : 22 ≤ x.val.length
    · simp [c]
    · simpa [c] using fun e : x.val.length = 22 => c e.ge
  unfold Ask.decode
  split
  · next c =>
    have c := hb.1 c
    have eh : bytes head.val = (bytes x.val).take 2 := k2 _ (by simp [nextBytes, c])
    have eh : head.val = x.val.take 2 := by rwa [← bytes_take, bytes_inj] at eh
    have lh : head.val.length = 2 := by simp [eh, c]
    refine spec_bind (Slice.index_usize_spec head 0#usize (by simp [lh])) fun a ea => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec head 1#usize (by simp [lh])) fun a' ea' => (spec_ok _).2 ?_
    rw [if_pos (by simpa using c), Option.map_some, askOf]
    congr 2
    · simp [ea, eh, bytes, c]
    · simp [ea', eh, bytes, c]
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have := m2 (by omega) i (by simpa using h2)
      rw [getElem!_pos _ i h1] at this
      simpa using this
  · next c => rw [if_neg (by simpa using fun e => c (hb.2 e))]; exact (spec_ok _).2 rfl
theorem encode_spec (q : asks.Ask) : asks.Ask.encode q ⦃ r => bytes r.val = (askOf q).encode ⦄ := by
  unfold asks.Ask.encode asks.Ask.encode_loop
  simp only [lift, bind_tc_ok]
  have l : q.n.val.length = 5 := q.n.property
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => bytes s.val = le 1 q.kind.val ++ le 1 q.test.val ++ ((nats q.n.val).take k).flatMap (le 4) ∧
    s.val.length = 2 + 4 * k) _ _ _ _ (by simp) ⟨?_, by simp [alloc.slice.Slice.into_vec]⟩ ?_ ?_
  · rw [← le_mod 1 q.kind.val, ← le_mod 1 q.test.val]
    have e (a : Usize) : le 1 (a.val % 256 ^ 1) = [byte (UScalar.cast .U8 a)] := by rw [← le_one]; simp [UScalar.cast_val_eq]
    rw [e, e]; simp [alloc.slice.Slice.into_vec]
  · rintro i it it' s hi e ⟨m1, m2⟩
    have hi : i.val < 5 := hi
    have := usize_big
    simp only [asks.Ask.encode_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (Array.index_usize_spec q.n i (by simpa using hi)) fun a ea => spec_bind (extend_spec _ _ (by simp; omega)) fun s' es =>
      (spec_ok _).2 ⟨_, rfl, ?_, by simp [es]; omega⟩
    rw [List.take_succ_eq_append_getElem (by simpa [l] using hi), List.flatMap_append, ← List.append_assoc, ← m1, es, bytes_append, to_slice_val,
      u32_to_le, UScalar.cast_val_eq, show 2 ^ UScalarTy.U32.numBits = 256 ^ 4 from rfl, le_mod]
    simp [nats, ea]
  · rintro it it' s e ⟨m1, -⟩
    simp only [asks.Ask.encode_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [m1, List.take_of_length_le (by simp [l])]; rfl

end Refine.SeedEngineFirm.Dispute
