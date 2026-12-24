import Refine.Yedoma.Proof.Pool.Base
/-! # The searches of a pool, and names in ten bytes -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)

theorem pool_find_spec {α β : Type} (f : α → β) (l : Slice (pool.Held α)) (y : items.Name) :
    pool.find l y ⦃ o => Place o (Pool.find (l.val.map (.of f)) (.of y)) ⦄ := by
  unfold pool.find pool.find_loop
  rw [Pool.find, lastWith_map]
  refine index_loop _ (fun k o => Place o (hits ((·.name = Name.of y) ∘ Pool.Held.of f) l.val k).getLast?) _ _ _ _ (by simp) (by simp [hits, Place]) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [pool.find_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [name_eq, bind_tc_ok, last_succ _ hi]
    have : x = l.val[i.val] := by simp [hx]
    subst this
    by_cases c : Name.of l.val[i.val].name = Name.of y <;> simp [c, Pool.Held.of, h, Place]
  · intro it it' o e h
    simpa [pool.find_loop.body, e] using h

theorem pool_attempt_spec (x : pool.Pool) (y : items.Name) :
    pool.Pool.attempt x y ⦃ o => Place o ((Pool.of x).attempt (.of y)) ⦄ := by
  unfold pool.Pool.attempt pool.Pool.attempt_loop
  rw [Pool.attempt, Pool.of, lastWith_map]
  refine index_loop _ (fun k o => Place o (hits ((·.name = Name.of y) ∘ Pool.Attempt.of) x.attempts.val k).getLast?) _ _ _ _ (by simp)
    (by simp [hits, Place]) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < x.attempts.val.length := by simpa using hi
    simp only [pool.Pool.attempt_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [name_eq, bind_tc_ok, last_succ _ hi]
    have : a = x.attempts.val[i.val] := by simp [ha]
    subst this
    by_cases c : Name.of x.attempts.val[i.val].name = Name.of y <;> simp [c, Pool.Attempt.of, h, Place]
  · intro it it' o e h
    simpa [pool.Pool.attempt_loop.body, e] using h

theorem pool_knows_spec (x : pool.Pool) (g : Tag) : pool.Pool.knows x g ⦃ b => (b = true ↔ (Pool.of x).Knows g) ⦄ := by
  have grow {α : Type} (l : List α) (p : α → Prop) (i : ℕ) (hi : i < l.length) :
      (∃ a ∈ l.take (i + 1), p a) ↔ (∃ a ∈ l.take i, p a) ∨ p l[i] := by
    simp only [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  have h0 (o : Bool) : pool.Pool.knows_loop0 ⟨0#usize, alloc.vec.Vec.len x.parts⟩ x.parts g o ⦃ b =>
      (b = true ↔ o = true ∨ ∃ a ∈ x.parts.val, a.name.batch = g) ⦄ := by
    unfold pool.Pool.knows_loop0
    refine index_loop _ (fun k b => b = true ↔ o = true ∨ ∃ a ∈ x.parts.val.take k, a.name.batch = g) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e h
      have hi : i.val < x.parts.val.length := by simpa using hi
      simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      have : a = x.parts.val[i.val] := by simp [ha]
      subst this
      rw [array_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp only [grow _ _ _ hi, Bool.or_eq_true, decide_eq_true_eq, h, or_assoc]⟩
    · intro it it' b e h
      simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have h1 (o : Bool) : pool.Pool.knows_loop1 ⟨0#usize, alloc.vec.Vec.len x.gates⟩ x.gates g o ⦃ b =>
      (b = true ↔ o = true ∨ ∃ a ∈ x.gates.val, a.name.batch = g) ⦄ := by
    unfold pool.Pool.knows_loop1
    refine index_loop _ (fun k b => b = true ↔ o = true ∨ ∃ a ∈ x.gates.val.take k, a.name.batch = g) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e h
      have hi : i.val < x.gates.val.length := by simpa using hi
      simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      have : a = x.gates.val[i.val] := by simp [ha]
      subst this
      rw [array_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp only [grow _ _ _ hi, Bool.or_eq_true, decide_eq_true_eq, h, or_assoc]⟩
    · intro it it' b e h
      simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have h2 (o : Bool) : pool.Pool.knows_loop2 ⟨0#usize, alloc.vec.Vec.len x.attempts⟩ x.attempts g o ⦃ b =>
      (b = true ↔ o = true ∨ ∃ a ∈ x.attempts.val, a.name.batch = g ∨ a.kept.batch = g) ⦄ := by
    unfold pool.Pool.knows_loop2
    refine index_loop _ (fun k b => b = true ↔ o = true ∨ ∃ a ∈ x.attempts.val.take k, a.name.batch = g ∨ a.kept.batch = g) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro i it it' b hi e h
      have hi : i.val < x.attempts.val.length := by simpa using hi
      simp only [pool.Pool.knows_loop2.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      have : a = x.attempts.val[i.val] := by simp [ha]
      subst this
      rw [array_eq, bind_tc_ok]
      step as ⟨a, ha⟩
      have : a = x.attempts.val[i.val] := by simp [ha]
      subst this
      rw [array_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp only [grow _ _ _ hi, Bool.or_eq_true, decide_eq_true_eq, h, or_assoc]⟩
    · intro it it' b e h
      simp only [pool.Pool.knows_loop2.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold pool.Pool.knows
  step with h0 false as ⟨a, ha⟩
  step with h1 a as ⟨b, hb⟩
  refine spec_mono (h2 b) fun c hc => ?_
  rw [hc, hb, ha]
  simp only [Pool.Knows, Pool.of, List.mem_map, exists_exists_and_eq_and, Pool.Held.of, Pool.Attempt.of, Name.of, or_assoc, Bool.false_eq_true, false_or]

theorem pool_fits_spec (y : items.Name) (short : Slice U8) (h : 10 ≤ short.val.length) :
    pool.fits y short ⦃ b => (b = true ↔ (Name.of y).Fits (bytes short.val)) ⦄ := by
  unfold pool.fits
  have := usize_big
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  rw [slice_eq, bind_tc_ok]
  have e : s.val = s1.val ↔ (bytes y.batch.val).take 8 = (bytes short.val).take 8 := by
    rw [← bytes_take, ← bytes_take, bytes_inj, hs, hs1]; simp [List.slice]
  split
  · rename_i c
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    step as ⟨b', hb'⟩
    have h1 : a'.val = a.val := by simp [ha']
    have h2 : b'.val = b.val := by simp [hb']
    have := a.hBounds
    have := b.hBounds
    step as ⟨m, hm⟩
    step as ⟨n, hn⟩
    have e8 : ((bytes short.val).getD 8 0).val = a.val := by
      simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 < short.val.length by omega), ha]
    have e9 : ((bytes short.val).getD 9 0).val = b.val := by
      simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 9 < short.val.length by omega), hb]
    simp only [Name.Fits, Name.of, e8, e9, ← e, decide_eq_true_eq] at c ⊢
    simp only [c, true_and]
    exact ⟨fun q => by rw [q]; omega, fun q => UScalar.eq_of_val_eq (by omega)⟩
  · rename_i c
    simp only [decide_eq_true_eq, e] at c
    simp [Name.Fits, Name.of, c]

theorem put_short_spec (W : Words64) (out : alloc.vec.Vec U8) (y : items.Name) (h : out.val.length < 2 ^ 60) :
    pool.put_short out y ⦃ r => bytes r.val = bytes out.val ++ (Name.of y).short ⦄ := by
  unfold pool.put_short
  have := wide_max W
  step as ⟨s, hs⟩
  have hl : s.val.length = 8 := by simp [hs, List.slice]
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) as ⟨o, ho⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨t, ht⟩
  have : t.val.length = 2 := by simp [ht]
  refine spec_mono (extend_spec' core.clone.CloneU8 (fun _ => rfl) o t (by simp [ho]; omega)) fun r hr => ?_
  have e : le 2 i.val = le 2 y.index.val := by
    have : i.val = y.index.val % 65536 := by simp [hi, UScalar.cast_val_eq]
    simp only [le, List.range_succ, List.range_zero, this]
    simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, pow_zero, Nat.div_one, pow_one]
    congr 2 <;> (apply Fin.ext; simp only [Fin.ofNat]; omega)
  rw [hr, ho, bytes_append, bytes_append, ht, to_slice_val, ha, show bytes (List.map UScalar.mk i.bv.toLEBytes) = _ from toLE_bytes 2 i.bv]
  rw [show le 2 i.bv.toNat = _ from e, hs]
  simp [Name.short, Name.of, List.slice, bytes_take]

theorem first_attempt_spec (x : pool.Pool) (short : Slice U8) (h10 : 10 ≤ short.val.length) :
    pool.Pool.first_attempt x short ⦃ o => Place o (firstWith (·.name.Fits (bytes short.val)) (Pool.of x).attempts) ⦄ := by
  unfold pool.Pool.first_attempt pool.Pool.first_attempt_loop
  rw [Pool.of, firstWith_map]
  refine index_loop _ (fun k o => Place o (hits ((·.name.Fits (bytes short.val)) ∘ Pool.Attempt.of) x.attempts.val k).head?) _ _ _ _
    (by simp) (by simp [hits, Place]) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < x.attempts.val.length := by simpa using hi
    simp only [pool.Pool.first_attempt_loop.body, e, bind_tc_ok, first_succ _ hi]
    cases o with
    | some j => simp [← (show _ = _ from h), Place]
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨a, ha⟩
      step with pool_fits_spec as ⟨b, hb⟩
      have : a = x.attempts.val[i.val] := by simp [ha]
      subst this
      replace h := place_none h
      cases b <;> simp_all [Place, Pool.Attempt.of]
  · intro it it' o e h
    simpa [pool.Pool.first_attempt_loop.body, e] using h

theorem first_gate_spec (x : pool.Pool) (short : Slice U8) (h10 : 10 ≤ short.val.length) :
    pool.Pool.first_gate x short ⦃ o => Place o (firstWith (·.name.Fits (bytes short.val)) (Pool.of x).gates) ⦄ := by
  unfold pool.Pool.first_gate pool.Pool.first_gate_loop
  rw [Pool.of, firstWith_map]
  refine index_loop _ (fun k o => Place o (hits ((·.name.Fits (bytes short.val)) ∘ Pool.Held.of Gate.of) x.gates.val k).head?) _ _ _ _
    (by simp) (by simp [hits, Place]) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < x.gates.val.length := by simpa using hi
    simp only [pool.Pool.first_gate_loop.body, e, bind_tc_ok, first_succ _ hi]
    cases o with
    | some j => simp [← (show _ = _ from h), Place]
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨a, ha⟩
      step with pool_fits_spec as ⟨b, hb⟩
      have : a = x.gates.val[i.val] := by simp [ha]
      subst this
      replace h := place_none h
      cases b <;> simp_all [Place, Pool.Held.of]
  · intro it it' o e h
    simpa [pool.Pool.first_gate_loop.body, e] using h
end Refine.Yedoma.Proof
