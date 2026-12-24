import Refine.Pingo.Proof.Stream.Label
/-! # SHAKE256 and cSHAKE256 on whole words -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (State keccakP readByte xorByte xorBlock spongeP)
open Mldsa.Sponge (xorAt taken taken_run taken_run_end taken_nil taken_whole)
open Mldsa (cshakeHead st)
namespace Four

theorem w17 : stream.WORDS.val = 17 := by simp [stream.WORDS]
/-- One word of one lane takes a word. -/
theorem lane_xor (s : Table) (i l : Usize) (v : U64) (m : ℕ) (hi : i.val < 25) (hl : l.val < 4) :
    lane (put s i l (get s i.val l.val ^^^ v)) m = if m = l.val then xorAt (lane s m) (8 * i.val) (le 8 v.val) else lane s m := by
  rw [lane_put _ _ _ _ _ hi hl]
  split_ifs with h
  · rw [← xor_le, h, lane_get _ _ _ hi]; exact congrArg _ (bv_xor _ _)
  · rfl
theorem xor_small (A : State) (i : ℕ) (b : Fin 256) : xorAt A (8 * i) (le 8 b.val) = xorByte A (8 * i) b :=
  (xor_at _ _ _).unique (xor_byte _ _ _) fun n _ => by
    have : le 8 b.val = [b, 0, 0, 0, 0, 0, 0, 0] := by revert b; decide +kernel
    rw [this, byteAt]
    split_ifs with h1 h2 h2
    · simp [h2]
    · obtain ⟨k, hk⟩ : ∃ k, n - 8 * i = k + 1 := ⟨n - 8 * i - 1, by omega⟩
      rw [hk, List.getD_cons_succ, show ([0, 0, 0, 0, 0, 0, 0] : Bytes) = List.replicate 7 0 from rfl]
      by_cases c : k < 7
      · rw [List.getD_eq_getElem _ _ (by simpa using c), List.getElem_replicate]; rfl
      · rw [List.getD_eq_default _ _ (by simpa using c)]; rfl
    · omega
    · rfl
theorem xor_top (A : State) : xorAt A (8 * 16) (le 8 (128 * 2 ^ 56)) = xorByte A 135 0x80 :=
  (xor_at _ _ _).unique (xor_byte _ _ _) (by decide +kernel)

/-- The padding on each lane. -/
theorem pad_turn (a : Table) (i l : Usize) (hi : i.val < 17) (hl : l.val < 4) (d : U64) (b : Fin 256) (hd : d.val = b.val) (top : U64)
    (ht : top.val = 128 * 2 ^ 56) (k : Usize) (hk : k.val = 16) (m : ℕ) :
    let a1 := put a i l (get a i.val l.val ^^^ d)
    lane (put a1 k l (get a1 k.val l.val ^^^ top)) m = if m = l.val then xorByte (xorByte (lane a m) (8 * i.val) b) 135 0x80 else lane a m := by
  intro a1
  rw [lane_xor _ _ _ _ _ (by omega) hl, lane_xor _ _ _ _ _ (by omega) hl]
  split_ifs
  · rw [ht, hk, xor_top, hd, xor_small]
  · rfl

/-- The bytes of lane l of some words. -/
def column (x : List Lanes) (l : ℕ) : Bytes := x.flatMap fun w => le 8 (w.val[l]!).val
theorem column_length (x : List Lanes) (l : ℕ) : (column x l).length = 8 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [column, List.flatMap_cons, List.length_append, ← column, ih]; simp; omega
theorem column_take (x : List Lanes) (l k : ℕ) (h : k < x.length) :
    column (x.take (k + 1)) l = column (x.take k) l ++ le 8 ((x[k]!).val[l]!).val := by
  rw [List.take_succ_eq_append_getElem h, column, List.flatMap_append, getElem!_pos x k h]; simp [column]
theorem lane_zero (l : ℕ) (h : l < 4) : lane (Array.repeat 25#usize (Array.repeat 4#usize 0#u64)) l = Vector.replicate 25 0 := by
  interval_cases l <;> decide

theorem shake256_spec (x : Slice Lanes) (m : ℕ → Bytes) (hm : ∀ l < 4, m l = x.val.flatMap fun w => le 8 (w.val[l]!).val) :
    stream.Four.shake256 x ⦃ r => Ahead r (fun l => Fips204.real.H (m l)) 0 ⦄ := by
  unfold stream.Four.shake256
  have := w17
  refine spec_bind (Pₘ := fun q : Table × Table => ∀ l < 4, lane q.1 l = taken 136 24 (column x.val l)) ?_ ?_
  · unfold stream.Four.shake256_loop0
    refine index_loop _ (fun k (q : Table × Table) => ∀ l < 4, lane q.1 l = taken 136 24 (column (x.val.take k) l)) _ _ _ _ (by simp)
      (fun l hl => (lane_zero l hl).trans (taken_nil _).symm) ?_ ?_
    · rintro w it it' ⟨a, b⟩ hw e h
      have hw' : w.val < x.val.length := by simpa using hw
      simp only [stream.Four.shake256_loop0.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun a2 => ∀ l < 4, lane a2 l = xorAt (lane a l) (8 * (w.val % 17)) (le 8 ((x.val[w.val]!).val[l]!).val)) ?_
        fun a2 h2 => ?_
      · unfold stream.Four.shake256_loop0_loop0
        refine each_lane _ id (fun l A => xorAt A (8 * (w.val % 17)) (le 8 ((x.val[w.val]!).val[l]!).val)) a ?_ ?_
        · intro l it it' s hl e
          simp only [stream.Four.shake256_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨a1, h1⟩
          rw [idx _ _ hl, bind_tc_ok]
          step as ⟨i1, k1⟩
          rw [this] at k1
          repeat first
            | with_reducible refine head (lift_eq _) ?_
            | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
            | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
            | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
          try dsimp only
          try simp only [put_def, get_def]
          refine (spec_ok _).2 ⟨_, rfl, fun n => ?_⟩
          rw [id, lane_xor _ _ _ _ _ (by omega) hl, k1, h1, getElem!_pos x.val _ hw']
          split_ifs with z
          · rw [z]; rfl
          · rfl
        · intro it it' s e
          simp only [stream.Four.shake256_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 rfl
      step as ⟨i, hi⟩
      rw [this] at hi
      step as ⟨i1, hi1⟩
      have len : ∀ l, (column (x.val.take w.val) l).length % 136 = 8 * (w.val % 17) := fun l => by
        rw [column_length, List.length_take, min_eq_left hw'.le]; omega
      split
      · rename_i c
        have c' : w.val % 17 = 16 := by rw [c] at hi; omega
        step with permute_spec a2 b as ⟨a3, a4, h3⟩
        refine ⟨(a3, a4), rfl, fun l hl => ?_⟩
        rw [column_take _ _ _ hw', taken_run_end (by norm_num) _ _ _ (by rw [len, le_length]; omega), len, ← h l hl, ← h2 l hl, h3 l hl]
      · rename_i c
        have c' : w.val % 17 ≠ 16 := fun z => c (UScalar.eq_of_val_eq (by omega))
        refine (spec_ok _).2 ⟨(a2, b), rfl, fun l hl => ?_⟩
        rw [column_take _ _ _ hw', taken_run (by norm_num) _ _ _ (by rw [len, le_length]; omega), len, ← h l hl, ← h2 l hl]
    · rintro it it' ⟨a, b⟩ e h
      simp only [stream.Four.shake256_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨(a, b), rfl, by simpa using h⟩
  · rintro ⟨a, b⟩ h
    refine spec_bind (Pₘ := fun r => ∀ l < 4, lane r l = xorByte (xorByte (lane a l) (8 * (x.val.length % 17)) 0x1F) 135 0x80) ?_
      fun r hr => (spec_ok _).2 (ahead_of 0x1F (by decide) m (fun l _ => by rw [Mldsa.shake256_eq]) fun l hl => ?_)
    · unfold stream.Four.shake256_loop1
      refine each_lane _ id (fun _ A => xorByte (xorByte A (8 * (x.val.length % 17)) 0x1F) 135 0x80) a ?_ ?_
      · intro l it it' s hl e
        simp only [stream.Four.shake256_loop1.body, e, bind_tc_ok]
        step as ⟨i1, k1⟩
        rw [this] at k1
        repeat first
          | with_reducible refine head (lift_eq _) ?_
          | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
          | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
          | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
        try dsimp only
        try simp only [put_def, get_def]
        step as ⟨i4, k4⟩
        step as ⟨i5, k5⟩
        repeat first
          | with_reducible refine head (lift_eq _) ?_
          | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
          | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
          | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
        try dsimp only
        try simp only [put_def, get_def]
        refine (spec_ok _).2 ⟨_, rfl, fun n => ?_⟩
        rw [id, id, pad_turn s i1 l (by omega) hl _ 0x1F rfl i4 (by rw [k4]; simp [U64.size, U64.numBits]) i5 (by omega), k1]
        rfl
      · intro it it' s e
        simp only [stream.Four.shake256_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    · rw [hr l hl, h l hl, closed, hm l hl, ← column, column_length, show 8 * x.val.length % 136 = 8 * (x.val.length % 17) by omega]

theorem labelled_spec {a l} (h : Labels a l) (h0 : label l ≠ []) (h1 : (label l).length < 32) (x : Std.Array Lanes 17#usize) :
    stream.Four.labelled a x ⦃ r => Ahead r (fun i => cshake l (x.val.flatMap fun w => le 8 (w.val[i]!).val)) 0 ⦄ := by
  unfold stream.Four.labelled
  have := w17
  have hh := head_length _ h0 h1
  refine head rfl (spec_bind (Pₘ := fun o : stream.Four => ∀ i < 4, lane o.state i = st a) ?_ fun o1 k1 => ?_)
  · unfold stream.Four.labelled_loop0
    refine index_loop _ (fun k (q : stream.Label × stream.Four) => q.1 = a ∧ ∀ j < k, ∀ i < 4, get q.2.state j i = a.val[j]!) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨_, o⟩ hj e ⟨rfl, k⟩
      have hj' : j.val < 25 := by simpa using hj
      simp only [stream.Four.labelled_loop0.body, e, bind_tc_ok]
      refine head (idx _ _ hj') (head (upd _ _ _ hj') ?_)
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun n hn i hi => ?_⟩
      rw [get, get_set _ _ _ _ hj']
      split_ifs with z
      · rw [z]; interval_cases i <;> rfl
      · exact k n (by omega) i hi
    · rintro it it' ⟨_, o⟩ e ⟨rfl, k⟩
      simp only [stream.Four.labelled_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨o, rfl, fun i hi => lane_of fun j hj => by rw [k j hj i hi, Mldsa.Sponge.lane_st _ _ hj]⟩
  refine spec_bind (Pₘ := fun o : stream.Four => ∀ i < 4, lane o.state i = xorAt (st a) 0 (column x.val i)) ?_ fun o2 k2 => ?_
  · unfold stream.Four.labelled_loop1
    refine index_loop _ (fun k (o : stream.Four) => ∀ i < 4, lane o.state i = xorAt (st a) 0 (column (x.val.take k) i)) _ _ _ _
      (by simp) k1 ?_ ?_
    · intro w it it' o hw e k
      have hw' : w.val < 17 := by omega
      simp only [stream.Four.labelled_loop1.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun o' : stream.Four => ∀ i < 4,
        lane o'.state i = xorAt (lane o.state i) (8 * w.val) (le 8 ((x.val[w.val]!).val[i]!).val)) ?_ fun o' k' => ?_
      · unfold stream.Four.labelled_loop1_loop0
        refine each_lane _ stream.Four.state (fun i A => xorAt A (8 * w.val) (le 8 ((x.val[w.val]!).val[i]!).val)) o ?_ ?_
        · intro i it it' s hi e
          unfold stream.Four.labelled_loop1_loop0.body
          refine head2 e ?_
          dsimp only
          repeat first
            | with_reducible refine head (lift_eq _) ?_
            | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
            | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
            | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
          try dsimp only
          try simp only [put_def, get_def]
          refine (spec_ok _).2 ⟨_, rfl, fun n => ?_⟩
          rw [lane_xor _ _ _ _ _ (by omega) hi]
          split_ifs with z
          · rw [z]
          · rfl
        · intro it it' s e
          simp only [stream.Four.labelled_loop1_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 rfl
      refine (spec_ok _).2 ⟨o', rfl, fun i hi => ?_⟩
      rw [k' i hi, k i hi, column_take _ _ _ (by simpa using hw'), xorAt_append, column_length, List.length_take,
        min_eq_left (by simp; omega), Nat.zero_add]
    · intro it it' o e k
      simp only [stream.Four.labelled_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨o, rfl, by rwa [List.take_of_length_le (by simp; omega)] at k⟩
  step with permute_spec o2.state o2.between as ⟨p, q, k3⟩
  refine spec_bind (Pₘ := fun r => ∀ i < 4, lane r i = xorByte (xorByte (lane p i) 0 4) 135 0x80) ?_
    fun r hr => (spec_ok _).2 (ahead_of 4 (by decide) (fun i => cshakeHead [] (label l) ++ column x.val i)
      (fun i _ => cshake_eq l h0 _) fun i hi => ?_)
  · unfold stream.Four.labelled_loop2
    refine each_lane _ id (fun _ A => xorByte (xorByte A 0 4) 135 0x80) p ?_ ?_
    · intro i it it' s hi e
      unfold stream.Four.labelled_loop2.body
      refine head2 e ?_
      dsimp only
      repeat first
        | with_reducible refine head (lift_eq _) ?_
        | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
        | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
        | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
      try dsimp only
      try simp only [put_def, get_def]
      step as ⟨i4, k4⟩
      step as ⟨i5, k5⟩
      repeat first
        | with_reducible refine head (lift_eq _) ?_
        | with_reducible refine head (idx _ _ (by with_unfolding_all (show _ < _; first | assumption | decide | (simp; omega)))) ?_
        | with_reducible refine head (upd _ _ _ (by with_unfolding_all assumption)) ?_
        | with_reducible refine head2 (idx_mut _ _ (by with_unfolding_all (first | decide | (simp; omega)))) ?_
      try dsimp only
      try simp only [put_def, get_def]
      refine (spec_ok _).2 ⟨_, rfl, fun n => ?_⟩
      exact pad_turn s 0#usize i (by decide) hi _ 4 rfl i4 (by rw [k4]; simp [U64.size, U64.numBits]) i5 (by omega) n
    · intro it it' s e
      simp only [stream.Four.labelled_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · have cl : (column x.val i).length = 136 := by rw [column_length]; simp
    rw [hr i hi, k3 i hi, k2 i hi, closed, taken_run_end (by norm_num) _ _ _ (by rw [hh, cl]), ← h, hh, List.length_append, hh, cl]

end Four
end Refine.Pingo
