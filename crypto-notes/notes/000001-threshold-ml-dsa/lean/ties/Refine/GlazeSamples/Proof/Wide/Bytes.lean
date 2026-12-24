import Refine.GlazeSamples.Proof.Wide.Number
import Refine.GlazeSamples.Proof.Wide.Pack
/-! # Reading and drawing residues modulo Q2 -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open MoulinUnaided.Ring (big three lt64 big_three less_spec Mask)
open GlazeLasting.Arith.Own (number_append number_drop number_take le_add le_congr u128_to_le draws_cons firstKept_skip firstKept_from)
open moulin_mpc.ring.int192 (I192)
open Glaze (Flow Runs firstKept draws loop_turn loop_div)
open Mldsa (Gives read)

theorem near {a : ℕ} (h : a < 2 ^ 176) : |(a : ℤ) - (Q2 : ℕ)| < 2 ^ 191 := by
  have q := Q2_lt
  generalize Q2 = m at *
  rw [abs_lt]; omega
theorem read_len (f : Flow) (j n : ℕ) : (read f j n).length = n := List.length_ofFn
theorem unpack_spec (q2 : wide.Q2 ⦃ r => big r = Q2 ⦄) (b : Slice U8) (n : Usize) (hn : 22 * n.val ≤ Usize.max) : wide.unpack b n ⦃ r =>
    Option.Rel (fun (x : alloc.vec.Vec I192) v => Bigs x.val v) r (unpackWide n.val (bytes b.val)) ⦄ := by
  have hB := bytes_val
  unfold wide.unpack
  step as ⟨k, hk⟩
  split
  · rw [spec_ok, unpackWide, if_neg (by rw [bytes_length]; scalar_tac)]; exact .none
  have lb : b.val.length = 22 * n.val := by scalar_tac
  let W (i : ℕ) : ℕ := number (((bytes b.val).drop (22 * i)).take 22)
  have key : wide.unpack_loop ⟨0#usize, n⟩ b (alloc.vec.Vec.with_capacity I192 n) 1#u64 ⦃ r =>
      Bigs r.1.val ((List.range n.val).map fun i => (W i : ℤ)) ∧ r.2.val = if ∀ i < n.val, W i < Q2 then 1 else 0 ⦄ := by
    unfold wide.unpack_loop
    refine index_loop _ (fun m (s : alloc.vec.Vec I192 × U64) => Bigs s.1.val ((List.range m).map fun i => (W i : ℤ)) ∧ s.2.val = if ∀ i < m, W i < Q2 then 1 else 0)
      _ _ _ _ (by simp) ⟨by simp [Bigs, alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, below⟩ hi e ⟨ho, hb⟩
      dsimp only at ho hb
      have lo : o.val.length = i.val := by simpa using congrArg List.length ho
      simp only [wide.unpack_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      step as ⟨j2, hj2⟩
      step as ⟨s, s1, s2⟩
      refine spec_bind (number_spec s (by scalar_tac)) fun x hx => ?_
      have ex : big x = W i.val := by
        rw [hx, s1, hj, hj2, hj1, hB, List.slice, bytes_take, bytes_drop, List.take_take, show min 22 (22 * (i.val + 1) - 22 * i.val) = 22 by omega]
      step as ⟨o1, ho1⟩
      step as ⟨y, hy⟩
      have ey : y = x := by rw [hy]; simp [ho1, lo]
      refine spec_bind q2 fun m hm => ?_
      have lt : W i.val < 2 ^ 176 := number_lt22 _
      refine spec_bind (less_spec y m (by rw [ey, ex, hm]; exact near lt)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · show Bigs o1.val _
        rw [Bigs, ho1, List.map_append, ho, List.range_succ, List.map_append]; simp [ex]
      · show (below &&& u).val = _
        rw [UScalar.val_and, hb]
        rw [ey, ex, hm] at hu
        by_cases c : W i.val < Q2
        · rw [hu.1 (by exact_mod_cast c)]
          by_cases d : ∀ j < i.val, W j < Q2
          · rw [if_pos d, if_pos fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl; exact d j h; exact c]; rfl
          · rw [if_neg d, if_neg fun h => d fun j hj => h j (by omega)]; rfl
        · rw [hu.2 (by exact_mod_cast c), if_neg (c := ∀ j < i.val + 1, W j < Q2) fun h => c (h _ (by omega))]; simp
    · rintro it it' ⟨o, below⟩ e h
      simp only [wide.unpack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind key ?_
  rintro ⟨o, below⟩ ⟨ho, hb⟩
  dsimp only at ho hb
  step as ⟨t, ht⟩
  have cutW : (GlazeJoined.cut 22 n.val (bytes b.val)).map number = (List.range n.val).map W := by rw [GlazeJoined.cut, List.map_map]; rfl
  have all : (∀ x ∈ (List.range n.val).map W, x < Q2) ↔ ∀ i < n.val, W i < Q2 := by simp
  simp only [unpackWide, cutW, bytes_length, lb, true_and, all]
  split
  · rename_i c
    have c : ∀ i < n.val, W i < Q2 := by by_contra d; rw [if_neg d, ← ht, c] at hb; simp at hb
    rw [spec_ok, if_pos c]; exact .some (by rw [List.map_map]; exact ho)
  · rename_i c
    have c : ¬ ∀ i < n.val, W i < Q2 := fun d => c (UScalar.eq_of_val_eq (by rw [ht, hb, if_pos d]; rfl))
    rw [spec_ok, if_neg c]; exact .none

theorem draws_from {f : Flow} {n i p} (h : draws (drawWide f) n i = some p) : i ≤ p.2 := by
  induction n generalizing i p with
  | zero => cases h; rfl
  | succ n ih =>
    rw [draws_cons] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih hr
    have := firstKept_from hq
    dsimp only at *; omega
theorem fill_turn (q2 : wide.Q2 ⦃ r => big r = Q2 ⦄) {f j} (s : mldsa.keccak.Stream) (o : Slice I192) (b : Std.Array U8 22#usize) (d : Usize) (g : Gives s f j)
    (h : d.val < o.val.length) : wide.fill_loop.body s o b d ⦃ r => ∃ s' o' b' d' x, r = .cont (s', o', b', d') ∧ Gives s' f (j + 22) ∧
      big x = number (read f j 22) ∧ o'.val = o.val.set d.val x ∧ d'.val = d.val + if number (read f j 22) < Q2 then 1 else 0 ⦄ := by
  unfold wide.fill_loop.body
  rw [if_pos (by scalar_tac)]
  step as ⟨s1, back, e1, e2⟩
  step with Mldsa.squeeze_spec s s1 g as ⟨t, y, y1, y2, y3⟩
  have l1 : s1.val.length = 22 := by rw [e1]; simp
  have ly : y.val.length = 22 := by scalar_tac
  step as ⟨s4, h4⟩
  have v4 : s4.val = y.val := by rw [h4, e2]; simp [Array.from_slice, ly]
  refine spec_bind (number_spec s4 (by simp [Slice.length, v4, ly])) fun x hx => ?_
  have ex : big x = number (read f j 22) := by
    rw [hx, v4, y2, l1, List.take_of_length_le (read_len ..).le]
  have lt : number (read f j 22) < 2 ^ 176 := (number_lt _).trans_eq (by rw [read_len]; norm_num)
  step as ⟨o1, ho1⟩
  step as ⟨z, hz⟩
  have ez : z = x := by rw [hz]; simp [ho1]
  refine spec_bind q2 fun m hm => ?_
  refine spec_bind (less_spec z m (by rw [ez, ex, hm]; exact near lt)) fun u hu => ?_
  rw [ez, ex, hm] at hu
  have bit : (u &&& 1#u64).val = if number (read f j 22) < Q2 then 1 else 0 := by
    rw [UScalar.val_and]
    split
    · rename_i c; rw [hu.1 (by exact_mod_cast c)]; rfl
    · rename_i c; rw [hu.2 (by exact_mod_cast c)]; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  have cv : (UScalar.cast .Usize v).val = if number (read f j 22) < Q2 then 1 else 0 := by
    rw [UScalar.cast_val_eq, hv, bit]; split
    · exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (show System.Platform.numBits ≠ 0 by have := System.Platform.numBits_eq; omega))
    · rfl
  have mx : o.val.length ≤ Usize.max := o.property
  have : d.val + (UScalar.cast .Usize v).val ≤ Usize.max := by rw [cv]; split <;> omega
  step as ⟨d2, hd⟩
  exact ⟨_, _, _, _, x, rfl, l1 ▸ y3, ex, by simp [ho1], by rw [hd, cv]⟩
theorem fill_spec (q2 : wide.Q2 ⦃ r => big r = Q2 ⦄) {f i} (s : mldsa.keccak.Stream) (out : Slice I192) (g : Gives s f i) :
    Runs (wide.fill s out) (draws (drawWide f) out.length i) fun r y => Bigs r.2.val y.1 ∧ Gives r.1 f y.2 := by
  let I (σ : mldsa.keccak.Stream × Slice I192 × Std.Array U8 22#usize × Usize) (j : ℕ) : Prop := Gives σ.1 f j ∧ σ.2.1.val.length = out.val.length ∧
    σ.2.2.2.val ≤ out.val.length ∧ ∃ xs, Bigs (σ.2.1.val.take σ.2.2.2.val) xs ∧
      draws (drawWide f) out.length i = (draws (drawWide f) (out.val.length - σ.2.2.2.val) j).map fun q => (xs ++ q.1, q.2)
  have turn (σ j) (h : I σ j) (lt : σ.2.2.2.val < out.val.length) :
      wide.fill_loop.body σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 ⦃ r => ∃ σ' j', r = .cont σ' ∧ j < j' ∧ I σ' j' ⦄ := by
    obtain ⟨s, o, b, d⟩ := σ
    obtain ⟨g, l, -, xs, hx, e⟩ := h
    dsimp only at *
    refine spec_mono (fill_turn q2 s o b d g (by omega)) ?_
    rintro _ ⟨s', o', b', d', x, rfl, g', ex, ho, hd⟩
    obtain ⟨k, hk⟩ : ∃ k, out.val.length - d.val = k + 1 := ⟨out.val.length - d.val - 1, by omega⟩
    refine ⟨_, j + 22, rfl, by omega, g', by rw [ho]; simpa using l, by dsimp only; rw [hd]; split <;> omega, ?_⟩
    dsimp only
    by_cases c : number (read f j 22) < Q2
    · rw [if_pos c] at hd
      refine ⟨xs ++ [big x], ?_, ?_⟩
      · rw [ho, hd, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, Bigs, List.map_append, hx]; rfl
      · rw [e, hk, draws_cons, show out.val.length - d'.val = k by omega, drawWide, Glaze.firstKept_first (v := big x) (by rw [if_pos c, ex])]
        simp [Function.comp_def]
    · rw [if_neg c, Nat.add_zero] at hd
      refine ⟨xs, by rw [ho, hd, List.take_set_of_le le_rfl]; exact hx, ?_⟩
      rw [e, hd, hk, draws_cons, draws_cons, drawWide, firstKept_skip (if_neg c)]
  have start (b) : I (s, out, b, 0#usize) i := ⟨g, rfl, by simp, [], by simp [Bigs], by simp⟩
  unfold wide.fill wide.fill_loop
  cases e : draws (drawWide f) out.length i with
  | none =>
    have : ∀ b, loop (fun (s1, out1, b1, done2) => wide.fill_loop.body s1 out1 b1 done2) (s, out, b, 0#usize) = .div := fun b => by
      refine loop_div _ (fun σ => ∃ j, I σ j) ?_ _ ⟨i, start b⟩
      rintro σ ⟨j, h⟩
      refine spec_mono (turn σ j h ?_) fun r ⟨σ', j', a, _, c⟩ => ⟨σ', a, j', c⟩
      obtain ⟨-, -, le, xs, -, e'⟩ := h
      by_contra n
      rw [e, show out.val.length - σ.2.2.2.val = 0 by omega] at e'; cases e'
    show _ = _
    simp only [this]; simp
  | some y =>
    have all (m) : ∀ σ j, I σ j → y.2 - j < m → loop (fun (s1, out1, b1, done2) => wide.fill_loop.body s1 out1 b1 done2) σ ⦃ r =>
        Bigs r.2.1.val y.1 ∧ Gives r.1 f y.2 ⦄ := by
      induction m with
      | zero => intro _ _ _ h; omega
      | succ m ih =>
        intro σ j h hm
        rw [loop_turn]
        by_cases lt : σ.2.2.2.val < out.val.length
        · refine spec_bind (turn σ j h lt) ?_
          rintro _ ⟨σ', j', rfl, hj, h'⟩
          refine ih σ' j' h' ?_
          obtain ⟨-, -, -, xs, -, e'⟩ := h'
          rw [e] at e'
          obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 e'.symm
          have := draws_from hq
          rw [← e'] at hm ⊢; dsimp only at *; omega
        · obtain ⟨s, o, b, d⟩ := σ
          obtain ⟨g, l, le, xs, hx, e'⟩ := h
          dsimp only at *
          rw [e, show out.val.length - d.val = 0 by omega] at e'
          cases e'
          unfold wide.fill_loop.body
          rw [if_neg (by scalar_tac)]
          rw [List.take_of_length_le (by omega)] at hx
          simpa using ⟨hx, g⟩
    refine Runs.some (spec_bind (all _ _ _ (start _) (Nat.lt_succ_self _)) ?_)
    rintro ⟨s1, o1, b1⟩ h
    obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b1
    simp only [uncurry_apply_pair, hb, bind_tc_ok]
    exact (spec_ok _).2 h

end Refine.GlazeSamples.Wide.Own
