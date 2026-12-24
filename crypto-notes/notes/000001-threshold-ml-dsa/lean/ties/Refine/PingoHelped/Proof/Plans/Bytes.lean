import Refine.PingoHelped.Proof.Plans.Calls
import Refine.Pingo.Proof.Keys.Setup
/-! # The head as bytes -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem put_word (out : alloc.vec.Vec U8) (w : U64) (n : ℕ) (e : w.val = n % 2 ^ 64) (h : out.val.length < 2 ^ 20) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (core.num.U64.to_le_bytes w).to_slice ⦃ o =>
      bytes o.val = bytes out.val ++ le 8 n ∧ o.val.length = out.val.length + 8 ⦄ := by
  have := @usize_big
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun o ho => ⟨?_, by simp [ho]⟩
  rw [ho, bytes_append, to_slice_val, Kg.u64_le, e, ← Nm.le_mod 8 n]; rfl
theorem put_half (out : alloc.vec.Vec U8) (w : U16) (n : ℕ) (e : w.val = n % 2 ^ 16) (h : out.val.length < 2 ^ 20) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (core.num.U16.to_le_bytes w).to_slice ⦃ o =>
      bytes o.val = bytes out.val ++ le 2 n ∧ o.val.length = out.val.length + 2 ⦄ := by
  have := @usize_big
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun o ho => ⟨?_, by simp [ho]⟩
  rw [ho, bytes_append, to_slice_val, u16_to_le, e, ← Nm.le_mod 2 n]; rfl
theorem beta_loop (a : Std.Array I64 7#usize) (l : List ℕ) (h : ints a.val = l.map (↑)) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 19) :
    rows.Row.numbers_loop0_loop0 ⟨0#usize, 7#usize⟩ out a ⦃ o => bytes o.val = bytes out.val ++ l.flatMap (le 8) ∧ o.val.length = out.val.length + 56 ⦄ := by
  have len : l.length = 7 := by simpa [ints] using (congrArg List.length h).symm
  unfold rows.Row.numbers_loop0_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ (l.take k).flatMap (le 8) ∧ o.val.length = out.val.length + 8 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨q1, q2⟩
    have hi : i.val < 7 := hi
    simp only [rows.Row.numbers_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    have v : y.val = (l[i.val] : ℤ) := by
      have := List.getElem_of_eq h (i := i.val) (by simpa [ints] using hi); simpa [ints, hy] using this
    step with put_word o (IScalar.hcast .U64 y) l[i.val] (by rw [IScalar.hcast_val_eq, v]; simp only [UScalarTy.numBits]; omega) (by omega) as ⟨o', a1, a2⟩
    exact ⟨_, rfl, by rw [a1, q1, Kg.take_flat _ _ (by omega), List.append_assoc], by omega⟩
  · rintro it it' o e q
    simp only [rows.Row.numbers_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [q.1, List.take_of_length_le (by simp [len])], q.2⟩
/-- The ten numbers of the slot s. -/
def Line.slot (l : Line) (s : ℕ) : List ℕ := let e := l.estimates.getD s (0, (0, 0), []); [e.1, e.2.1.1, e.2.1.2] ++ (range 7).map (e.2.2.getD · 0)
theorem numbers_spec {r l} (h : IsLine r l) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 16) : rows.Row.numbers r out ⦃ o =>
    bytes o.val = bytes out.val ++ ([l.piece.1, l.piece.2, 0, 0] ++ (range 3).flatMap l.slot).flatMap (le 8) ∧ o.val.length = out.val.length + 272 ⦄ := by
  obtain ⟨-, -, -, hp, -, -, he⟩ := h
  have big := @usize_big
  have two {a : Std.Array U64 2#usize} {u v : ℕ} (e : nats a.val = [u, v]) : (a.val[0]'(by simp)).val = u ∧ (a.val[1]'(by simp)).val = v :=
    ⟨by simpa [nats] using List.getElem_of_eq e (i := 0) (by simp [nats]), by simpa [nats] using List.getElem_of_eq e (i := 1) (by simp [nats])⟩
  have md (w : U64) : w.val = w.val % 2 ^ 64 := (Nat.mod_eq_of_lt (u64_lt w)).symm
  unfold rows.Row.numbers
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step with put_word out a a.val (md a) (by omega) as ⟨o1, a1, a2⟩
  step as ⟨b, hb⟩
  step with put_word o1 b b.val (md b) (by omega) as ⟨o2, b1, b2⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o3 c1 => ?_
  have l3 : o3.val.length = out.val.length + 32 := by simp [c1]; omega
  have e3 : bytes o3.val = bytes out.val ++ [l.piece.1, l.piece.2, 0, 0].flatMap (le 8) := by
    rw [c1, bytes_append, b1, a1, ha, hb, (two hp).1, (two hp).2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
    congr 3
  unfold rows.Row.numbers_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes o3.val ++ ((range k).flatMap l.slot).flatMap (le 8) ∧
    o.val.length = o3.val.length + 80 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro s it it' o hs e ⟨q1, q2⟩
    have hs : s.val < 3 := hs
    simp only [rows.Row.numbers_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    have v := List.getElem_of_eq he (i := s.val) (by simpa using hs)
    simp only [List.getElem_map, List.getElem_range, ← hy, Prod.mk.injEq] at v
    obtain ⟨v1, v2, v3⟩ := v
    step with put_word o (UScalar.cast .U64 y.size) y.size.val (by rw [UScalar.cast_val_eq]; rfl) (by omega) as ⟨p1, d1, d2⟩
    step as ⟨u, hu⟩
    step with put_word p1 u u.val (md u) (by omega) as ⟨p2, d3, d4⟩
    step as ⟨w, hw⟩
    step with put_word p2 w w.val (md w) (by omega) as ⟨p3, d5, d6⟩
    step with beta_loop y.beta ((range 7).map ((l.estimates.getD s.val (0, (0, 0), [])).2.2.getD · 0)) (by rw [v3, List.map_map]; rfl) p3 (by omega) as ⟨p4, d7, d8⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [d7, d5, d3, d1, q1, List.range_succ (n := s.val), List.flatMap_append, List.flatMap_append, hu, hw, (two v2).1, (two v2).2, v1]
    simp only [Line.slot, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil, List.flatMap_append]
  · rintro it it' o e q
    simp only [rows.Row.numbers_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [q.1, e3, List.flatMap_append, List.append_assoc]; rfl, by have := q.2; simp at this; omega⟩
theorem fixed_eq : rows.FIXED = ok 354#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show rows.FIXED ⦃ r => r.val = 354 ⦄ by unfold rows.FIXED; step*)
  rw [e]; congr 1; scalar_tac
theorem base_bytes {x : pingo.params.Row} {r : Coin.Row} (h : Nine x r) (s : r.T < 64 ∧ r.N < 64 ∧ r.f < 64 ∧ r.active < 64 ∧ r.nE < 64) :
    pingo.params.Row.bytes x ⦃ y => bytes y.val = [r.T, r.N, r.f, r.active, r.dev1, r.dev2, r.B4, r.level2, r.nE].flatMap (le 8) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold pingo.params.Row.bytes
  simp only [lift, bind_tc_ok]
  refine Kg.row_loop _ _ ?_ _
  have c (u : Usize) (hu : u.val < 64) : (UScalar.hcast .I64 u).val = u.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  simp [ints, c _ (h1 ▸ s.1), c _ (h2 ▸ s.2.1), c _ (h3 ▸ s.2.2.1), c _ (h4 ▸ s.2.2.2.1), c _ (h9 ▸ s.2.2.2.2), h1, h2, h3, h4, h5, h6, h7, h8, h9]
theorem byte_le (x : U8) : le 1 x.val = [byte x] := by
  have : x.val < 256 := by scalar_tac
  simp [le, byte, Fin.ext_iff, Nat.mod_eq_of_lt this]
/-- The head of any plan on a listed row with few lists. -/
theorem bytes_at {p : rows.Plan} {x : Plan} (h : IsPlan p x) (f : x.line.Fine) (hl : x.lists.length ≤ 25) :
    rows.Plan.bytes p ⦃ v => bytes v.val = x.head ⦄ := by
  have big := @usize_big
  have ln := h.len
  have r := f.1
  have ver : rows.Plan.version p ⦃ a b => a.val = (if x.forms = 0 then 4 else 5) ∧
      b.val = if x.forms ≠ 0 then x.forms else if x.line.dealt then 2 else if x.closed then 129 else 1 ⦄ := by
    have e := h.2.2.2.2.2
    unfold rows.Plan.version rows.AHEAD rows.ONLINE rows.DEALT rows.SEEDS rows.CLOSED
    rw [h.1.2.2.2.2.2.1, h.2.2.1]
    split
    · have : x.forms ≠ 0 := by scalar_tac
      simp [this, e]
    · have : x.forms = 0 := by scalar_tac
      split_ifs <;> simp_all [lift]
  unfold rows.Plan.bytes
  simp only [fixed_eq, lift, bind_tc_ok]
  step as ⟨i, _⟩
  step as ⟨j, _⟩
  step with ver as ⟨a, b, ha, hb⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 e1 => ?_
  have l1 : o1.val.length = 4 := by simp [e1]
  step with put_half o1 (UScalar.cast .U16 p.approvers) x.approvers (by rw [UScalar.cast_val_eq, h.2.1]; rfl) (by omega) as ⟨o2, e2, l2⟩
  step with put_half o2 (UScalar.cast .U16 p.receivers) x.receivers (by rw [UScalar.cast_val_eq, h.2.2.2.2.1]; rfl) (by omega) as ⟨o3, e3, l3⟩
  step with put_half o3 (UScalar.cast .U16 p.row.cell) x.line.cell (by rw [UScalar.cast_val_eq, h.1.2.2.2.2.1]; rfl) (by omega) as ⟨o4, e4, l4⟩
  step with base_bytes h.1.1 ⟨by omega, by omega, by omega, by omega, f.2.2.2.2.2.2.2.2.1⟩ as ⟨y, hy⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o5 e5 => ?_
  have l5 : o5.val.length = 82 := by simp [e5]; omega
  step with numbers_spec h.1 o5 (by omega) as ⟨o6, e6, l6⟩
  have k : (IScalar.hcast .U8 (read_discriminant p.row.kind : Isize)).val = x.line.kind := by
    rw [← h.1.2.1]; cases p.row.kind <;> simp [read_discriminant, rows.Kind.read_discriminant, IScalar.hcast_val_eq]
  have st : (UScalar.cast_fromBool .U8 p.row.stock).val = x.line.stock.toNat := by
    rw [← h.1.2.2.1]; cases p.row.stock <;> rfl
  have top : bytes o6.val = x.fixed := by
    rw [e6, e5, bytes_append, to_slice_val, hy, e4, e3, e2, e1, Plan.fixed, ← ha, ← hb, ← k, ← st, Line.numbers]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil, List.flatMap_append, byte_le]
    rfl
  unfold rows.Plan.bytes_loop
  refine index_loop _ (fun n (o : alloc.vec.Vec U8) => bytes o.val = x.fixed ++ (x.lists.take n).flatMap (le 8) ∧ o.val.length = 354 + 8 * n)
    _ _ _ _ (by simp) ⟨by simpa using top, by simp; omega⟩ ?_ ?_
  · rintro m it it' o hm e ⟨q1, q2⟩
    have hm : m.val < x.lists.length := by simpa [ln] using hm
    simp only [rows.Plan.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index]
    step with nats_at h.2.2.2.1 m hm as ⟨G, hG⟩
    step with put_word o G G.val (Nat.mod_eq_of_lt (u64_lt G)).symm (by omega) as ⟨o', a1, a2⟩
    exact ⟨_, rfl, by rw [a1, q1, Kg.take_flat _ _ hm, List.append_assoc, hG, getElem!_pos], by omega⟩
  · rintro it it' o e q
    simp only [rows.Plan.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [q.1, List.take_of_length_le (by simp [ln]), Plan.head]⟩

end Refine.PingoHelped
