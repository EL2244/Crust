import Refine.Glaze.Proof.Centred.File
import Refine.Glaze.Proof.Start.Fits
import Refine.Glaze.Proof.Parts.Rows
/-! # The names -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering Steer Steer.Tab
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct Gives Poly rq ri r2 Red)
open Ans (q_eq)
open Comb (vec_read format_set)

theorem put_at {l : List U8} {i : ℕ} {done : Bytes} (h : bytes (l.take i) = done) (x : List U8) (n : ℕ) (hn : x.length = n)
    (hl : i + n ≤ l.length) : (l.setSlice! i x).length = l.length ∧ bytes ((l.setSlice! i x).take (i + n)) = done ++ bytes x := by
  subst hn
  have e : l.setSlice! i x = (l.take i ++ x) ++ l.drop (i + x.length) := by
    simp only [List.setSlice!]; rw [min_eq_left (by omega), List.take_length]
  rw [e, List.take_left' (by simp; omega), bytes_append, h]
  exact ⟨by simp; omega, rfl⟩
theorem format_byte_spec (f) : list.format_byte f ⦃ x => x.val = formatOf f ⦄ := by cases f <;> exact (spec_ok _).2 rfl
theorem word4 (x : I64) : bytes (core.num.U32.to_le_bytes (IScalar.hcast .U32 x)).val = word 4 x.val := by
  rw [u32_to_le, IScalar.hcast_val_eq]; rfl
theorem word8 (x : I64) : bytes (core.num.U64.to_le_bytes (IScalar.hcast .U64 x)).val = word 8 x.val := by
  rw [u64_to_le, IScalar.hcast_val_eq]; rfl
theorem row_name_spec (r) : list.name r ⦃ a => bytes a.val = rowName r ⦄ := by
  unfold list.name
  simp only [lift, bind_tc_ok]
  step with format_byte_spec as ⟨f, ef⟩
  step as ⟨o1, e1⟩
  step as ⟨o2, e2⟩
  have h2 : bytes (o2.val.take 2) = le 1 (formatOf r.format) ++ le 1 r.cell_bits.val := by
    rw [e2, e1, ← ef, le_one, show le 1 r.cell_bits.val = le 1 (UScalar.cast .U8 r.cell_bits).val by rw [UScalar.cast_val_eq]; simp [le_succ, le, UScalarTy.numBits, Fin.ext_iff], le_one]
    simp [Array.repeat_val, List.replicate]
  step as ⟨s, back, _, ls, eb⟩
  step as ⟨s2, e3⟩
  obtain ⟨-, h4⟩ := put_at h2 s2.val 2 (by simp [e3]) (by simp)
  rw [← eb, e3, to_slice_val, two_bytes] at h4
  step as ⟨s3, back1, _, l3, eb1⟩
  step as ⟨s5, e5⟩
  obtain ⟨-, h8⟩ := put_at (e3 ▸ h4) s5.val 4 (by simp [e5]) (by simp)
  rw [← eb1, e5, to_slice_val, word4] at h8
  step as ⟨s6, back2, _, l6, eb2⟩
  step as ⟨s8, e8⟩
  obtain ⟨-, h12⟩ := put_at (e5 ▸ h8) s8.val 4 (by simp [e8]) (by simp)
  rw [← eb2, e8, to_slice_val, word4] at h12
  step as ⟨s9, back3, _, l9, eb3⟩
  step as ⟨s11, e11⟩
  obtain ⟨-, h16⟩ := put_at (e8 ▸ h12) s11.val 4 (by simp [e11]) (by simp)
  rw [← eb3, List.take_of_length_le (by simp)] at h16
  rw [h16, e11, to_slice_val, word4, rowName]
theorem up64 {ty} (x : UScalar ty) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem far_at (r d) (S : Sized r d) :
    comb.far d.level d.window ⦃ x => x.val = ((d.level.val + d.window.val / 2).toNat + Moulin.P / 2) % Moulin.P ⦄ := by
  obtain ⟨u0, u1⟩ := unit_bounds
  have small : ∀ {z : ℤ} {x : ℝ}, |Glaze.unit * z - x| ≤ Glaze.unit → 1 / 10 ^ 11 ≤ x → x ≤ 7 → 0 ≤ z ∧ z < 2 ^ 44 := by
    intro z x h a b
    have := abs_le.1 h
    constructor
    · by_contra c
      have : (z : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c).le
      nlinarith
    · by_contra c
      have : (2 : ℝ) ^ 44 ≤ z := by exact_mod_cast not_lt.1 c
      nlinarith
  have l0 : (1 : ℝ) ≤ r.level.val := by exact_mod_cast S.window.2.2.1
  have l1 : (r.level.val : ℝ) ≤ 6000 := by exact_mod_cast S.window.2.2.2.le
  have L := small S.window.1 (by linarith) (by linarith)
  have W := small S.window.2.1 (by norm_num) (by norm_num)
  unfold comb.far
  step as ⟨a, ea⟩
  have ea' : a.val = d.window.val / 2 := by rw [ea]; exact Int.tdiv_eq_ediv_of_nonneg W.1
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have ec' : (c.val : ℤ) = b.val := by
    rw [ec, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨p, ep⟩
  have := P_eq
  step as ⟨x, ex⟩
  step as ⟨e, ee⟩
  step as ⟨p', ep'⟩
  step as ⟨y, ey⟩
  rw [ey, ee, ex, ep, ep', ← ea', ← eb, ← ec', Int.toNat_natCast]
theorem record_spec (r d) (e : params.derive r = .ok d) (h2 : Sized r d) :
    list.record r ⦃ a => bytes a.val = record r d ⦄ := by
  unfold list.record
  simp only [e, lift, bind_tc_ok]
  step with format_byte_spec as ⟨f, ef⟩
  obtain ⟨w0, w1, ew⟩ := List.length_eq_two.1 (show r.widths.val.length = 2 by simp)
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step with far_at r d h2 as ⟨far, efar⟩
  generalize en : Array.make 21#usize _ _ = a
  have ea : record r d = (ints a.val).flatMap (word 8) := by
    have s1 := h2.signers
    have s2 := h2.sizes
    have := r.number.hBounds
    have := f.hBounds
    have fb : far.val < 2 ^ 62 := by rw [efar]; exact (Nat.mod_lt _ (by decide)).trans (by decide)
    simp only [UScalarTy.numBits] at *
    rw [← en, record]
    simp only [Array.make, Array.from_val, ints, List.map_cons, List.map_nil, e0, e1, ew, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega),
      up64 _ (by omega), up64 _ (by omega), up64 _ fb, ef, efar]
    rfl
  rw [ea]
  unfold list.record_loop
  have la : a.val.length = 21 := by simp
  refine index_loop _ (fun n (o : Std.Array U8 168#usize) => bytes (o.val.take (8 * n)) = ((ints a.val).take n).flatMap (word 8))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < 21 := by simpa using hi
    simp only [list.record_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, back, _, ls, eb⟩
    step as ⟨x, ex⟩
    step as ⟨s2, es⟩
    obtain ⟨-, h⟩ := put_at ho s2.val 8 (by simp [es]) (by simp; omega)
    refine ⟨_, rfl, ?_⟩
    rw [eb, e1, Nat.mul_succ, h, es, to_slice_val, word8, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ex]
    simp [ints]
  · intro it it' o e ho
    simp only [list.record_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using ho⟩
theorem name_spec (r d) (e : params.derive r = .ok d) (h2 : Sized r d) (bd pd) :
    centred.name r bd pd ⦃ a => bytes a.val = steeringName r d (bytes bd.val) (bytes pd.val) ⦄ := by
  unfold centred.name
  simp only [lift, bind_tc_ok]
  step as ⟨s, back, _, ls, eb⟩
  step with record_spec r d e h2 as ⟨a, ea⟩
  refine spec_bind (labelled_fed (named "glaze/steer-name" (by simp)) _ (by simp)) fun x hx => ?_
  step with fed_digest hx as ⟨a1, e1⟩
  step as ⟨s6, e6⟩
  obtain ⟨-, h⟩ := put_at (l := (Array.repeat 65#usize r.number).val) (i := 1) rfl s6.val 64 (by simp [e6]) (by simp)
  rw [← eb, List.take_of_length_le (by simp)] at h
  rw [h, e6, to_slice_val, e1, steeringName, le_one, ← ea]
  simp [parts, Array.repeat_val, List.replicate]
theorem names : Names := fun r => ⟨row_name_spec r, fun d e h2 => ⟨record_spec r d e h2, name_spec r d e h2⟩⟩

end Refine.Glaze.Centred
