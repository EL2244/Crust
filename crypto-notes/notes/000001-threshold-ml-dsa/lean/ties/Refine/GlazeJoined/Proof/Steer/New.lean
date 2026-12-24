import Refine.GlazeJoined.Proof.Steer.Tables
/-! # Table::new -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

/-- What steering and its test read of a row. -/
structure Facts (r : rows.Row) : Prop where
  (signers : r.core.signers.val ≤ 25) (bits : r.core.cell_bits.val = 11 ∧ r.centrings.val = 5 ∧ r.moves.val = 10)
  (dev2 : 23500 ≤ r.core.dev2.val ∧ r.core.dev2.val ≤ 31000) (dev1 : 0 < r.core.dev1.val ∧ r.core.dev1.val < 2 ^ 18)
  (dev0 : 0 < r.core.dev0.val ∧ r.core.dev0.val < 2 ^ 16) (bar : 0 < r.core.bar.val ∧ r.core.bar.val ≤ 1024)
theorem facts {r : rows.Row} (h : IsRow r) : Facts r := by
  have all : ∀ x ∈ allRows, x.1.length = 22 ∧ x.1[6]! ≤ 25 ∧ (x.1[7]! = 11 ∧ x.1[19]! = 5 ∧ x.1[20]! = 10) ∧ (23500 ≤ x.1[9]! ∧ x.1[9]! ≤ 31000) ∧
      (0 < x.1[8]! ∧ x.1[8]! < 2 ^ 18) ∧ (0 < x.1[10]! ∧ x.1[10]! < 2 ^ 16) ∧ 0 < x.1[21]! ∧ x.1[21]! ≤ 1024 := by decide +kernel
  obtain ⟨-, a⟩ := all _ h.1
  obtain ⟨w0, w1, ew⟩ : ∃ a b, r.core.widths.val = [a, b] := List.length_eq_two.1 r.core.widths.property
  simp only [columns, ew, ints, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero] at a
  obtain ⟨a1, ⟨a2, a3, a4⟩, a5, a6, a7, a8⟩ := a
  exact ⟨by exact_mod_cast a1, ⟨by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩, a5, a6, a7, a8⟩

theorem new_spec (r : rows.Row) (hr : Facts r) (p : glaze.fips.Public) (A : Glaze.Dealer.Matrix p.format) (hA : IsMatrix p.a A)
    (ht : p.t0.length = (par (setOf p.format)).k ∧ ∀ x ∈ p.t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096) (f : glaze.centred.File) (Φ : File)
    (hf : FileIs f Φ ∧ ∀ i < 256, |Φ.v0 i| ≤ 2 ^ 23) :
    steer.Table.new p r f ⦃ T => T.format = p.format ∧ TableIs T (steerKey r p A) Φ r.core.signers.val ⦄ := by
  have hQ := Q_val
  have hD : steer.DROP = 6#u32 := by unfold steer.DROP; rfl
  have hM : steer.MOST = 12#usize := by unfold steer.MOST; rfl
  obtain ⟨d1, d2⟩ := hr.dev2
  obtain ⟨b1, b2, b3⟩ := hr.bits
  unfold steer.Table.new
  step as ⟨k, ek⟩
  step with fresh_rows core.clone.CloneU32 (fun _ => rfl) 0#u32 k as ⟨v, lv, _⟩
  step with columns_spec p.a A hA (by cases p.format <;> decide) k ek (alloc.vec.Vec.with_capacity _ k) rfl v (lv.trans ek) as ⟨first, second, f1, f2, f3⟩
  simp only [glaze.centred.File.impl.v0, bind_tc_ok]
  step with image_spec first.deref _ _ (by rw [deref_val]; exact f1) f.v0 Φ.v0 hf.1.v0 as ⟨im, him⟩
  step with fresh_rows core.clone.CloneU32 (fun _ => rfl) 0#u32 k as ⟨v1, l1, _⟩
  step with fresh_rows core.clone.CloneU16 (fun _ => rfl) 0#u16 k as ⟨v2, l2, _⟩
  step with moved_spec im _ _ him (fun _ _ => Glaze.Steer.times_range _ _ _) k ek v1 v2 (l1.trans ek) (l2.trans ek) as ⟨moved, phases, m1, m2, m3, m4⟩
  have sq : 0 ≤ r.core.dev2.val * r.core.dev2.val ∧ r.core.dev2.val * r.core.dev2.val ≤ 31000 * 31000 := ⟨by positivity, by nlinarith⟩
  step as ⟨i, ei⟩
  step with Glaze.Steer.tau_spec p.format as ⟨tau, et, tl⟩
  simp only [lift, bind_tc_ok]
  have c2 : (UScalar.hcast .I64 tau).val = tau.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I64 tau = t2 at c2
  step as ⟨i3, e3⟩
  have e3' : i3.val = 2 ^ 26 := by rw [e3]; simp [I64.size, I64.numBits]; decide
  have : 0 ≤ t2.val * i3.val ∧ t2.val * i3.val ≤ 60 * 2 ^ 26 := by rw [c2, e3']; omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5' : i5.val = tau.val * 2 ^ 26 / 12 := by rw [e5, e4, c2, e3']; exact Int.tdiv_eq_ediv_of_nonneg (by positivity)
  step as ⟨i6, e6⟩
  have e6' : i6.val = r.core.dev2.val ^ 2 + (par (setOf p.format)).tau * 2 ^ 26 / 12 := by rw [e6, ei, e5', et, _root_.sq]
  have r6 : 0 ≤ i6.val ∧ i6.val < 36100 ^ 2 := by rw [e6, ei, e5']; omega
  have e7 : (IScalar.hcast .U64 i6).val = i6.val.toNat := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  generalize IScalar.hcast .U64 i6 = i7 at e7
  have root : Nat.sqrt i7.val < 36100 := Nat.sqrt_lt'.2 (by rw [e7]; omega)
  simp only [core.num.U64.isqrt, bind_tc_ok]
  have ew : (UScalar.hcast .I64 (⟨BitVec.ofNat 64 (Nat.sqrt i7.val)⟩ : U64)).val = Nat.sqrt i7.val := by
    have : (⟨BitVec.ofNat 64 (Nat.sqrt i7.val)⟩ : U64).val = Nat.sqrt i7.val := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]; omega
    rw [UScalar.hcast_val_eq, this]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I64 (⟨BitVec.ofNat 64 (Nat.sqrt i7.val)⟩ : U64) = w at ew
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have e10' : i10.val = Nat.sqrt i7.val * 24 / 10 := by rw [e10, e9, ew]; exact Int.tdiv_eq_ediv_of_nonneg (by positivity)
  step as ⟨i11, e11⟩
  have e11' : i11.val = i10.val * 2 ^ 16 := by
    rw [e11, Int.shiftLeft_eq]
    exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
  step as ⟨i12, e12⟩
  have e12' : i12.val = i11.val / 8380417 := by rw [e12, hQ]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  step as ⟨i13, e13⟩
  have e13' : i13.val = Nat.sqrt i7.val * 24 / 10 * 2 ^ 16 / 8380417 / 16 := by rw [e13, Scalar.shr_eq, e12', e11', e10']; rfl
  have e14 : ((IScalar.hcast .U16 i13).val : ℤ) = i13.val ∧ i13.val < 64 := by
    rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  have e16' : i16.val = r.core.dev2.val * 24 / 10 := by rw [e16, e15]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp only [hD]
  step as ⟨i17, e17⟩
  have e17' : i17.val = r.core.dev2.val * 24 / 10 / 64 := by rw [e17, Scalar.shr_eq, e16']; rfl
  have e18 : (IScalar.cast .I16 i17).val = i17.val := by
    rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
  step as ⟨i19, e19⟩
  step as ⟨i20, e20⟩
  step as ⟨i21, e21⟩
  have e21' : i21.val = 5 := by rw [e21, core.cmp.impls.OrdU32.min]; split <;> scalar_tac
  have : i21.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i22, e22⟩
  step as ⟨i24, e24⟩
  have e24' : i24.val = 10 := by rw [e24, core.cmp.impls.OrdUsize.min, hM]; split <;> scalar_tac
  step with set_t0_spec _ p.t0.deref (by rw [deref_val]; exact ht.2) as ⟨T, eT, lT⟩
  rw [deref_val, show p.t0.val.length = _ from ht.1] at lT
  rw [eT]
  have := hr.signers
  refine ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, by omega⟩, ⟨?_, rfl⟩, ⟨?_, e24'⟩, hf, f1, ⟨f2, f3⟩, ⟨m1, m2⟩, ⟨m3, m4⟩, ?_⟩, lT⟩
  · show i20.val = _
    rw [e20, e19, hQ, b1, Scalar.shr_eq]; rfl
  · show i22.val = _
    rw [e22, e21']; exact Nat.mod_eq_of_lt (by have := usize_big; simp only [Usize.size, Usize.numBits, UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp [*])
  · have : i13.val = Glaze.Steering.reach (steerKey r p A) := by rw [e13', e7, e6', Glaze.Steering.reach, q_eq]; rfl
    exact ⟨e14.1.trans this, this ▸ e14.2, e18.trans e17', by show 0 ≤ (IScalar.cast .I16 i17).val; omega,
      by show (IScalar.cast .I16 i17).val < _; omega⟩

end Refine.GlazeJoined.Steers
