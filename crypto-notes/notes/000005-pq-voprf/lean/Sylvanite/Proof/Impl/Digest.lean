import Sylvanite.Gen.Wire
import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.Lemmas.Code.Keccak
import Meta.Num
/-! Reading and comparing digests in wire.rs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
open Keccak

theorem add_lit {a b : Usize} (c : Usize) (h : a.val + b.val = c.val) : (a + b : Result Usize) = .ok c := by
  obtain ⟨y, e, hy⟩ := WP.spec_imp_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [e]; congr; scalar_tac

theorem sub_lit {a b : Usize} (c : Usize) (h : a.val = b.val + c.val) : (a - b : Result Usize) = .ok c := by
  obtain ⟨y, e, hy⟩ := WP.spec_imp_exists (Usize.sub_spec (x := a) (y := b) (by scalar_tac))
  rw [e]; congr; scalar_tac

theorem mul_lit {a b : Usize} (c : Usize) (h : a.val * b.val = c.val) : (a * b : Result Usize) = .ok c := by
  obtain ⟨y, e, hy⟩ := WP.spec_imp_exists (Usize.mul_spec (x := a) (y := b) (by scalar_tac))
  rw [e]; congr; scalar_tac

theorem hw_bind {β} (f : Usize → Result β) : (Result.ok params.HW >>= f) = f num(digestWords)#usize := by
  rw [bind_tc_ok]; unfold params.HW; rfl

theorem spec_hw {β} {f : Usize → Result β} {Q} (h : f num(digestWords)#usize ⦃ Q ⦄) : (Result.ok params.HW >>= f) ⦃ Q ⦄ :=
  hw_bind f ▸ h

theorem digest_at_get (w : Slice U64) (hl : num(digestWords) ≤ w.length) :
    wire.digest_at w ⦃ d => d.val = w.val.take num(digestWords) ⦄ := by
  unfold wire.digest_at params.HW
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s, hs, hn⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ (Array.repeat num(digestWords)#usize 0#u64).to_slice s (by simp; scalar_tac) as ⟨t, ht⟩
  rw [Array.from_slice_val _ _ (by scalar_tac), ht, hs]
  simp [List.slice]

theorem top_bit (x : BitVec 64) : (x ||| (0#64 - x)) >>> 63 = 0#64 ↔ x = 0#64 := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat] at h1
  have a := Nat.left_le_or (n := x.toNat) (m := (2 ^ 64 - x.toNat + 0 % 2 ^ 64) % 2 ^ 64)
  have b := Nat.right_le_or (n := x.toNat) (m := (2 ^ 64 - x.toNat + 0 % 2 ^ 64) % 2 ^ 64)
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem differ_loop_spec (a b : Array U64 num(digestWords)#usize) :
    wire.differ_loop a b 0#u64 0#usize ⦃ x => x.bv = 0#64 ↔ digestV a = digestV b ⦄ := by
  unfold wire.differ_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => num(digestWords) - p.2.val)
    (fun p => p.2.val ≤ num(digestWords) ∧ (p.1.bv = 0#64 ↔ ∀ k < p.2.val, (a.val[k]!).bv = (b.val[k]!).bv))
  · rintro ⟨x, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold wire.differ_loop.body params.HW
    split
    · have hi : i.val < num(digestWords) := by scalar_tac
      rw [index_ok _ _ (by simpa), bind_tc_ok, index_ok _ _ (by simpa), bind_tc_ok]
      step as ⟨y, _, hy⟩
      step as ⟨z, _, hz⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      simp only [hz, hy, hj, Nat.forall_lt_succ_right, ← h2]
      exact BitVec.or_eq_zero_iff.trans (and_congr_right fun _ => BitVec.xor_eq_zero_iff)
    · have : i.val = num(digestWords) := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this, funext_iff]
      exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  · simp

theorem differ_spec (a b : Array U64 num(digestWords)#usize) :
    wire.differ a b ⦃ r => r.val ≤ 1 ∧ (r = 0#u64 ↔ digestV a = digestV b) ⦄ := by
  unfold wire.differ
  step with differ_loop_spec as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step as ⟨j, _, hj⟩
  step as ⟨r, hr, hr'⟩
  refine ⟨?_, ?_⟩
  · have := j.hBounds
    rw [hr, Nat.shiftRight_eq_div_pow]; scalar_tac
  · have e1 : U64.bv r = (U64.bv x ||| (0#64 - U64.bv x)) >>> 63 :=
      hr'.trans (congrArg (fun y : BitVec 64 => y >>> (63 : ℕ)) (hj.trans (by rw [hi]; rfl)))
    rw [← hx, ← top_bit, ← e1, UScalar.eq_equiv_bv_eq]; rfl

end Sylvanite.Impl
