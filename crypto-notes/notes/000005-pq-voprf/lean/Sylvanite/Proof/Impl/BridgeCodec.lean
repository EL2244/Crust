import Sylvanite.Spec.Lemmas.Code.BridgeCodec
import Sylvanite.TCB.Lib.IntConv
import Mathlib.Tactic.IntervalCases
/-! Numbers. -/
open Aeneas Aeneas.Std sylvanite_bridge Result

namespace Sylvanite.Impl.Bridge

@[simp] theorem length_le (k n) : (le k n).length = k := by simp [le]

theorem uval_inj {a b : List U8} (h : a.map Lib.uval = b.map Lib.uval) : a = b :=
  List.map_injective_iff.2 (fun x y e => by unfold Lib.uval at e; scalar_tac) h

theorem map_le (k n) : (le k n).map Lib.uval = (List.range k).map fun i => (n : Int) / 256 ^ i % 256 := by
  simp only [le, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  show ((BitVec.ofNat 8 _).toNat : Int) = _
  rw [BitVec.toNat_ofNat]; push_cast; rfl

theorem to64 (x : U64) : (core.num.U64.to_le_bytes x).val = le 8 x.val :=
  uval_inj ((Lib.to_bytes.2.2.2.1 x).1.trans (map_le 8 _).symm)

theorem le_inj {k a b} (ha : a < 256 ^ k) (hb : b < 256 ^ k) (h : le k a = le k b) : a = b := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq] at h
    have h0 : (BitVec.ofNat 8 _).toNat = (BitVec.ofNat 8 _).toNat := congrArg (fun x : U8 => x.bv.toNat) h.1
    simp only [BitVec.toNat_ofNat, pow_zero, Nat.div_one] at h0
    have := ih (a := a / 256) (b := b / 256) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) (by
      simp only [le, Nat.div_div_eq_div_mul, ← pow_succ']; exact h.2)
    omega

theorem le_succ (k n) : le (k + 1) n = ⟨BitVec.ofNat 8 n⟩ :: le k (n / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.div_div_eq_div_mul, ← pow_succ']
  simp

theorem le_of_fold (l : List U8) (n : ℕ)
    (h : (n : Int) = (l.map fun c => (c.bv.toNat : Int)).foldr (fun b r => b + 256 * r) 0) : l = le l.length n := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    have hb : b.bv.toNat < 256 := b.bv.isLt
    rw [List.map_cons, List.foldr_cons] at h
    generalize e : List.foldr _ _ _ = r at h ih
    rw [List.length_cons, le_succ, ← ih (n / 256) (by omega)]
    congr 1
    apply U8.bv_eq_imp_eq
    apply BitVec.eq_of_toNat_eq
    show (U8.bv b).toNat = (BitVec.ofNat 8 n).toNat
    rw [BitVec.toNat_ofNat]; omega

theorem from64 (a : Array U8 8#usize) : a.val = le 8 (core.num.U64.from_le_bytes a).val := by
  have := le_of_fold a.val (core.num.U64.from_le_bytes a).val ((Lib.fromLE _).trans (by rw [List.map_map]; rfl))
  simpa using this

theorem number_spec (b : Str) : codec.number b ⦃ r => ∀ x : U64, r = some x ↔ b.val = le 8 x.val ⦄ := by
  unfold codec.number
  dsimp only
  split
  · simp only [WP.spec_ok]
    intro x
    refine ⟨nofun, fun e => ?_⟩
    have := congrArg List.length e
    simp at this; scalar_tac
  have l : b.val.length = 8 := by scalar_tac
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨x5, h5⟩
  step as ⟨x6, h6⟩
  step as ⟨x7, h7⟩
  simp only [lift, sylvanite_ct.public64, bind_tc_ok, WP.spec_ok]
  generalize ha : Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] _ = a
  have hv : a.val = b.val := by
    rw [← ha]
    apply List.ext_getElem (by simp [l])
    intro i c _
    have : i < 8 := by simpa using c
    interval_cases i <;> simp [*]
  have hf := from64 a
  generalize core.num.U64.from_le_bytes a = w at hf
  intro x
  rw [← hv, hf]
  refine ⟨fun e => by cases e; rfl, fun e => ?_⟩
  have := le_inj (k := 8) (by scalar_tac) (by scalar_tac) e
  congr 1; scalar_tac

theorem bytes_spec (x : U64) : codec.bytes x ⦃ b => b.val = le 8 x.val ⦄ := by
  unfold codec.bytes
  simp only [lift, bind_tc_ok]
  exact WP.spec_mono (to_vec_spec _) fun v e => by rw [e, ← to64]; simp

theorem codec_ok : Codec := ⟨number_spec, bytes_spec⟩

end Sylvanite.Impl.Bridge
