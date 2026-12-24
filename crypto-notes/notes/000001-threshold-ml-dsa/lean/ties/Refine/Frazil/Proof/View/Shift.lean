import Refine.Frazil.Proof.View.Times
import Refine.Mldsa.Proof.Scalar
/-! # The shift y⁺ -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
open View
set_option linter.unusedSectionVars false

namespace View
theorem halves_succ (t : Tape) (n : ℕ) : halves t (n + 1) = halves t n ++ [(t n).val % 16, (t n).val / 16].filter (· < 9) := by
  simp only [halves, List.range_succ, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
/-- The words hold 4 minus each number, modulo q. -/
def Less (l : List U32) (h : List ℕ) : Prop := nats l = h.map fun x : ℕ => ((4 : Common.Fq) - x).val
theorem push_less (out : alloc.vec.Vec U32) (x : U32) {h} (ho : Less out.val h) (hx : x.val < 9) (hl : out.val.length < 2000) :
    (do let y ← mldsa.ring.sub 4#u32 x; alloc.vec.Vec.push out y) ⦃ r => Less r.val (h ++ [x.val]) ⦄ := by
  have := usize_big
  refine spec_bind (Refine.Mldsa.sub_spec 4#u32 x (by decide) (hx.trans (by decide))) fun y ⟨h1, h2⟩ => ?_
  step as ⟨r, hr⟩
  unfold Less at *
  rw [hr, nats_append, ho, List.map_append]
  refine congrArg _ (congrArg (· :: []) ?_)
  exact ((congrArg ZMod.val h2).symm.trans (ZMod.val_natCast_of_lt h1)).symm
end View

variable [X : Ext]
theorem shift_loop_spec (t : Tape) (h : ∃ n, 1280 ≤ (halves t n).length) (st : mldsa.keccak.Stream) (hs : Gives st t 0) (out : alloc.vec.Vec U32)
    (ho : out.val = []) : view.shift_loop st out ⦃ r => Less r.val (halves t (Nat.find h)) ⦄ := by
  unfold view.shift_loop
  refine ghost_loop _ (fun m x => ∃ n, n + m = Nat.find h ∧ Gives x.1 t n ∧ Less x.2.val (halves t n)) _ ?_ (Nat.find h) _
    ⟨0, by simp, hs, by simp [Less, ho, halves, nats]⟩
  rintro m ⟨s, o⟩ ⟨n, e, hs, ho⟩
  dsimp only at hs ho
  have lo : o.val.length = (halves t n).length := by simpa using congrArg List.length ho
  simp only [view.shift_loop.body, first_part, bind_tc_ok]
  split <;> rename_i c
  · have c : o.val.length < 1280 := by scalar_tac
    have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by
      have := Nat.find_spec h
      rw [← e, z, Nat.add_zero] at this; omega
    refine spec_bind (Refine.Mldsa.byte_spec s hs) ?_
    rintro ⟨b, s'⟩ ⟨hb, hs'⟩
    have eb : b.val = (t n).val := congrArg Fin.val hb
    have lt := (t n).isLt
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    have lowb : (b &&& 15#u8).val = b.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have wide : (UScalar.cast .U32 b).val = b.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have low : (UScalar.cast .U32 b &&& 15#u32).val = b.val % 16 := by rw [UScalar.val_and, wide]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have first : (if b &&& 15#u8 < 9#u8 then (do let y ← mldsa.ring.sub 4#u32 (UScalar.cast .U32 b &&& 15#u32); alloc.vec.Vec.push o y) else ok o)
        ⦃ r => Less r.val (halves t n ++ [(t n).val % 16].filter (· < 9)) ⦄ := by
      split <;> rename_i d
      · have d : b.val % 16 < 9 := by rw [← lowb]; exact d
        refine spec_mono (push_less o _ ho (by omega) (by omega)) fun r hr => ?_
        rwa [List.filter_cons_of_pos (by simpa [← eb] using d), ← eb, ← low]
      · have d : ¬ b.val % 16 < 9 := by rw [← lowb]; exact d
        rw [List.filter_cons_of_neg (by simpa [← eb] using d)]
        simpa using ho
    refine spec_bind first fun o1 h1 => ?_
    have l1 : o1.val.length ≤ 1281 := by
      have := congrArg List.length h1
      have := List.length_filter_le (· < 9) [(t n).val % 16]
      simp only [nats_length, List.length_map, List.length_append, List.length_singleton] at *
      omega
    have split : halves t (n + 1) = halves t n ++ [(t n).val % 16].filter (· < 9) ++ [(t n).val / 16].filter (· < 9) := by
      rw [halves_succ, List.append_assoc, ← List.filter_append]; rfl
    step as ⟨hi, ehi⟩
    have ehi : hi.val = b.val / 16 := by rw [ehi, Nat.shiftRight_eq_div_pow]
    split <;> rename_i d
    · have d : b.val / 16 < 9 := by rw [← ehi]; exact d
      step as ⟨u, eu⟩
      have eu : u.val = b.val / 16 := by rw [eu, wide, Nat.shiftRight_eq_div_pow]
      have := push_less o1 u h1 (by omega) (by omega)
      rw [← bind_assoc_eq]
      refine spec_bind this fun o2 h2 => (spec_ok _).2 (.inl ⟨_, m - 1, rfl, by omega, n + 1, by omega, hs', ?_⟩)
      rwa [split, List.filter_cons_of_pos (a := (t n).val / 16) (by simpa [← eb] using d), ← eb, ← eu, eb]
    · have d : ¬ b.val / 16 < 9 := by rw [← ehi]; exact d
      refine (spec_ok _).2 (.inl ⟨_, m - 1, rfl, by omega, n + 1, by omega, hs', ?_⟩)
      rw [split, List.filter_cons_of_neg (a := (t n).val / 16) (by simpa [← eb] using d)]
      simpa using h1
  · have c : 1280 ≤ o.val.length := by scalar_tac
    have := Nat.find_min' h (m := n) (by omega)
    obtain rfl : n = Nat.find h := by omega
    exact (spec_ok _).2 (.inr ⟨_, rfl, ho⟩)
theorem shift_spec (κ : Slice U8) (d₁ : Digest) (i : Usize) (y : Vec 5 ℤ) (h : shiftOf (bytes κ.val) (bytes d₁.val) i.val = some y) :
    view.shift κ d₁ i ⦃ r => Below Common.q r.val (Common.modq y) ⦄ := by
  unfold shiftOf at h
  dsimp only at h
  split at h
  swap; · cases h
  rename_i e
  obtain rfl := Option.some.inj h
  simp only [view.shift, lift, bind_tc_ok, first_part]
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun st hs => ?_
  rw [show joined _ = bytes κ.val ++ bytes d₁.val ++ le 1 i.val by rw [← low_byte]; simp [joined, Rust.parts]] at hs
  step as ⟨n, _⟩
  refine spec_bind (shift_loop_spec _ e st hs _ rfl) fun o ho => ?_
  step as ⟨r, hr⟩
  have l := Nat.find_spec e
  have lo := congrArg List.length ho
  rw [nats_length, List.length_map] at lo
  refine below_get.2 ⟨by rw [hr]; simp; omega, fun k => ?_⟩
  have hk := k.isLt
  have := List.getElem_of_eq ho (i := k.val) (by simp; omega)
  rw [hr, getElem!_pos _ _ (by simp; omega), List.getElem_take, Common.modq, getElem!_pos _ _ (by omega)]
  simp only [nats, List.getElem_map] at this
  rw [this]; push_cast; rfl

end Refine.Frazil.Proof
