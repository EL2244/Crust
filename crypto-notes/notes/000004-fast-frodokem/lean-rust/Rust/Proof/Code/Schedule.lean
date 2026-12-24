import Rust.Proof.Code.Lifts
import Rust.Proof.Math.Sbox
import Rust.Proof.Math.Table

/-! The functions of frodo::schedule meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

theorem UScalar.eq_imp_bv {ty} {x y : UScalar ty} (h : x.bv = y.bv) : x = y := by cases x; cases y; simp_all

theorem four_bytes (a b c d : BitVec 8) :
    let w := a.setWidth 64 ||| b.setWidth 64 <<< 8 ||| c.setWidth 64 <<< 16 ||| d.setWidth 64 <<< 24
    (w &&& 255#64).setWidth 8 = a ∧ (w >>> 8 &&& 255#64).setWidth 8 = b ∧ (w >>> 16 &&& 255#64).setWidth 8 = c ∧
      (w >>> 24 &&& 255#64).setWidth 8 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;> interval_cases i <;> simp

@[step] theorem frodo.schedule.fenced_spec (a : Std.U8) (b : Std.U8) (c : Std.U8) (d : Std.U8)  :
    fastfrodo.frodo.schedule.fenced a b c d ⦃ r =>
      r = (a, b, c, d) ⦄ := by
  unfold fastfrodo.frodo.schedule.fenced
  step*
  obtain ⟨e0, e1, e2, e3⟩ := four_bytes a.bv b.bv c.bv d.bv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_imp_bv <;> simp_all

theorem sbox_entries : ∀ i < 256, (by8 fastfrodo.frodo.schedule.SBOX.val)[i]! = sboxAt i := by
  have : by8 fastfrodo.frodo.schedule.SBOX.val = (List.range 256).map sboxAt := by
    unfold fastfrodo.frodo.schedule.SBOX; decide +kernel
  intro i hi; simp [this, hi]

@[step] theorem frodo.schedule.sub_public_byte_spec (b : Std.U8)  :
    fastfrodo.frodo.schedule.sub_public_byte b ⦃ r =>
      r.bv = sbox b.bv ⦄ := by
  unfold fastfrodo.frodo.schedule.sub_public_byte
  step*
  rw [sbox_eq, ← sbox_entries b.bv.toNat b.bv.isLt, r_post]
  simp [by8, i_post, List.getElem?_eq_getElem (show b.val < fastfrodo.frodo.schedule.SBOX.val.length by scalar_tac)]

attribute [local step] array_index8 array_update8 and_U8 or_U8 xor_U8 and_U32 or_U32 xor_U32 and_U64 or_U64 xor_U64

@[step] theorem frodo.schedule.loop0_spec (key : Aeneas.Std.Array Std.U8 16#usize) (s : Aeneas.Std.Array Std.U8 176#usize) (i : Std.Usize)
    (h1 : i.val ≤ 16) (h2 : ∀ j : Int, 0 ≤ j ∧ j < i.val → Seq.index (by8 s.val) j = Seq.index (by8 key.val) j) :
    fastfrodo.frodo.schedule.expand_public_key_loop0 key s i ⦃ t =>
      ∀ j : Int, 0 ≤ j ∧ j < 16 → Seq.index (by8 t.val) j = Seq.index (by8 key.val) j ⦄ := by
  unfold fastfrodo.frodo.schedule.expand_public_key_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 16 - i.val)
    (inv := fun (s, i) => i.val ≤ 16 ∧
      ∀ j : Int, 0 ≤ j ∧ j < i.val → Seq.index (by8 s.val) j = Seq.index (by8 key.val) j) _ _ _ _ ⟨h1, h2⟩
  rintro ⟨s, i⟩ ⟨h1, h2⟩
  unfold fastfrodo.frodo.schedule.expand_public_key_loop0.body
  step*
  have := len_array8 s
  grind

@[step] theorem frodo.schedule.loop10_spec (key : Seq u8) (s : Aeneas.Std.Array Std.U8 176#usize) (at_ k : Std.Usize)
    (h0 : 16 ≤ at_.val ∧ at_.val ≤ 160 ∧ at_.val % 16 = 0) (h1 : 4 ≤ k.val ∧ k.val ≤ 16)
    (h2 : ∀ j : Int, 0 ≤ j ∧ j < at_.val + k.val → Seq.index (by8 s.val) j = word_byte key j) :
    fastfrodo.frodo.schedule.expand_public_key_loop1_loop0 s at_ k ⦃ t =>
      ∀ j : Int, 0 ≤ j ∧ j < at_.val + 16 → Seq.index (by8 t.val) j = word_byte key j ⦄ := by
  unfold fastfrodo.frodo.schedule.expand_public_key_loop1_loop0
  apply loop.spec_decr_nat (measure := fun (_, k) => 16 - k.val)
    (inv := fun (s, k) => (4 ≤ k.val ∧ k.val ≤ 16) ∧
      ∀ j : Int, 0 ≤ j ∧ j < at_.val + k.val → Seq.index (by8 s.val) j = word_byte key j) _ _ _ _ ⟨h1, h2⟩
  rintro ⟨s, k⟩ ⟨h1, h2⟩
  unfold fastfrodo.frodo.schedule.expand_public_key_loop1_loop0.body
  step*
  · have hk : k.val < 16 := by scalar_tac
    have e := lemma_next_byte key (at_.val + k.val) (by omega) (by omega)
    have := len_array8 s
    have := h2 i1.val (by omega)
    have := h2 i3.val (by omega)
    grind

theorem first_word (key s t : Seq u8) (a : Nat) (rc : u8) (h0 : 16 ≤ a ∧ a ≤ 176 ∧ a % 16 = 0) (ha : a < 176)
    (hl : Seq.len s = 176) (h1 : rc = x_pow (a / 16 - 1)) (h2 : ∀ j : Int, 0 ≤ j ∧ j < a → Seq.index s j = word_byte key j)
    (U : t = Seq.update (Seq.update (Seq.update (Seq.update s a (Seq.index s (a - 16) ^^^ (sbox (Seq.index s (a - 3)) ^^^ rc)))
      (a + 1) (Seq.index s (a - 15) ^^^ sbox (Seq.index s (a - 2)))) (a + 2) (Seq.index s (a - 14) ^^^ sbox (Seq.index s (a - 1))))
      (a + 3) (Seq.index s (a - 13) ^^^ sbox (Seq.index s (a - 4)))) :
    ∀ j : Int, 0 ≤ j ∧ j < a + (4#usize).val → Seq.index t j = word_byte key j := by
  have e : 16 * ((a / 16 : Nat) : Int) = a := by omega
  have := lemma_first_word key (a / 16 : Nat) s t rc (by omega) hl (by simp [U, Seq.len_update, hl])
    (by rw [h1]; congr 1; have := asNat_cast (((a / 16 : Nat) : Int) - 1) (by omega); omega)
  rw [e] at this
  exact this h2 (by grind) (by grind) (by grind) (by grind) (by grind)

@[step] theorem frodo.schedule.loop1_spec (key : Seq u8) (s : Aeneas.Std.Array Std.U8 176#usize) (rc : Std.U8) (at_ : Std.Usize)
    (h0 : 16 ≤ at_.val ∧ at_.val ≤ 176 ∧ at_.val % 16 = 0) (h1 : rc.bv = x_pow (at_.val / 16 - 1))
    (h2 : ∀ j : Int, 0 ≤ j ∧ j < at_.val → Seq.index (by8 s.val) j = word_byte key j) :
    fastfrodo.frodo.schedule.expand_public_key_loop1 s rc at_ ⦃ t =>
      ∀ j : Int, 0 ≤ j ∧ j < 176 → Seq.index (by8 t.val) j = word_byte key j ⦄ := by
  unfold fastfrodo.frodo.schedule.expand_public_key_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, a) => 176 - a.val)
    (inv := fun (s, rc, a) => (16 ≤ a.val ∧ a.val ≤ 176 ∧ a.val % 16 = 0) ∧ rc.bv = x_pow (a.val / 16 - 1) ∧
      ∀ j : Int, 0 ≤ j ∧ j < a.val → Seq.index (by8 s.val) j = word_byte key j) _ _ _ _ ⟨h0, h1, h2⟩
  rintro ⟨s, rc, at_⟩ ⟨h0, h1, h2⟩
  unfold fastfrodo.frodo.schedule.expand_public_key_loop1.body fastfrodo.frodo.schedule.SCHEDULE_LEN
  step*
  case key => exact key
  · have ha : at_.val < 176 := by scalar_tac
    have hl : Seq.len (by8 s.val) = 176 := len_array8 s
    simp only [Prod.mk.injEq] at a_post
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_post
    have U : by8 a1.val = Seq.update (Seq.update (Seq.update (Seq.update (by8 s.val) at_.val i12.bv) (at_.val + 1) i17.bv)
        (at_.val + 2) i22.bv) (at_.val + 3) i27.bv := by
      rw [a1_post, schedule3_post, schedule2_post, schedule1_post, i16_post, i21_post, i26_post]; push_cast; rfl
    have e14 : i14.bv = Seq.index (by8 s.val) (at_.val - 15) := by
      rw [i14_post, schedule1_post, Seq.index_update_ne _ _ (by omega)]; congr 1; omega
    have e19 : i19.bv = Seq.index (by8 s.val) (at_.val - 14) := by
      rw [i19_post, schedule2_post, schedule1_post, Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega)]
      congr 1; omega
    have e24 : i24.bv = Seq.index (by8 s.val) (at_.val - 13) := by
      rw [i24_post, schedule3_post, schedule2_post, schedule1_post, Seq.index_update_ne _ _ (by omega),
        Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega)]
      congr 1; omega
    have e9 : i9.bv = Seq.index (by8 s.val) (at_.val - 16) := by rw [i9_post]; congr 1; omega
    have ea : a.bv = Seq.index (by8 s.val) (at_.val - 3) := by rw [i1_post]; congr 1; omega
    have eb : b.bv = Seq.index (by8 s.val) (at_.val - 2) := by rw [i3_post]; congr 1; omega
    have ec : c.bv = Seq.index (by8 s.val) (at_.val - 1) := by rw [i5_post]; congr 1; omega
    have ed : d.bv = Seq.index (by8 s.val) (at_.val - 4) := by rw [i7_post]; congr 1; omega
    have f0 : i12.bv = i9.bv ^^^ (sbox a.bv ^^^ rc.bv) := by erw [i12_post1, i11_post1, i10_post]
    have f1 : i17.bv = i14.bv ^^^ sbox b.bv := by erw [i17_post1, i15_post]
    have f2 : i22.bv = i19.bv ^^^ sbox c.bv := by erw [i22_post1, i20_post]
    have f3 : i27.bv = i24.bv ^^^ sbox d.bv := by erw [i27_post1, i25_post]
    exact first_word key _ _ at_.val rc.bv h0 ha hl h1 h2 (by rw [U, f0, f1, f2, f3, e14, e19, e24, e9, ea, eb, ec, ed])
  · have ha : at_.val < 176 := by scalar_tac
    have e : x_pow (at_.val / 16) = xtimes rc.bv := by
      rw [x_pow, if_neg (by omega), h1]; congr 2
      have := asNat_cast (((at_.val / 16 : Nat) : Int) - 1) (by omega); omega
    step; step; split <;> step*
    all_goals
      refine ⟨by omega, by omega, by omega, ?_, fun j a b => schedule4_post j a (by omega), by omega⟩
      rw [show at1.val / 16 - 1 = at_.val / 16 by omega, e, xtimes]
      have z : (rc.bv &&& 0x80#8 = 0#8) ↔ i29 = 0#u8 :=
        ⟨fun h => UScalar.eq_imp_bv (i29_post1.trans h), fun h => i29_post1.symm.trans (congrArg U8.bv h)⟩
      rw [rc1_post1, show U8.bv i28 = rc.bv <<< 1 from i28_post1]
      first | (rw [if_pos (z.2 ‹_›)]; rfl) | (rw [if_neg (mt z.1 ‹_›)]; rfl)

@[step] theorem frodo.schedule.expand_public_key_spec (key : Aeneas.Std.Array Std.U8 16#usize) (schedule : Aeneas.Std.Array Std.U8 176#usize)  :
    fastfrodo.frodo.schedule.expand_public_key key schedule ⦃ schedule' =>
      (by8 schedule'.val) = schedule_128 (by8 key.val) ⦄ := by
  unfold fastfrodo.frodo.schedule.expand_public_key
  step*
  case key => exact by8 key.val
  · simp [x_pow]
  · intro j hj; rw [lemma_key_byte _ j (by simp) (by scalar_tac)]; exact schedule1_post j hj.1 (by scalar_tac)
  · exact lemma_schedule _ _ (by simp) fun j h => schedule'_post j h.1 h.2

end FrodoAsm.Verus.Kem
