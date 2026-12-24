import Refine.MoulinHelped.Proof.Tags.Base
open Refine.Moulin
/-! # tags.rs: the small calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped (Laws ElemLaws)
open Refine.Helped.Ext (ExtIs Names)
open Rust (extend_spec' index_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {N : Usize} {a : ZMod m} [NeZero N.val]

/-- A copy of a value is the value, in the instance that wiping carries. -/
def Copies (I : field.Scalar F) : Prop := ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x
theorem copies_p : Copies field.Fp.Insts.Moulin_coreFieldScalar := fun _ => rfl
theorem copies_q : Copies field.Fq.Insts.Moulin_coreFieldScalar := fun _ => rfl
theorem push_spec (z : zeroize.DefaultIsZeroes F) (v : alloc.vec.Vec F) (x : F) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec F from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
theorem extend_spec (C : Copies I) (v : alloc.vec.Vec F) (s : Slice F) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice I.zeroizeDefaultIsZeroesInst v s ⦃ r => (show alloc.vec.Vec F from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_bind (extend_spec' _ C v s h) fun _ e => (spec_ok _).2 e
theorem to_vec_spec (hc : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x) (s : Slice F) :
    alloc.slice.Slice.to_vec I.coremarkerCopyInst.cloneInst s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I.coremarkerCopyInst.cloneInst s fun x _ => hc x)
  rw [e]; exact (spec_ok _).2 rfl

variable (hw : Usize.max = 2 ^ 64 - 1) {held : Slice F} {n : ℕ} {x : ℕ → ZMod m}
  (hh : Holds L held.val (2 * n + 3 * N.val) x) (hn : n ≤ 2 ^ 20) (hN : N.val ≤ 32)
include hw hh hn hN

theorem key_part_spec : tags.key_part held N ⦃ r => r.val = n ⦄ := by
  unfold tags.key_part
  have := hh.length
  step as ⟨i1, e1⟩
  have : held.len.val = held.val.length := by simp
  step as ⟨i2, e2⟩; step as ⟨r, er⟩
  omega
/-- v_0, and then the elements of the key's part. -/
theorem elements_spec (C : Copies I) : tags.elements I held N ⦃ r =>
    Holds L (show alloc.vec.Vec F from r).val (n + N.val) fun i => if i < N.val then x (n + i) else x (i - N.val) ⦄ := by
  unfold tags.elements
  have l := hh.length
  refine spec_bind (key_part_spec hw hh hn hN) fun k ek => ?_
  step as ⟨i, ei⟩
  step as ⟨s, es, _⟩
  refine spec_bind (to_vec_spec L.clone s) fun v ev => ?_
  erw [secret_new, bind_tc_ok]
  step as ⟨s1, es1, _⟩
  have a1 : Holds L s.val N.val fun i => x (n + i) := by
    rw [es, List.slice, ei, ek, show n + N.val - n = N.val by omega]; exact (hh.drop n (by omega)).take _ (by omega)
  have a2 : Holds L s1.val n x := by
    rw [es1]; simp only [List.slice, List.drop_zero, Nat.sub_zero, ek]; exact hh.take n (by omega)
  refine spec_mono (extend_spec C v s1 (by rw [ev, a1.length, a2.length]; omega)) fun r er => ?_
  rw [er, ev, Nat.add_comm]
  refine Holds.append (a1.congr fun i hi => by rw [if_pos hi]) (a2.congr fun i _ => ?_)
  rw [if_neg (by omega), show N.val + i - N.val = i by omega]
/-- tk. -/
theorem tag_key_spec : tags.tag_key N I held ⦃ e => ExtIs L a e (tkOf a n x) ⦄ := by
  unfold tags.tag_key
  have l := hh.length
  refine spec_bind (key_part_spec hw hh hn hN) fun k ek => ?_
  step as ⟨s, es, _⟩
  refine spec_mono (ext_elt (a := a) (n := 2 * n + 3 * N.val - n) (x := fun i => x (n + i)) (by rw [es, ek]; exact hh.drop n (by omega)) 1#usize (by rw [show (1#usize : Usize).val = 1 from rfl]; omega)) fun e he => ?_
  rw [show (1#usize : Usize).val = 1 from rfl, Nat.mul_one] at he
  convert he using 1
  exact elt_congr fun c _ => by rw [Nat.add_assoc]
/-- The tags, element by element. -/
theorem tags_spec : tags.tags I held N ⦃ r => Holds L (show alloc.vec.Vec F from r).val ((n / N.val + 1) * N.val)
    fun k => x (n + 2 * N.val + (n / N.val + 1) * (k % N.val) + k / N.val) ⦄ := by
  unfold tags.tags tags.tags_loop
  have l := hh.length
  have hNp := NeZero.pos N.val
  refine spec_bind (key_part_spec hw hh hn hN) fun k ek => ?_
  step as ⟨i1, e1⟩; step as ⟨first, ef⟩
  refine spec_bind (key_part_spec hw hh hn hN) fun k' ek' => ?_
  step as ⟨i3, e3⟩
  have : i3.val ≤ n := by rw [e3, ek']; exact Nat.div_le_self _ _
  step as ⟨count, ec⟩
  erw [secret_new, bind_tc_ok]
  have hc : count.val = n / N.val + 1 := by rw [ec, e3, ek']
  have hb : (n / N.val + 1) * N.val ≤ n + N.val := by have := Nat.div_mul_le_self n N.val; nlinarith
  have hm : N.val * count.val ≤ Usize.max := by rw [hc, hw, Nat.mul_comm]; omega
  step as ⟨i4, e4⟩
  refine index_loop _ (fun p (out : alloc.vec.Vec F) => Holds L out.val p fun k => x (n + 2 * N.val + (n / N.val + 1) * (k % N.val) + k / N.val))
    _ _ _ _ (by simp) (holds_nil _) ?_ ?_
  · intro p it it' out hp e J
    rw [e4] at hp
    replace hb : ¬ n + N.val < (n / N.val + 1) * N.val := by omega
    clear hm
    simp only [tags.tags_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    have a2 := Nat.mod_lt p.val hNp
    have hi : i.val < N.val := by rw [ei]; exact a2
    have d1 : n / N.val ≤ n := Nat.div_le_self _ _
    have d2 : (n / N.val + 1) * i.val ≤ (n + 1) * 32 := Nat.mul_le_mul (by omega) (by omega)
    have d3 : N.val * count.val ≤ n + N.val := by rw [hc, Nat.mul_comm]; omega
    refine spec_bind (Usize.mul_spec (x := count) (y := i) (by rw [hc, hw]; omega)) fun i1' e1' => ?_
    refine spec_bind (Usize.add_spec (x := first) (y := i1') (by rw [ef, e1, ek, e1', hc, hw]; omega)) fun i2 e2 => ?_
    step as ⟨i3', e3'⟩
    have hk : i2.val + i3'.val < 2 * n + 3 * N.val := by
      have a1 : p.val / N.val < n / N.val + 1 := (Nat.div_lt_iff_lt_mul hNp).2 (by rw [hc, Nat.mul_comm] at hp; nlinarith)
      have a3 : (n / N.val + 1) * (p.val % N.val) ≤ (n / N.val + 1) * (N.val - 1) := Nat.mul_le_mul_left _ (by omega)
      have a4 : (n / N.val + 1) * (N.val - 1) + (n / N.val + 1) ≤ n + N.val := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hNp]; omega
      rw [e2, ef, e1, ek, e1', ei, hc, e3']; omega
    refine spec_bind (Usize.add_spec (x := i2) (y := i3') (by have := Nat.div_le_self p.val N.val; rw [hw]; omega)) fun i4' e4' => ?_
    step as ⟨t, et⟩
    refine spec_bind (push_spec _ out t (by rw [J.length]; omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo]
    refine J.push ?_
    obtain ⟨g1, g2⟩ := hh.get (i := i4'.val) (by omega)
    refine ⟨et ▸ g1, by rw [et, g2, e4', e2, ef, e1, ek, e1', ei, e3', hc]⟩
  · intro it it' out e J
    simp only [tags.tags_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [e4, hc, Nat.mul_comm] at J
end Refine.Helped.Tags
