import Refine.GlazeLevers.Proof.Ring.Same
/-! # top and carried -/
set_option maxRecDepth 20000
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring
open _root_.Moulin (Fp P)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big wrap wrap_eq big_word big_add big_sub shl_spec shr_spec mul_u64_spec sign_spec)

theorem below {w e : ℕ} (hw : w < 2 ^ 185) (he : e = w / 2 ^ 132) :
    w / 5444517870735015415413993718908291373057 = if w < 5444517870735015415413993718908291373057 * (e + 1) then e else e + 1 := by
  split_ifs <;> omega
theorem top_holds [A : Arith.Laws] (x : zq.Zq) (v : ZQ) (bits : U32) (h : IsZ x v) (hb : bits.val ≤ 52) :
    glaze_lasting_levers.ring.top x bits ⦃ r => r.val = top v bits.val ⦄ := by
  have q : Q = 5444517870735015415413993718908291373057 := by decide +kernel
  have modulus : zq.Q ⦃ r => big r = 5444517870735015415413993718908291373057 ⦄ := spec_mono A.modulus fun r hr => hr.trans (congrArg Nat.cast q)
  unfold glaze_lasting_levers.ring.top top
  step with A.value h as ⟨y, hy⟩
  have lt : v.val < 5444517870735015415413993718908291373057 := (ZMod.val_lt _).trans_eq q
  generalize v.val = Y at *
  have p1 : 2 ^ bits.val ≤ 2 ^ 52 := Nat.pow_le_pow_right (by omega) hb
  have p2 : 2 ^ bits.val * Y ≤ 2 ^ 52 * 2 ^ 132 := Nat.mul_le_mul p1 (by omega)
  rw [q]
  generalize hS : 2 ^ bits.val * Y = S at *
  step with shl_spec (a := y) bits (by omega) as ⟨w, hw⟩
  rw [hy, show (Y : ℤ) * 2 ^ bits.val = S by rw [← hS]; push_cast; ring, wrap_eq (by rw [abs_lt]; omega)] at hw
  step with shr_spec (a := w) 132#u32 (by decide) as ⟨t, ht⟩
  step as ⟨e, he⟩
  have ev : e.val = S / 2 ^ 132 := by
    have := big_word t
    rw [getElem!_pos _ 0 (by simp), ← he, ht, hw] at this
    omega
  have qv := below (by omega) ev
  have el : e.val < 2 ^ 54 := by omega
  simp only [lift, bind_tc_ok]
  have av : (core.num.U64.wrapping_add e 1#u64).val = e.val + 1 := by
    rw [core.num.U64.wrapping_add_val_eq, Moulin.size64]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with modulus as ⟨m', hm'⟩
  step with mul_u64_spec (a := m') (core.num.U64.wrapping_add e 1#u64) as ⟨u, hu⟩
  rw [hm', av, wrap_eq (by rw [abs_lt]; omega)] at hu
  step with big_sub (a := w) (b := u) as ⟨r, hr⟩
  rw [hw, hu, wrap_eq (by rw [abs_lt]; omega)] at hr
  have neg : big r < 0 ↔ S < 5444517870735015415413993718908291373057 * (e.val + 1) := by rw [hr, sub_neg]; exact_mod_cast Iff.rfl
  clear hr hu hw ht ev hm' p2
  step with sign_spec (a := r) as ⟨g, hg⟩
  simp only [core.hint.black_box, bind_tc_ok, spec_ok]
  rw [qv, core.num.U64.wrapping_add_val_eq, av, Moulin.size64]
  split_ifs with c
  · rw [hg.1 (neg.2 c)]; clear neg c qv; omega
  · rw [hg.2 (mt neg.1 c)]; clear neg c qv; omega

theorem carried_holds (s : Slice U64) (hn : 256 ∣ s.length) : glaze_lasting_levers.ring.carried s ⦃ r => Holding r.val (carried (nats s.val)) ⦄ := by
  unfold glaze_lasting_levers.ring.carried glaze_lasting_levers.ring.carried_loop
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  generalize hF : (fun a : ℕ => (Q : Fp) * a) = F
  refine spec_bind (range_loop _ s.val.length (fun j (o : alloc.vec.Vec U64) => Fps o.val j fun m => F (s.val[m]!).val)
    (fun o => Fps o.val s.val.length fun m => F (s.val[m]!).val) _ _ (by simp) (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp at hi⟩ ?_ ?_) fun o ho => ?_
  · rintro i it it' o hi e ho
    have := ho.1; have := s.property
    unfold glaze_lasting_levers.ring.carried_loop.body glaze_lasting_levers.ring.MINUS_Q
    simp only [e, bind_tc_ok, moulin_core.field.Fp.residue]
    step as ⟨a, ha⟩
    step with fp_reduce_spec a as ⟨z, hz1, hz2⟩
    step with Circ.mul_spec z 7137273400308#u64 _ (-(Q : Fp)) ⟨hz1, hz2⟩ ⟨by decide, by decide +kernel⟩ as ⟨y, hy⟩
    refine spec_bind (fp_neg_spec y hy.1) fun w hw' => ?_
    have hw : Fp1 w (-((a.val : Fp) * -(Q : Fp))) := ⟨hw'.1, hw'.2.trans (congrArg Neg.neg hy.2)⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', ho.1], fun m hm => ?_⟩
    rw [ho']
    by_cases c : m < i.val
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact ho.2 m c
    · obtain rfl : m = i.val := by omega
      dsimp only
      rw [List.getElem!_append_right _ _ _ (by omega), ho.1, Nat.sub_self, getElem!_pos s.val i.val hi, ← ha, ← hF]
      rw [mul_neg, neg_neg, mul_comm] at hw; exact hw
  · rintro it o e ho
    unfold glaze_lasting_levers.ring.carried_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, ho⟩
  · have : Holding o.slice.val ((nats s.val).map F) := by
      have := holding_of ho
      rwa [show (fun m : ℕ => F (s.val[m]!).val) = (fun a : U64 => F a.val) ∘ (s.val[·]!) from rfl, ← List.map_map, list_eq,
        show (fun a : U64 => F a.val) = F ∘ (·.val) from rfl, ← List.map_map] at this
    step with slots_each this (by simpa [nats] using hn) as ⟨r, hr⟩
    rw [carried, hF]; exact hr
end Refine.GlazeLevers.Ring
