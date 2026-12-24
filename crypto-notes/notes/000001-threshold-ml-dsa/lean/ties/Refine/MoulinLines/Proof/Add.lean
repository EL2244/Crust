import Refine.MoulinLines.Proof.Hash
/-! # One level added to the sums of parallel lines -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-- The n words of l are at most B and hold the values s. -/
def Capped (l : List U64) (n B : ℕ) (s : ℕ → Fp) : Prop := l.length = n ∧ ∀ c < n, l[c]!.val ≤ B ∧ (l[c]!.val : Fp) = s c

/-- Under a mask made from a bit, the word is the value or P less the value. -/
theorem signed_val {v p b : U64} {a : Fp} {β : Bool} (hv : Fp1 v a) (hp : p.val = P) (hb : b.val = β.toNat) {w : U64}
    (hw : w = v ^^^ (core.num.U64.wrapping_sub 0#u64 b &&& (v ^^^ core.num.U64.wrapping_sub p v))) :
    w.val ≤ P ∧ (w.val : Fp) = sign (!β) * a := by
  obtain ⟨hv, rfl⟩ := hv
  have hv : v.val < P := hv
  have m : Scalar.Mask (UScalar.wrapping_sub 0#u64 b) (β = true) := Scalar.mask_of_neg rfl (by rw [hb]; cases β <;> rfl)
  have d : (UScalar.wrapping_sub p v).val = P - v.val := by
    rw [UScalar.wrapping_sub_val_eq, hp, Scalar.size_eq]
    show (P + (2 ^ 64 - v.val)) % 2 ^ 64 = _
    unfold P at *; omega
  have e : w = if β = true then UScalar.wrapping_sub p v else v :=
    hw.trans ((Scalar.ueq (congrArg (v.bv ^^^ ·) (BitVec.and_comm _ _))).trans (m.swap_left v _))
  cases β
  · rw [e, if_neg (by simp)]; exact ⟨hv.le, by simp [sign]⟩
  · rw [e, if_pos rfl, d]; exact ⟨Nat.sub_le .., by simp [sign, Nat.cast_sub hv.le]⟩

theorem grown_val {x u w : U64} {B : ℕ} (hx : x.val ≤ B) (hu : u.val ≤ 12) (hw : w.val ≤ P) (hB : B + 12 * P < 2 ^ 64) :
    (core.num.U64.wrapping_add x (core.num.U64.wrapping_mul u w)).val = x.val + u.val * w.val ∧ u.val * w.val ≤ 12 * P := by
  have := Nat.mul_le_mul hu hw
  refine ⟨?_, this⟩
  show (UScalar.wrapping_add x (UScalar.wrapping_mul u w)).val = _
  rw [UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, Scalar.size_eq]
  show (x.val + u.val * w.val % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (a := u.val * w.val) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem add_level (s points weights : Slice U64) (shift : Usize) (bits : Slice U8) (kinds : Slice Usize) {q B : ℕ}
    {f g w : ℕ → Fp} {κ : ℕ → ℕ} (hs : Capped s.val q B g) (hB : B + 12 * P < 2 ^ 64) (hp : Fps points.val q f)
    (hq : q < 256) (hshift : shift.val < q) (hbits : bits.length = (q + 7) / 8) (hk : nats kinds.val = (List.range q).map κ)
    (hκ : ∀ c, κ c ≤ 3) (hw : Capped weights.val 4 12 w) :
    sums.add s points shift bits kinds weights ⦃ r => Capped r.val q (B + 12 * P) fun c =>
      g c + w (κ c) * (sign (!bitOf (bytes bits.val) c) * f ((c + shift.val) % q)) ⦄ := by
  have lq : (Slice.len points).val = q := hp.1
  have lp := hp.1
  have lw := hw.1
  have lk : kinds.val.length = q := by simpa using congrArg List.length hk
  unfold sums.add sums.add_loop
  refine Circ.span_loop _ (fun k (r : Slice U64) => r.val.length = q ∧ ∀ c < q,
    r.val[c]!.val ≤ (if c < k then B + 12 * P else B) ∧ (r.val[c]!.val : Fp) =
      if c < k then g c + w (κ c) * (sign (!bitOf (bytes bits.val) c) * f ((c + shift.val) % q)) else g c)
    _ _ _ _ (by simp) ⟨hs.1, fun c hc => by simpa using hs.2 c hc⟩ ?_ ?_
  · intro c it it' r _ hc e hr
    rw [lq] at hc
    have len := hr.1
    unfold sums.add_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨z, hz⟩
    have hz1 : (if z < Slice.len points then ok z else z - Slice.len points) ⦃ t => t.val = (c.val + shift.val) % q ⦄ := by
      split
      · rw [spec_ok, hz, Nat.mod_eq_of_lt (by scalar_tac)]
      · step as ⟨t, ht⟩
        rw [ht, Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)]; scalar_tac
    step with hz1 as ⟨z1, hz1⟩
    have lt : z1.val < q := hz1 ▸ Nat.mod_lt _ (by omega)
    step as ⟨v, hv⟩
    have fv : Fp1 v (f ((c.val + shift.val) % q)) := hz1 ▸ hv ▸ hp.get _
    simp only [moulin_core.field.Fp.value, bind_tc_ok]
    step with bit_spec bits 0#usize c (by scalar_tac) as ⟨b, hb⟩
    simp only [lift, bind_tc_ok]
    step with Circ.p_spec as ⟨p, hp'⟩
    obtain ⟨s1, s2⟩ := signed_val fv hp' hb rfl
    step as ⟨x, hx⟩
    step as ⟨k, hk'⟩
    have ek : k.val = κ c.val := by
      simpa [nats, hk'] using List.getElem_of_eq hk (i := c.val) (by simpa [lk] using hc)
    have k3 := hκ c.val
    step as ⟨u, hu⟩
    obtain ⟨u1, u2⟩ := hw.2 k.val (by omega)
    obtain ⟨x1, x2⟩ := hr.2 c.val hc
    rw [getElem!_pos _ _ (by omega), ← hu] at u1 u2
    rw [getElem!_pos _ _ (by omega), ← hx, if_neg (lt_irrefl _)] at x1 x2
    obtain ⟨t1, t2⟩ := grown_val x1 u1 s1 hB
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', len], fun j hj => ?_⟩
    rw [hr', Slice.set_val_eq, getElem!_pos _ j (by simpa [len] using hj), List.getElem_set]
    by_cases d : c.val = j
    · subst d
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _), t1]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, x2, u2, s2, ek, mul_zero, zero_add]
    · rw [if_neg d, ← getElem!_pos _ j (by omega)]
      simpa only [show j < c.val + 1 ↔ j < c.val by omega] using hr.2 j hj
  · intro it it' r e hr
    unfold sums.add_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hr.1, fun c hc => by simpa [lp, hc] using hr.2 c hc⟩
end Refine.MoulinLines
