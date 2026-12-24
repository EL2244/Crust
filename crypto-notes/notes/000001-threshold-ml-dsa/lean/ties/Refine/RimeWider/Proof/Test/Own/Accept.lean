import Refine.Rime.Proof.Accept
/-! # The energy and the exponent of Rime's test, for shifts of up to 2^19 and nonces of up to 2^21 -/
namespace Refine.RimeWider.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime Rime.Tie Rime.Tie.Kern

variable {c : Challenge} {N : Pair}
theorem energy_wide (w : arith.Pair) (hs : Sized w) (hw : pair w = (scale c N.1, scale c N.2)) (h : Both (2 ^ 19) (pair w)) :
    accept.energy w ⦃ r => r.val = energy c N ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 51 ⦄ := by
  have e1 : vz 5 w.one.val = scale c N.1 := congrArg Prod.fst hw
  have e2 : vz 6 w.two.val = scale c N.2 := congrArg Prod.snd hw
  unfold accept.energy
  refine spec_bind (dots_vec (n := 5) w.one w.one hs.1 hs.1.ge h.1 h.1 (by norm_num)) fun a ⟨ha, ha'⟩ => ?_
  refine spec_bind (dots_vec (n := 6) w.two w.two hs.2 hs.2.ge h.2 h.2 (by norm_num)) fun b ⟨hb, hb'⟩ => ?_
  have p1 : 0 ≤ a.val := ha ▸ sum_nonneg fun _ _ => mul_self_nonneg _
  have p2 : 0 ≤ b.val := hb ▸ sum_nonneg fun _ _ => mul_self_nonneg _
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun d hd => ?_
  have hd : d.val = 2 * b.val := hd
  refine spec_mono (I64.add_spec (by scalar_tac) (by scalar_tac)) fun r hr => ⟨?_, by omega, by omega⟩
  rw [hr, hd, ha, hb]; simp only [energy, dot, sq, ← e1, ← e2]
theorem exponent_wide (d l : U64) (x w : arith.Pair) (Q : I64) (hs : Sized w) (hs' : Sized x) (hw : pair w = (scale c N.1, scale c N.2))
    (h : Both (2 ^ 19) (pair w)) (hx : Both (2 ^ 21) (pair x)) (hd : d.val ≤ 60) (hl : l.val < 2 ^ 45)
    (hQ : Q.val = energy c N) (hQ' : Q.val.natAbs ≤ 2 ^ 51) : accept.exponent d l x w Q ⦃ r =>
      r.val = 2 * (d.val : ℤ) * cross c N (pair x) + energy c N + l.val ∧ r.val.natAbs < 2 ^ 62 ⦄ := by
  have e1 : vz 5 w.one.val = scale c N.1 := congrArg Prod.fst hw
  have e2 : vz 6 w.two.val = scale c N.2 := congrArg Prod.snd hw
  have hc : ∀ y : U64, y.val < 2 ^ 45 → (UScalar.hcast .I64 y).val = y.val := fun y hy => by
    rw [UScalar.hcast_val_eq]; show Int.bmod _ (2 ^ 64) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
  have c1 := hc d (by omega)
  have c2 := hc l hl
  unfold accept.exponent
  simp only [bind_tc_ok, Std.lift]
  generalize UScalar.hcast .I64 d = d' at c1 ⊢
  generalize UScalar.hcast .I64 l = l' at c2 ⊢
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i1 h1 => ?_
  have h1 : i1.val = 2 * d.val := by rw [h1, c1]; rfl
  refine spec_bind (dots_vec (n := 5) x.one w.one hs'.1 hs.1.ge hx.1 h.1 (by norm_num)) fun a ⟨ha, ha'⟩ => ?_
  refine spec_bind (dots_vec (n := 6) x.two w.two hs'.2 hs.2.ge hx.2 h.2 (by norm_num)) fun b ⟨hb, hb'⟩ => ?_
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i4 h4 => ?_
  have h4 : i4.val = 8 * b.val := h4
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun i5 h5 => ?_
  have hm : (i1.val * i5.val).natAbs ≤ 120 * 2 ^ 54 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i6 h6 => ?_
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun i7 h7 => ?_
  refine spec_mono (I64.add_spec (by scalar_tac) (by scalar_tac)) fun r hr => ⟨?_, by omega⟩
  rw [hr, h7, h6, h5, h4, h1, ha, hb, hQ, c2, cross, ← e1, ← e2]; rfl
end Refine.RimeWider.Own
