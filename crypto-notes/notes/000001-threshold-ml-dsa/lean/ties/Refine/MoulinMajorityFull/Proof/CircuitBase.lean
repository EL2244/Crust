import Refine.MoulinMajorityFull.Proof.FieldFp
open Moulin
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof

def Fp1 (x : U64) (a : Fp) : Prop := x.val < P ∧ (x.val : Fp) = a
def Fps (l : List U64) (n : ℕ) (f : ℕ → Fp) : Prop := l.length = n ∧ ∀ i < n, Fp1 l[i]! (f i)
theorem Fps.congr {l n f g} (h : Fps l n f) (e : ∀ i < n, f i = g i) : Fps l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Fp1.val {x a} (h : Fp1 x a) : x.val = a.val := by rw [← h.2, ZMod.val_cast_of_lt h.1]
theorem Fp1.inj {x y a b} (h : Fp1 x a) (h' : Fp1 y b) : x = y ↔ a = b :=
  ⟨fun e => by subst e; exact h.2.symm.trans h'.2, fun e => by subst e; exact UScalar.eq_of_val_eq (h.val.trans h'.val.symm)⟩

namespace Circ
abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
theorem span_exit {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ :=
  span_exit body I post a b s hab h0 (fun i it it' s h1 h2 h3 h4 => spec_mono (hs i it it' s h1 h2 h3 h4) fun _ => .inl) hd

theorem zero_fp : Fp1 field.Fp.ZERO 0 := by unfold field.Fp.ZERO; exact ⟨by decide, by simp⟩
theorem one_fp : Fp1 field.Fp.ONE 1 := by unfold field.Fp.ONE; exact ⟨by decide, by simp⟩
@[step] theorem p_spec : field.P ⦃ r => r.val = P ⦄ := by
  unfold field.P field.Q; step*
@[step] theorem add_spec (x y : U64) (a b : Fp) (hx : Fp1 x a) (hy : Fp1 y b) :
    field.Fp.Insts.CoreOpsArithAddFpFp.add x y ⦃ r => Fp1 r (a + b) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; obtain ⟨hy, rfl⟩ := hy; exact fp_add_spec x y hx hy
@[step] theorem sub_spec (x y : U64) (a b : Fp) (hx : Fp1 x a) (hy : Fp1 y b) :
    field.Fp.Insts.CoreOpsArithSubFpFp.sub x y ⦃ r => Fp1 r (a - b) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; obtain ⟨hy, rfl⟩ := hy; exact fp_sub_spec x y hx hy
@[step] theorem mul_spec (x y : U64) (a b : Fp) (hx : Fp1 x a) (hy : Fp1 y b) :
    field.Fp.Insts.CoreOpsArithMulFpFp.mul x y ⦃ r => Fp1 r (a * b) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; obtain ⟨hy, rfl⟩ := hy; exact fp_mul_spec x y hx hy
@[step] theorem inv_spec (x : U64) (a : Fp) (hx : Fp1 x a) : field.Fp.inv x ⦃ r => Fp1 r a⁻¹ ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; exact fp_inv_spec x hx
@[step] theorem from_i64_spec (x : I64) : field.Fp.from_i64 x ⦃ r => Fp1 r (x.val : Fp) ⦄ := fp_from_i64_spec x
@[step] theorem reduce_spec (x : U64) : field.Fp.reduce x ⦃ r => Fp1 r (x.val : Fp) ⦄ := fp_reduce_spec x
@[step] theorem centred_spec (x : U64) (a : Fp) (hx : Fp1 x a) :
    field.Fp.centred x ⦃ r => (r.val : Fp) = a ∧ 2 * |r.val| < P ⦄ := by
  obtain ⟨hx, rfl⟩ := hx
  refine spec_mono (fp_centred_spec x hx) fun r e => ?_
  have : (fpOf x).valMinAbs.natAbs ≤ 16476570255361 / 2 := ZMod.natAbs_valMinAbs_le (fpOf x)
  rw [e, Int.abs_eq_natAbs]
  exact ⟨ZMod.coe_valMinAbs _, by unfold P; omega⟩
end Circ
end Refine.MoulinMajorityFull
