import Refine.SeedEngine.Proof.Roots.Base
/-! # Powers side by side -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

/-- v holds f of each residue of x. -/
def Each (f : Fq → Fq) (x v : List U32) : Prop := v.length = x.length ∧ ∀ j < x.length, IsQ v[j]! (f (res x[j]!))

theorem squares_spec {f : Fq → Fq} (x : Slice U32) (v : alloc.vec.Vec U32) (h : Each f x.val v.val) :
    roots.powers_loop0_loop0 ⟨0#usize, x.len⟩ v ⦃ r => Each (fun y => f y * f y) x.val r.val ⦄ := by
  unfold roots.powers_loop0_loop0
  refine spec_mono (rewrite_loop _ (fun j u => IsQ u (f (res x.val[j]!) * f (res x.val[j]!))) _ v (by simpa using h.1) ?_ ?_)
    fun r hr => by simpa [Each] using hr
  · intro i it it' w hi e hl hw
    have hi' : i.val < w.val.length := by omega
    have a := h.2 i.val (by simpa using hi)
    rw [← hw] at a
    simp only [roots.powers_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget w i hi', vmut w i hi']
    exact spec_bind (mulq a a) fun u hu => (spec_ok ..).2 ⟨u, hu, rfl⟩
  · intro it it' w e
    simp only [roots.powers_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem times_spec {f : Fq → Fq} (x : Slice U32) (hx : Red x.val) (v : alloc.vec.Vec U32) (h : Each f x.val v.val) :
    roots.powers_loop0_loop1 ⟨0#usize, x.len⟩ x v ⦃ r => Each (fun y => f y * y) x.val r.val ⦄ := by
  unfold roots.powers_loop0_loop1
  refine spec_mono (rewrite_loop _ (fun j u => IsQ u (f (res x.val[j]!) * res x.val[j]!)) _ v (by simpa using h.1) ?_ ?_)
    fun r hr => by simpa [Each] using hr
  · intro i it it' w hi e hl hw
    have hi' : i.val < w.val.length := by omega
    have hx' : i.val < x.val.length := by simpa using hi
    have a := h.2 i.val hx'
    rw [← hw] at a
    simp only [roots.powers_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget w i hi', vmut w i hi', sget x i hx']
    exact spec_bind (mulq a (red_get hx hx')) fun u hu => (spec_ok ..).2 ⟨u, hu, rfl⟩
  · intro it it' w e
    simp only [roots.powers_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem Each.congr {f g : Fq → Fq} {x v : List U32} (h : Each f x v) (e : ∀ y, f y = g y) : Each g x v := funext e ▸ h

/-- The exponent e has n bits. -/
theorem powers_spec (x : Slice U32) (hx : Red x.val) (e : U32) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 32)
    (hz : (core.num.U32.leading_zeros e).val = 32 - n) (top : e.val / 2 ^ (n - 1) = 1) :
    roots.powers x e ⦃ r => Each (· ^ e.val) x.val r.val ⦄ := by
  unfold roots.powers
  refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 x fun _ _ => rfl) fun v hv => ?_
  have hv : v.val = x.val := by rw [hv]; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  have hm : m.val = n := by omega
  unfold roots.powers_loop0
  refine span_loop steps32 _ (fun k w => Each (· ^ (e.val / 2 ^ (n - k))) x.val w.val) _ _ _ _ ?_ ?_ ?_
  · show Each (· ^ (e.val / 2 ^ (n - 1))) x.val v.val
    rw [top, hv]
    exact ⟨rfl, fun j hj => by simpa using red_get hx hj⟩
  · intro i it it' w h1 h2 eq h
    simp only [roots.powers_loop0.body, eq, lift, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have eb : b.val = n - (i.val + 1) := by omega
    have half : e.val / 2 ^ (n - i.val) = e.val / 2 ^ (n - (i.val + 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    have bit : (c &&& 1#u32).val = e.val / 2 ^ (n - (i.val + 1)) % 2 := by
      rw [UScalar.val_and, hc, eb, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    refine spec_bind (squares_spec x w h) fun w1 h1 => ?_
    split
    · rename_i t
      have t : (c &&& 1#u32).val = 1 := (eq_val ..).1 t
      refine spec_bind (times_spec x hx w1 h1) fun w2 h2 => (spec_ok ..).2 (.inl ⟨w2, rfl, h2.congr fun y => ?_⟩)
      rw [← pow_add, ← pow_succ]; congr 1; omega
    · rename_i t
      have t : ¬ (c &&& 1#u32).val = 1 := fun u => t ((eq_val ..).2 u)
      refine (spec_ok ..).2 (.inl ⟨w1, rfl, h1.congr fun y => ?_⟩)
      rw [← pow_add]; congr 1; omega
  · intro it it' w eq h
    simp only [roots.powers_loop0.body, eq, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨w, rfl, ?_⟩
    rwa [show n - max (1#u32).val m.val = 0 by show n - max 1 m.val = 0; omega, pow_zero, Nat.div_one] at h

end Refine.SeedEngine.Proof.Roots
