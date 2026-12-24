import Refine.MoulinHelped.Core.Proof.Field.Each
import Refine.MoulinHelped.Core.Proof.Hadamard.Rows
open Refine.Moulin Moulin
namespace Refine.Helped.Circ
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Moulin.Proof
variable {f : ℕ → Fp}

theorem centre_spec (held : Slice I64) (block : Slice U64) (hl : held.length = 11264) (h : Fps block.val 11264 f) :
    hadamard.centre held block ⦃ r => ∃ c : ℕ → ℤ, Ints r.val 11264 c ∧ ∀ i < 11264, (c i : Fp) = f i ∧ |c i| ≤ 2 ^ 43 ⦄ := by
  have := h.1
  unfold hadamard.centre hadamard.centre_loop
  step as ⟨o, ho⟩
  refine span_loop _ (fun j s => s.length = 11264 ∧ ∀ i < j, (s.val[i]!.val : Fp) = f i ∧ |s.val[i]!.val| ≤ 2 ^ 43) _ _ _ _ (by simp)
    ⟨hl, by simp⟩ ?_ ?_
  · rintro j it it' x - hj hn ⟨h1, h2⟩
    simp only [hadamard.centre_loop.body, hn, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : Fp1 a (f j.val) := by
      have := h.2 j.val (by omega)
      rwa [getElem!_pos _ _ (by omega), ← ha] at this
    step with centred_spec a _ ea as ⟨c, c1, c2⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun i hi => ?_⟩
    rw [hs, Slice.set_val_eq]
    by_cases q : i = j.val
    · subst q
      rw [List.set_getElem!_eq _ _ _ _ ⟨by scalar_tac, rfl⟩]
      exact ⟨c1, by simp only [P] at c2; omega⟩
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact h2 i (by omega)
  · rintro it it' x hn ⟨h1, h2⟩
    simp only [hadamard.centre_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, fun i => x.val[i]!.val, ⟨h1, fun _ _ => rfl⟩, ho ▸ h2⟩

@[step] theorem lift_spec : hadamard.LIFT ⦃ r => r.val = P * 2 ^ 15 ⦄ := by
  unfold hadamard.LIFT
  step as ⟨p, hp⟩
  step as ⟨q, hq, _⟩
  rw [UScalar.hcast_val_eq, hq, hp]
  simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
theorem reduce_block_spec (block : Slice U64) (held : Slice I64) {c : ℕ → ℤ} (hl : block.length = 11264) (h : Ints held.val 11264 c)
    (hb : ∀ i < 11264, |c i| ≤ 44 * 2 ^ 51) : hadamard.reduce block held ⦃ r => Fps r.val 11264 fun i => (c i : Fp) ⦄ := by
  have := h.1
  unfold hadamard.reduce hadamard.reduce_loop
  step as ⟨o, ho⟩
  refine span_loop _ (fun j s => s.length = 11264 ∧ ∀ i < j, Fp1 s.val[i]! (c i)) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro j it it' x - hj hn ⟨h1, h2⟩
    simp only [hadamard.reduce_loop.body, hn, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = c j.val := ha ▸ h.get (i := j.val) (by omega)
    have hb := abs_le.1 (hb j.val (by omega))
    step as ⟨l, el⟩
    simp only [P] at el
    have es := wadd a l (by rw [abs_lt]; omega)
    rw [lift, bind_tc_ok]
    step with IScalar.hcast_inBounds_spec as ⟨u, hu⟩
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun i hi => ?_⟩
    rw [hs, Slice.set_val_eq]
    by_cases q : i = j.val
    · subst q
      rw [List.set_getElem!_eq _ _ _ _ ⟨by scalar_tac, rfl⟩]
      have : (u.val : Fp) = ((u.val : ℤ) : Fp) := by simp
      have z : ((16476570255361 : ℕ) : Fp) = 0 := ZMod.natCast_self _
      rw [this, hu, es, ea, el] at hy
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, z, zero_mul, add_zero] using hy
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact h2 i (by omega)
  · rintro it it' x hn ⟨h1, h2⟩
    simp only [hadamard.reduce_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1, ho ▸ h2⟩

theorem hd_cast {c : ℕ → ℤ} (e : ∀ i < 11264, (c i : Fp) = f i) {i : ℕ} (hi : i < 11264) :
    (Mixer.hd c i : Fp) = Mapping.mixer.whole f i := by
  simp only [Mixer.hd, Mapping.whole, Mapping.size, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, mul_zero, zero_add, Int.cast_sum,
    Int.cast_mul]
  exact Finset.sum_congr rfl fun h _ => by rw [e h h.isLt]

/-- on_blocks applies the Hadamard matrix to each whole block of 11,264 values. -/
@[step] theorem on_blocks_spec (x : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) :
    hadamard.on_blocks x ⦃ r => Fps r.val n (Mapping.mixer.apply n f) ⦄ := by
  have := h.1
  unfold hadamard.on_blocks hadamard.on_blocks_loop
  simp only [secret_new, bind_tc_ok]
  step as ⟨o, ho⟩
  step as ⟨v, _, hv⟩
  step as ⟨o', ho'⟩
  step as ⟨q, hq⟩
  have hq : q.val = n / Mapping.mixer.size := by rw [hq, ho']; simp [Mapping.size, this]
  refine span_loop _ (fun b s => Fps s.1.val n (upTo .mixer f b) ∧ s.2.val.length = 11264) _ _ _ _ (by simp)
    ⟨upTo_zero _ h, ho ▸ hv⟩ ?_ ?_
  · rintro b it it' ⟨s, held⟩ - hb hn ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [hq] at hb
    have top : 11264 * (b.val + 1) ≤ n := block_le .mixer hb
    have := h1.1
    have hw := upTo_block _ h1 hb
    simp only [hadamard.on_blocks_loop.body, hn, secret_deref, secret_deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e0] at e1
    rw [e3, e2] at e4
    step as ⟨w, w1, w2⟩
    rw [e1, e4] at w1
    step with centre_spec held.slice w h2 (w1 ▸ hw) as ⟨c, k, k1, k2⟩
    simp only [id]
    step with mix_spec k k1 (fun i hi => (k2 i hi).2) as ⟨z, hz⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    rw [e5] at e6
    rw [e8, e7] at e9
    step as ⟨u, back, u1, u2, u3⟩
    have hz' : Ints (alloc.vec.Vec.deref ⟨z⟩).val 11264 (Mixer.hd c) := by simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hz
    step with reduce_block_spec u _ (by scalar_tac) hz' (fun i hi => hd_bound (fun i hi => (k2 i hi).2) hi) as ⟨r, hr⟩
    refine ⟨_, rfl, ?_, hz.1⟩
    rw [u3, Slice.setSlice!_val, e6]
    exact upTo_step .mixer h1 hb (hr.congr fun i hi => hd_cast (fun i hi => (k2 i hi).1) hi)
  · rintro it it' ⟨s, held⟩ hn ⟨h1, -⟩
    simp only [hadamard.on_blocks_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, upTo_all _ (hq ▸ h1)⟩
end Refine.Helped.Circ
