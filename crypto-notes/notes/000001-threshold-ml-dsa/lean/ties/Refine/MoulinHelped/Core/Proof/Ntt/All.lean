import Refine.MoulinHelped.Core.Proof.Field.Each
import Refine.MoulinHelped.Core.Proof.Ntt.Permute
open Refine.Moulin.Slots Moulin
namespace Refine.Helped.Circ
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Moulin.Proof

theorem powers_spec (C : Usize) (x y : U64) (a b : Fp) (hc : 1 ≤ C.val) (hx : Fp1 x a) (hy : Fp1 y b) :
    ntt.powers C x y ⦃ r => Fps r.val C.val fun i => b * a ^ i ⦄ := by
  unfold ntt.powers ntt.powers_loop
  refine span_loop _ (fun k (s : Std.Array U64 C) => Fps s.val C.val fun j => if j < k then b * a ^ j else b) _ _ _ _
    (by simpa using hc) ⟨by simp, fun i hi => ?_⟩ ?_ ?_
  · have e : (Array.repeat C y).val[i]! = y := by simp [hi]
    rw [e]
    by_cases c : i = 0 <;> simp [c, hy]
  · intro i it it' s h1 hi e hs
    have h1 : 1 ≤ i.val := h1
    have len := hs.1
    unfold ntt.powers_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    have fu : Fp1 u (b * a ^ j.val) := by
      have := hs.get (i := j.val) (by omega)
      rwa [← hu, if_pos (by omega)] at this
    step with mul_spec _ _ _ _ fu hx as ⟨w, hw⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', Array.set_val_eq]
    refine (hs.set i.val hw).congr fun k _ => ?_
    by_cases c : k = i.val
    · rw [if_pos c, if_pos (by omega), c, show i.val = j.val + 1 by omega, pow_succ, mul_assoc]
    · rw [if_neg c]; simp only [show k < i.val + 1 ↔ k < i.val by omega]
  · intro it it' s e hs
    unfold ntt.powers_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos hj⟩

theorem roots_spec : ntt.roots ⦃ r => Fps r.twist.val 256 (psi ^ ·) ∧ Fps r.untwist.val 256 (fun i => (256 : Fp)⁻¹ * psi⁻¹ ^ i) ∧
    Fps r.omega.val 128 ((psi * psi) ^ ·) ∧ Fps r.omega_inverse.val 128 ((psi * psi)⁻¹ ^ ·) ⦄ := by
  unfold ntt.roots
  have e1 : (UScalar.hcast .I64 ntt.PSI).val = 11602859195429 := by unfold ntt.PSI; rfl
  have e2 : (UScalar.hcast .I64 ntt.N).val = 256 := by
    have := n_val
    rw [UScalar.hcast_val_eq, this]; rfl
  simp only [lift, bind_tc_ok]
  step with from_i64_spec as ⟨p, hp⟩
  rw [e1, psi_val] at hp
  step with mul_spec _ _ _ _ hp hp as ⟨o, ho⟩
  step with powers_spec 256#usize _ _ _ _ (by simp) hp one_fp as ⟨a, ha⟩
  step with inv_spec _ _ hp as ⟨q, hq⟩
  step with from_i64_spec as ⟨n, hn⟩
  rw [e2] at hn
  step with inv_spec _ _ hn as ⟨m, hm⟩
  step with powers_spec 256#usize _ _ _ _ (by simp) hq hm as ⟨a1, ha1⟩
  step with powers_spec 128#usize _ _ _ _ (by simp) ho one_fp as ⟨a2, ha2⟩
  step with inv_spec _ _ ho as ⟨v, hv⟩
  step with powers_spec 128#usize _ _ _ _ (by simp) hv one_fp as ⟨a3, ha3⟩
  exact ⟨ha.congr fun _ _ => one_mul _, ha1.congr fun _ _ => by rw [Int.cast_ofNat], ha2.congr fun _ _ => one_mul _,
    ha3.congr fun _ _ => one_mul _⟩

/-- forward gives the slots of a polynomial mod P. -/
@[step] theorem forward_spec (a : Slice U64) (f : ℕ → Fp) (h : Fps a.val 256 f) :
    ntt.forward a ⦃ r => Fps r.val 256 fun k => ntt (fun i : Fin 256 => f i) (.ofNat 256 k) ⦄ := by
  unfold ntt.forward
  have e : a.len = ntt.N := UScalar.eq_of_val_eq (by rw [n_val, ← h.1]; simp)
  simp only [e, massert, if_true, bind_tc_ok]
  step with roots_spec as ⟨r, h1, h2, h3, h4⟩
  step with scale_spec _ _ _ _ h h1 as ⟨b, hb⟩
  step with cyclic_spec _ _ _ _ omega_half hb h3 as ⟨c, hc⟩
  exact hc.congr fun k hk => by rw [ntt_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
/-- inverse gives the coefficients from the slots. -/
@[step] theorem inverse_spec (a : Slice U64) (f : ℕ → Fp) (h : Fps a.val 256 f) :
    ntt.inverse a ⦃ r => Fps r.val 256 fun i => intt (fun k : Fin 256 => f k) (.ofNat 256 i) ⦄ := by
  unfold ntt.inverse
  have e : a.len = ntt.N := UScalar.eq_of_val_eq (by rw [n_val, ← h.1]; simp)
  simp only [e, massert, if_true, bind_tc_ok]
  step with roots_spec as ⟨r, h1, h2, h3, h4⟩
  step with cyclic_spec _ _ _ _ omega_inv_half h h4 as ⟨b, hb⟩
  step with scale_spec _ _ _ _ hb h2 as ⟨c, hc⟩
  exact hc.congr fun k hk => by rw [intt_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
/-- forward_each transforms each whole polynomial of a vector. -/
@[step] theorem forward_each_spec (x : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) :
    ntt.forward_each x ⦃ r => Fps r.val n (Mapping.slots.apply n f) ⦄ := by
  unfold ntt.forward_each ntt.forward_each_loop
  have nv := n_val
  step as ⟨c, hc⟩
  have hc : c.val = n / Mapping.slots.size := by rw [hc, nv, ← h.1]; rfl
  have hn : n ≤ Usize.max := by have := h.1; scalar_tac
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val n (upTo .slots f k)) _ _ _ _ (by simp) (upTo_zero _ h) ?_ ?_
  · intro b it it' s _ hb e hs
    have hb : b.val < n / Mapping.slots.size := hc ▸ hb
    have le : 256 * (b.val + 1) ≤ n := block_le _ hb
    have len := hs.1
    unfold ntt.forward_each_loop.body
    simp only [e, bind_tc_ok]
    have m1 : ntt.N.val * b.val = 256 * b.val := by rw [nv]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have m2 : ntt.N.val * i2.val = 256 * (b.val + 1) := by rw [nv, h2]
    step as ⟨i4, h4⟩
    rw [m1] at h1
    rw [m2] at h4
    step as ⟨u, back, hu, _, hback⟩
    have fu : Fps u.val 256 fun i => f (256 * b.val + i) := by rw [hu, h1, h4]; exact upTo_block .slots hs hb
    step with forward_spec _ _ fu as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.setSlice!_val, h1]
    refine upTo_step .slots hs hb (hr.congr fun k hk => ?_)
    simp only [Mapping.whole, Mapping.size, MoulinHelped.slot, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, mul_zero, zero_add]
  · intro it it' s e hs
    unfold ntt.forward_each_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, upTo_all _ (hc ▸ hs)⟩
/-- inverse_each does the same with the inverse. -/
@[step] theorem inverse_each_spec (x : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) :
    ntt.inverse_each x ⦃ r => Fps r.val n (Mapping.coefficients.apply n f) ⦄ := by
  unfold ntt.inverse_each ntt.inverse_each_loop
  have nv := n_val
  step as ⟨c, hc⟩
  have hc : c.val = n / Mapping.coefficients.size := by rw [hc, nv, ← h.1]; rfl
  have hn : n ≤ Usize.max := by have := h.1; scalar_tac
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val n (upTo .coefficients f k)) _ _ _ _ (by simp) (upTo_zero _ h) ?_ ?_
  · intro b it it' s _ hb e hs
    have hb : b.val < n / Mapping.coefficients.size := hc ▸ hb
    have le : 256 * (b.val + 1) ≤ n := block_le _ hb
    have len := hs.1
    unfold ntt.inverse_each_loop.body
    simp only [e, bind_tc_ok]
    have m1 : ntt.N.val * b.val = 256 * b.val := by rw [nv]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have m2 : ntt.N.val * i2.val = 256 * (b.val + 1) := by rw [nv, h2]
    step as ⟨i4, h4⟩
    rw [m1] at h1
    rw [m2] at h4
    step as ⟨u, back, hu, _, hback⟩
    have fu : Fps u.val 256 fun i => f (256 * b.val + i) := by rw [hu, h1, h4]; exact upTo_block .coefficients hs hb
    step with inverse_spec _ _ fu as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.setSlice!_val, h1]
    refine upTo_step .coefficients hs hb (hr.congr fun k hk => ?_)
    simp only [Mapping.whole, Mapping.size, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, mul_zero, zero_add]
  · intro it it' s e hs
    unfold ntt.inverse_each_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, upTo_all _ (hc ▸ hs)⟩
end Refine.Helped.Circ
