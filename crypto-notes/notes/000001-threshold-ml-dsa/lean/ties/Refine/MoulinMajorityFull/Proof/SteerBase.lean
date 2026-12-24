import Refine.MoulinMajorityFull.Proof.FipsOut
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.SteerLoops
import Refine.MoulinMajorityFull.Proof.SteerScore
import Rust.MoulinMajorityFull.Funs.Pick
/-! # The constants of pick.rs, its functions on one value, and loops that fill a vector -/
open Common
open moulin_majority_full.pick
namespace Refine.MoulinMajorityFull.Steer
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games moulin_majority_full

@[simp] theorem N_val : pick.N.val = 256 := by unfold pick.N; rfl
theorem ok_of {ty : UScalarTy} {m : Result (UScalar ty)} {v : UScalar ty} (h : m ⦃ r => r.val = v.val ⦄) : m = ok v := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq hr]
theorem LEN_K_eq : fips.LEN_K = ok 1536#usize := ok_of (by unfold fips.LEN_K fips.K fips.N; step*)
theorem LEN_L_eq : fips.LEN_L = ok 1280#usize := ok_of (by unfold fips.LEN_L fips.L fips.N; step*)
theorem SHIFTS_eq : OFFSETS = ok 8192#usize := ok_of (by
  unfold OFFSETS
  rcases System.Platform.numBits_eq with h | h <;> step* <;> simp [*, Usize.size, Usize.numBits])
theorem ROWS_eq : ROWS = ok 6#usize := ok_of (by unfold ROWS pick.N; rw [LEN_K_eq]; step*)
theorem MASK_eq : MASK = ok 16383#u16 := ok_of (by
  unfold MASK; step*)
theorem BUCKET_eq : BUCKET = ok 1024#u16 := by unfold BUCKET; rfl
theorem HALF_eq : HALF = ok 512#u16 := ok_of (by unfold HALF; rw [BUCKET_eq]; step*)

theorem and_mask (a n : ℕ) : a &&& (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n
theorem size16 : UScalar.size .U16 = 2 ^ 16 := by simp [U16.size, U16.numBits]
theorem size32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem phase_spec {w : U32} {x : Fq} (h : w.val = x.val) : lift.phase w ⦃ r => r.val = (ph x).val ⦄ :=
  (Fips.ok_of h).2 ▸ MoulinMajorityFull.phase_spec w (Fips.ok_of h).1
theorem start_spec (e : Usize) (h : e.val < 512) : pick.start e ⦃ r => r.val = start e.val ⦄ := by
  unfold pick.start start
  have := N_val
  split <;> step*
theorem cost_spec (p : U16) {shift : I32} (hs : shift.val = -390) : pick.cost p shift ⦃ r => r.val = cost p.val ⦄ := by
  unfold pick.cost
  simp only [HALF_eq, BUCKET_eq, bind_tc_ok, Std.lift]
  step as ⟨m, hm⟩
  have e : (core.num.U16.wrapping_add p 512#u16 &&& m).val = (p.val + 512) % 2 ^ 16 % 1024 := by
    rw [UScalar.val_and, core.num.U16.wrapping_add_val_eq, hm, size16]
    exact and_mask _ 10
  have lt : (p.val + 512) % 2 ^ 16 % 1024 < 1024 := Nat.mod_lt _ (by decide)
  unfold cost
  generalize core.num.U16.wrapping_add p 512#u16 &&& m = off at *
  simp only [← e] at lt ⊢
  have sub (a b : U16) (h : b.val ≤ a.val) : (core.num.U16.wrapping_sub a b).val = a.val - b.val := by
    have : a.val < 65536 := by scalar_tac
    rw [core.num.U16.wrapping_sub_val_eq, size16]; omega
  have last (far : U16) (f : ℕ) (hf : far.val = f) (le : f ≤ 512) : (do
      let past ← if core.num.I32.wrapping_add shift (UScalar.hcast .I32 far) < 0#i32 then ok 0#u32
        else ok (IScalar.hcast .U32 (core.num.I32.wrapping_add shift (UScalar.hcast .I32 far)))
      ok (core.num.U32.wrapping_mul past past)) ⦃ r =>
        r.val = (if f < 390 then 0 else f - 390) * (if f < 390 then 0 else f - 390) ⦄ := by
    subst hf
    have e1 : (UScalar.hcast .I32 far).val = far.val := by
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I32 far (by scalar_tac)
    have e2 : (core.num.I32.wrapping_add shift (UScalar.hcast .I32 far)).val = far.val - 390 := by
      rw [core.num.I32.wrapping_add_val_eq, hs, e1]
      exact (Int.bmod_eq_of_le (by omega) (by omega)).trans (by omega)
    generalize core.num.I32.wrapping_add shift (UScalar.hcast .I32 far) = past at *
    split <;> rename_i c <;> simp only [IScalar.lt_equiv, show (0#i32).val = 0 from rfl] at c <;> simp only [bind_tc_ok, spec_ok]
    · rw [if_pos (by omega)]; rfl
    · have e3 : (IScalar.hcast .U32 past).val = far.val - 390 := by
        rw [IScalar.hcast_val_eq, e2]; simp only [UScalarTy.numBits]; omega
      have : (far.val - 390) * (far.val - 390) ≤ 122 * 122 := Nat.mul_self_le_mul_self (by omega)
      rw [if_neg (by omega), core.num.U32.wrapping_mul_val_eq, e3, size32]
      omega
  split <;> rename_i c <;> simp only [UScalar.lt_equiv, show (512#u16).val = 512 from rfl] at c <;> simp only [bind_tc_ok]
  · rw [if_pos c]; exact last _ _ (sub _ _ c.le) (by omega)
  · rw [if_neg c]; exact last _ _ (sub _ _ (not_lt.1 c)) (by omega)
theorem bucket_spec (p : U16) : bucket p ⦃ r => r.val = (p.val + 512) % 2 ^ 14 / 1024 ⦄ := by
  unfold bucket
  simp only [HALF_eq, MASK_eq, BUCKET_eq, Std.lift, bind_tc_ok]
  step as ⟨y, hy⟩
  rw [UScalar.val_and, core.num.U16.wrapping_add_val_eq, size16, show (16383#u16).val = 2 ^ 14 - 1 from rfl, and_mask] at hy
  rw [UScalar.cast_val_eq, hy, show (512#u16).val = 512 from rfl]
  simp only [UScalarTy.numBits]
  omega

variable {T : Type} [Inhabited T]
/-- The list has n items, and item k meets P k. -/
def Filled (P : ℕ → T → Prop) (n : ℕ) (l : List T) : Prop := l.length = n ∧ ∀ k < n, P k l[k]!
theorem filled_nil (P : ℕ → T → Prop) : Filled P 0 [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Filled.push {P : ℕ → T → Prop} {n : ℕ} {l : List T} {x : T} (h : Filled P n l) (hx : P n x) :
    Filled P (n + 1) (l ++ [x]) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [push_get, h.1]; split
  · subst k; exact hx
  · exact h.2 k (by omega)
theorem push_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (n : Usize) (b : ℕ) (P : ℕ → T → Prop) (v : alloc.vec.Vec T) (h0 : Filled P b v.val)
    (hs : ∀ (i : Usize) it it' s, i.val < n.val → (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (some i, it') → s.val.length = b + i.val →
      body (it, s) ⦃ r => ∃ x s', r = .cont (it', s') ∧ s'.val = s.val ++ [x] ∧ P (b + i.val) x ⦄)
    (hd : ∀ it s, (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (none, it) → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Filled P (b + n.val) r.val ⦄ := by
  refine span_all _ n.val (fun i (s : alloc.vec.Vec T) => Filled P (b + i) s.val) _ _ _ rfl (by simp) h0 ?_ ?_
  · intro i it it' s hi e h
    refine spec_mono (hs i it it' s hi e h.1) ?_
    rintro _ ⟨x, s', rfl, e', hx⟩
    exact ⟨s', rfl, e' ▸ h.push hx⟩
  · intro it s e h
    rw [hd it s e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem update_loop {N : Usize} (body : Span × Array T N → Result (ControlFlow (Span × Array T N) (Array T N)))
    (n : Usize) (hn : n.val = N.val) (Q P : ℕ → T → Prop) (o : Array T N) (h0 : ∀ k < N.val, Q k o.val[k]!)
    (hs : ∀ (i : Usize) it it' s, i.val < N.val → (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (some i, it') → Q i.val s.val[i.val]! →
      body (it, s) ⦃ r => ∃ x, r = .cont (it', s.set i x) ∧ P i.val x ⦄)
    (hd : ∀ it s, (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (none, it) → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, n⟩, o) ⦃ r => ∀ k < N.val, P k r.val[k]! ⦄ := by
  refine span_all _ N.val (fun i (s : Array T N) => ∀ k < N.val, if k < i then P k s.val[k]! else Q k s.val[k]!) _ _ _ hn
    (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' s hi e h
    refine spec_mono (hs i it it' s hi e (by simpa using h i hi)) ?_
    rintro _ ⟨x, rfl, hx⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have := h k hk
    rw [Array.set_val_eq, set_get _ _ _ _ (by simpa using hi)]
    by_cases c : k = i.val
    · subst c; simpa using hx
    · rw [if_neg c]; split_ifs at this ⊢ <;> first | exact this | omega
  · intro it s e h
    rw [hd it s e]; exact (spec_ok _).2 ⟨_, rfl, fun k hk => by simpa [hk] using h k hk⟩
omit [Inhabited T] in
theorem deref_val (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem vec_get (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec a i (by simpa using h)) fun x hx => by
    rw [hx, getElem!_pos a.val i.val h]
end Refine.MoulinMajorityFull.Steer
