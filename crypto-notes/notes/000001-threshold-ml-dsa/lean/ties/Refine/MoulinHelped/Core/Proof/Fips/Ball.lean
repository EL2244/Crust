import Refine.MoulinCore.Proof.Fips.BallMath
import Refine.MoulinHelped.Core.Proof.Fips.Chal
import Refine.MoulinHelped.Core.Proof.Stream.Hash
open Common Refine.Moulin.Fips
/-! # SampleInBall (Algorithm 29) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core Function
variable {t : Xof}

theorem first_get {l : List U8} {n : ℕ} (h : Rust.bytes l = Xof.first t n) {i : ℕ} (hi : i < n) : ∃ h' : i < l.length, byte l[i] = t i :=
  have hl := length_of_first h
  ⟨hl ▸ hi, by simpa [Rust.bytes, Xof.first, hl, hi] using congrArg (·[i]?) h⟩
theorem ints_set {m : ℕ} {l : List I64} {f : ℕ → ℤ} (h : IntsAre l fun k : Fin m => f k) (i : ℕ) (x : I64) :
    IntsAre (l.set i x) fun k : Fin m => update f i x.val k := by
  refine ints_eq (by rw [List.length_set, h.length]) fun k hk => ?_
  have hm : k < m := by rwa [List.length_set, h.length] at hk
  obtain ⟨_, e⟩ := map_get h hm
  rw [wide_lt _ hm, List.getElem_set, update_apply]
  exact (apply_ite IScalar.val ..).trans (if_congr eq_comm rfl e)
theorem first_turn : fips.N - fips.TAU ⦃ i => i.val = 207 ⦄ := by
  have cs := consts
  step as ⟨i, ei⟩
  simpa using ei

variable [X : moulin_core.Ext]
omit X in
theorem parts_one (s : Slice U8) : (parts (Array.make 1#usize [s]).to_slice.val).flatten = Rust.bytes s.val := by simp [parts]
omit X in
theorem parts_two (s u : Slice U8) : (parts (Array.make 2#usize [s, u]).to_slice.val).flatten = Rust.bytes s.val ++ Rust.bytes u.val := by simp [parts]
/-- SampleInBall on the first 256 bytes of H. -/
theorem ball_spec (ct : Array U8 48#usize) :
    fips.ball ct ⦃ r => IntsAre r.val (sampleInBall (X.H (Rust.bytes ct.val))) ⦄ := by
  have ball_loop_spec {t : Xof} {a : Array U8 256#usize} (h : Rust.bytes a.val = Xof.first t 256) (i : Usize) (hi : i.val = 207) :
      fips.ball_loop ⟨8#usize, 256#usize⟩ a (Array.repeat 256#usize 0#i64) i ⦃ r =>
        IntsAre r.val fun k : Fin 256 => (ballRun t 248).1 k ⦄ := by
    have cs := consts
    have zero : IntsAre (Array.repeat 256#usize 0#i64).val fun k : Fin 256 => (ballRun t 0).1 k :=
      ints_eq (Array.property _) fun k hk => by
        simp only [Array.repeat_val, List.getElem_replicate]
        rw [wide]; split <;> rfl
    unfold fips.ball_loop
    refine range_loop _ 256 (fun p (st : Array I64 256#usize × Usize) => 8 ≤ p ∧ st.2.val = (ballRun t (p - 8)).2 ∧
      IntsAre st.1.val fun k : Fin 256 => (ballRun t (p - 8)).1 k) _ _ _ rfl (by simp)
      ⟨le_rfl, hi, zero⟩ ?_ ?_
    · rintro p it it' ⟨c, i⟩ hp e ⟨lo, h2, h3⟩
      dsimp only at h2 h3
      obtain ⟨n, en⟩ := Nat.exists_eq_add_of_le lo
      rw [show p.val - 8 = n by omega] at h2 h3
      have inv := (ballRun_inv t n).1
      have next : ballRun t (p.val + 1 - 8) = ballStep t (ballRun t n) (t p.val) := by
        rw [show p.val + 1 - 8 = n + 1 by omega, ballRun, ← en]
      obtain ⟨lp, ep⟩ := first_get h hp
      simp only [fips.ball_loop.body, e, bind_tc_ok]
      refine spec_bind (Array.index_usize_spec a p lp) fun x ex => ?_
      have ej : (UScalar.cast .Usize x).val = (t p.val).val := by rw [U8.cast_Usize_val_eq, ex, ← ep]; rfl
      simp only [Std.lift, bind_tc_ok]
      generalize UScalar.cast .Usize x = j at ej
      have jl := (t p.val).isLt
      split_ifs with c1 c2
      · replace c1 : i.val < 256 := by simpa [UScalar.lt_equiv] using c1
        replace c2 : j.val ≤ i.val := by simpa [UScalar.le_equiv] using c2
        step as ⟨i2, e2⟩
        step as ⟨sg, e3⟩
        simp only [tau_val, n_val] at e2 e3
        obtain ⟨lj, ecj⟩ := map_get h3 (show j.val < 256 by omega)
        refine spec_bind (Array.index_usize_spec c j lj) fun y ey => ?_
        refine spec_bind (Array.update_spec c i y (by simpa using c1)) fun d1 e1 => ?_
        step as ⟨i4, e4⟩
        obtain ⟨l4, b4⟩ := first_get h (show i4.val < 256 by omega)
        refine spec_bind (Array.index_usize_spec a i4 l4) fun i5 e5 => ?_
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        refine spec_bind (Pₘ := fun y => y.val = sign t i.val) ?_ fun z ez => ?_
        · have b : (i7 &&& 1#u8 = 1#u8) ↔ i5.val.testBit i6.val = true := by
            rw [UScalar.eq_equiv, UScalar.val_and, e7, Nat.testBit, Nat.and_comm]; simp [Nat.one_and_eq_mod_two]
          have v5 : i5.val = (t ((i.val - 207) / 8)).val := by
            rw [show (i.val - 207) / 8 = i4.val by omega, e5, ← b4]; rfl
          rw [sign, ← v5, show (i.val - 207) % 8 = i6.val by omega]
          split_ifs with p1 p2 p2 <;> first | exact (spec_ok _).2 rfl | exact absurd (b.1 p1) p2 | exact absurd (b.2 p2) p1
        · refine spec_bind (Array.update_spec d1 j z (by simp; omega)) fun d2 e8 => ?_
          step as ⟨i10, e10⟩
          refine ⟨_, rfl, by omega, ?_⟩
          have := ints_set (ints_set h3 i.val y) j.val z
          rw [next, ballStep, ← ej, ← h2, if_pos ⟨c1, c2⟩, e8, e1, Array.set_val_eq, Array.set_val_eq]
          rw [ez, ey, show c.val[j.val].val = _ from ecj] at this
          exact ⟨e10, ey ▸ this⟩
      · replace c2 : ¬ j.val ≤ i.val := by simpa [UScalar.le_equiv] using c2
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [next, ballStep, ← ej, ← h2, if_neg fun g => c2 g.2]
        exact ⟨h2, h3⟩
      · replace c1 : ¬ i.val < 256 := by simpa [UScalar.lt_equiv] using c1
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [next, ballStep, ← h2, if_neg fun g => c1 g.1]
        exact ⟨h2, h3⟩
    · rintro it ⟨c, i⟩ e ⟨-, -, h3⟩
      simp only [fips.ball_loop.body, e, bind_tc_ok]
      rw [show (256 : ℕ) - 8 = 248 from rfl] at h3
      exact (spec_ok _).2 ⟨c, rfl, h3⟩
  unfold fips.ball
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (shake256_spec _) fun s hs => ?_
  rw [parts_one, Array.val_to_slice] at hs
  refine spec_bind (bytes_spec _ hs) ?_
  rintro ⟨a, s1⟩ ⟨h1, -⟩
  refine spec_bind first_turn fun i ei => ?_
  refine spec_mono (ball_loop_spec h1 i ei) fun r hr => ?_
  have e : sampleInBall (X.H (Rust.bytes ct.val)) = fun k : Fin 256 => (ballRun (X.shake256 (Rust.bytes ct.val)) 248).1 k :=
    funext (Moulin.Fips.ball_eq (X.shake256 (Rust.bytes ct.val)))
  rw [e]; with_reducible exact hr
/-- The challenge of a commitment hash. -/
theorem sample_spec (ct : Array U8 48#usize) :
    fips.Challenge.sample ct ⦃ r => ChallengeIs r (sampleInBall (X.H (Rust.bytes ct.val))) ⦄ := by
  unfold fips.Challenge.sample
  exact spec_bind (ball_spec ct) fun a h => of_spec h
end Refine.Helped.Fips
