import Refine.RimeWider.Proof.Test.Own.Parts
import Common.Tools.Challenge
import Refine.AllLive.Proof.Party.Flag
/-! # own.rs: Rime's key check and test on a rest of the crate -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.RimeWider.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_wider
open Rime.Tie (Poly co1 pz vz pair Sized IsPair In Is65 Chal Both)
scoped instance : Rime.Tie.Form := { mode := .plain }
variable [X : rime_wider.Ext]

/-- Out of the range of in_range, the key check fails. -/
theorem keyCheck_out {nb nom l : ℕ} {off : ℤ} (hnb : nb ≤ 13) {f : ℕ → ℤ} {p : ℕ} (hp : p < 2816)
    (h : ¬ (-2 ^ 29 < f p ∧ f p < 2 ^ 29)) : Rime.keyCheck nb nom l off (Rime.scaled (split f)) = false := by
  have hb : (2 : ℤ) ^ nb ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) hnb
  unfold Rime.keyCheck
  rw [Bool.and_eq_false_iff]
  left
  rw [decide_eq_false_iff_not]
  rintro ⟨h1, h2⟩
  by_cases c : p < 1280
  · have := h1 ⟨p, by omega⟩
    simp only [Rime.scaled, split] at this
    omega
  · have := h2 ⟨p - 1280, by omega⟩
    simp only [Rime.scaled, split] at this
    rw [show 1280 + (p - 1280) = p by omega] at this
    omega

theorem key_check_cw (nb : U32) (nom : U64) (tilt off : I64) (l : ℕ) (hl : tilt.val = l) (t1 : nb.val ≤ 13) (t2 : 0 < nom.val)
    (t4 : 4352 * 4 ^ nb.val * (2 ^ 88 / nom.val) ≤ 2 ^ 91) (t5 : l ≤ 64) (t6 : off.val.natAbs ≤ 2 ^ 40)
    (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11) :
    own.key_check nb nom tilt off r ⦃ o => o = Rime.keyCheck nb.val nom.val l off.val (Rime.scaled (split (cw r.val))) ⦄ := by
  unfold own.key_check
  refine spec_bind (in_range_spec r hr) fun inside hin => ?_
  simp only [ct.open, bind_tc_ok]
  refine spec_bind (Pₘ := fun o => o = Rime.keyCheck nb.val nom.val l off.val (Rime.scaled (split (cw r.val)))) ?_
    fun o ho => (spec_ok _).2 ho
  by_cases c : inside = true
  · rw [if_pos c]
    have hb : ∀ p < 2816, |cw r.val p| ≤ 2 ^ 29 - 1 := fun p hp => by
      have := (hin.1 c) p hp; rw [abs_le]; omega
    refine spec_bind (own_scaled_spec r hr (B := 2 ^ 29 - 1) (by norm_num) hb) fun v hv => ?_
    unfold rime.parts.key_check
    refine spec_bind level_spec fun lv hlv => ?_
    refine spec_mono (key_check_spec lv hlv nb nom tilt off l hl t1 t2 t4 t5 t6 v hv.1) fun o ho => ?_
    rw [ho, hv.2.1]
  · rw [if_neg c, spec_ok]
    have : ¬ ∀ p < 2816, -2 ^ 29 < cw r.val p ∧ cw r.val p < 2 ^ 29 := fun h => c (hin.2 h)
    push Not at this
    obtain ⟨p, hp, hq⟩ := this
    exact (keyCheck_out t1 hp (by omega)).symm

theorem challenge_spec (c : Std.Array U32 256#usize) (hc : Refine.Mldsa.Red c) :
    own.accept_loop0 ⟨0#usize, 256#usize⟩ c (Array.repeat 256#usize 0#i32) ⦃ x => ∀ k : Fin 256, pz x k = AllLive.Tie.chal c k ⦄ := by
  unfold own.accept_loop0
  refine spec_mono (fill_loop _ (fun j (v : I32) => v.val = Common.modpm (c.val[j]!).val Common.q) 0#usize 256#usize _ (by simp) (by simp) ?_ ?_)
    fun x h k => h.1 k.val (by simp) (by simp)
  · intro j it it' x _ hj e _ _
    unfold own.accept_loop0.body
    simp only [e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    refine spec_bind (Rime.Tie.array_index c j (by simpa using hj)) fun u hu => ?_
    refine spec_bind (Refine.Mldsa.centre_spec u (by rw [hu]; exact hc j.val hj')) fun v hv => ?_
    refine spec_bind (Array.update_spec x j v (by simpa using hj)) fun x' hx' => (spec_ok _).2 ⟨v, by rw [hv, hu], by rw [hx']⟩
  · intro it it' x e
    unfold own.accept_loop0.body
    simp [e]

theorem words_spec (coin : Slice U8) (hl : coin.val.length = 512) :
    own.accept_loop1 ⟨0#usize, 64#usize⟩ coin (Array.repeat 64#usize 0#u64) ⦃ w =>
      ∀ m < 64, (w.val[m]!).val = Rust.number (((bytes coin.val).drop (8 * m)).take 8) ⦄ := by
  unfold own.accept_loop1
  refine spec_mono (fill_loop _ (fun m (v : U64) => v.val = Rust.number (((bytes coin.val).drop (8 * m)).take 8)) 0#usize 64#usize _
    (by simp) (by simp) ?_ ?_) fun w h m hm => h.1 m (by simp) (by simpa using hm)
  · intro m it it' x _ hm e _ _
    unfold own.accept_loop1.body
    simp only [e, bind_tc_ok]
    step*
    have hm' : m.val < 64 := by simpa using hm
    have ei : i3 = core.num.U64.from_le_bytes (to_slice_mut_back s2) := Scalar.ueq i3_post
    have ls : s1.val.length = 8 := by have := s1_post1; simp only [Slice.length] at this; omega
    have eb : (to_slice_mut_back s2).val = s1.val := by
      rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simpa using ls)]
    refine ⟨i3, ?_, by rw [a_post]⟩
    rw [ei, u64_from_le, eb, s1_post, i_post, i2_post, i1_post, List.slice, show 8 * m.val + 8 - 8 * m.val = 8 by omega,
      bytes_take, bytes_drop]
  · intro it it' x e
    unfold own.accept_loop1.body
    simp [e]

/-- A vector within [-B, B] is small in the sense of the tie of Rime. -/
theorem both_of {x : rime.arith.Pair} {B : ℕ} {y : Common.Pair} (h : IsPair B x y) : Rime.Tie.Both B (pair x) := by
  obtain ⟨⟨l1, l2⟩, -, b1, b2⟩ := h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := abs_le.1 (Rime.Tie.in_abs b1 (i := i.val) (by rw [l1]; omega))
    simp only [pair, vz]; omega
  · have := abs_le.1 (Rime.Tie.in_abs b2 (i := i.val) (by rw [l2]; omega))
    simp only [pair, vz]; omega
theorem both_mono {B C : ℕ} {x : Common.Pair} (h : Rime.Tie.Both B x) (hc : B ≤ C) : Rime.Tie.Both C x :=
  ⟨fun i => (h.1 i).trans hc, fun i => (h.2 i).trans hc⟩
/-- A pair with a bound B on its values, from one with any bound and a bound on the values it holds. -/
theorem isPair_of {x : rime.arith.Pair} {B C : ℕ} {y : Common.Pair} (h : IsPair B x y) (hy : Rime.Tie.Both C y) : IsPair C x y := by
  obtain ⟨⟨l1, l2⟩, e, -, -⟩ := h
  refine ⟨⟨l1, l2⟩, e, Rime.Tie.in_of_abs fun i hi => ?_, Rime.Tie.in_of_abs fun i hi => ?_⟩
  · have := hy.1 ⟨i, by rw [l1] at hi; omega⟩
    rw [← e] at this; simp only [pair, vz] at this; rw [abs_le]; omega
  · have := hy.2 ⟨i, by rw [l2] at hi; omega⟩
    rw [← e] at this; simp only [pair, vz] at this; rw [abs_le]; omega

theorem accept_cw (den lnMZ : U64) (trials : Std.Array U64 64#usize) {Z : ℕ} (ht : Rime.Tie.TrialsAre trials Z) (hd : den.val ≤ 60)
    (hz : lnMZ.val < 2 ^ 45) (y : alloc.vec.Vec Poly) (hy : y.val.length = 11) (hyb : ∀ p < 2816, |cw y.val p| ≤ 2 ^ 20)
    (c : Std.Array U32 256#usize) (hc : Refine.Mldsa.Red c) {o : Common.Out} (ho : AllLive.Tie.chal c = Common.sampleInBall o)
    (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11) (hs : Rime.Tie.Both (2 ^ 13) (Rime.scaled (split (cw r.val))))
    (coin : Slice U8) (hl : coin.val.length = 512) :
    own.accept den lnMZ trials y c r coin ⦃ v => v.val = if Rime.accept Z den.val lnMZ.val (AllLive.Tie.chal c)
      (Rime.scaled (split (cw r.val))) (split (cw y.val)) (fun j => Rust.fix 8 ((bytes coin.val).drop (8 * j.val))) then 1 else 0 ⦄ := by
  unfold own.accept
  refine spec_bind (challenge_spec c hc) fun x hx => ?_
  have hpx : pz x = AllLive.Tie.chal c := funext hx
  have hch : Chal 49 x := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [hpx, ho]; exact Common.sampleInBall_abs o k
    · unfold Rime.Tie.terms; rw [hpx, ho]; exact Common.sampleInBall_count o
  have hrb : ∀ p < 2816, |cw r.val p| ≤ 2 ^ 13 := fun p hp => by
    by_cases c : p < 1280
    · have := hs.1 ⟨p, by omega⟩; simp only [Rime.scaled, split] at this; rw [abs_le]; omega
    · have := hs.2 ⟨p - 1280, by omega⟩; simp only [Rime.scaled, split] at this
      rw [show 1280 + (p - 1280) = p by omega] at this; rw [abs_le]; omega
  refine spec_bind (own_scaled_spec r hr (B := 2 ^ 13) (by norm_num) hrb) fun v hv => ?_
  have hv' : IsPair (2 ^ 13) v (Rime.scaled (split (cw r.val))) := isPair_of hv hs
  unfold rime.parts.times
  refine spec_bind (spec_bind level_spec fun lv hlv => spec_bind (Rime.Tie.times_spec hlv x v hch hv' (by norm_num) (by norm_num))
    fun w hw => (spec_ok _).2 hw) fun w hw => ?_
  refine spec_bind (vector_pair (alloc.vec.Vec.deref y) (by simpa using hy) (B := 2 ^ 20) (by simpa using hyb)) fun v1 hv1 => ?_
  simp only [deref_val] at hv1
  have bw : Rime.Tie.Both (2 ^ 19) (pair w) := both_mono (both_of hw) (by norm_num)
  unfold rime.parts.energy
  refine spec_bind (energy_wide w hw.1 hw.2.1 bw) fun i ⟨hi1, hi2, hi3⟩ => ?_
  unfold rime.parts.exponent
  refine spec_bind (exponent_wide den lnMZ v1 w i hw.1 hv1.1 hw.2.1 bw (both_mono (both_of hv1) (by norm_num)) hd hz hi1
    (by omega)) fun e ⟨he1, he2⟩ => ?_
  refine spec_bind (words_spec coin hl) fun words hwords => ?_
  unfold rime.parts.accept
  refine spec_bind (Rime.Tie.accept_spec trials words e (fun j => Rust.fix 8 ((bytes coin.val).drop (8 * j.val))) ht
    (fun j => ?_) he1) fun b hb => ?_
  · rw [hwords j.val j.isLt, AllLive.Tie.le_number]
    have hlen : 8 ≤ ((bytes coin.val).drop (8 * j.val)).length := by simp [hl]; omega
    have ef : Rust.fix 8 ((bytes coin.val).drop (8 * j.val)) = Rust.fix 8 (((bytes coin.val).drop (8 * j.val)).take 8) :=
      funext fun i => by simp [Rust.fix, List.getD_eq_getElem?_getD, i.isLt]
    rw [ef]; unfold AllLive.Tie.bs; rw [Rust.ofFn_fix 8 _ (by simp; omega)]
  rw [hpx, hv1.2.1] at hb
  rw [← hb]
  cases b <;> simp [lift, ct.open, core.convert.num.FromU8Bool.from]
end Refine.RimeWider.Own
