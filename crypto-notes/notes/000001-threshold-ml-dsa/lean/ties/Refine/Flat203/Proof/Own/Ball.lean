import Refine.Flat203.Proof.Same.Weights
import Refine.Mldsa.Proof.SampleBall
import Aggregate.Half.Statement
import Fips204.Proof.Pack
import Rust.FlatVerify203.Funs.MldsaBall
import Rust.FlatVerify203.Funs.Primes
/-! # The challenge of a hash value, and the rows of an encoded w1 -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Refine.Mldsa Refine.Mldsa.Sample aggregate_flat_verify_203
open Aggregate.Half (challenge high)

theorem after_done {f : ℕ → Fin 256} {m : ℕ} (h8 : 8 ≤ m) (h : (ballAfter 49 f m).2 = 256) :
    ∀ k, ballAfter 49 f (m + k) = ballAfter 49 f m
  | 0 => rfl
  | k + 1 => by rw [← add_assoc, after_succ 49 f (by omega), after_done h8 h k, ballStep, if_neg (by omega)]

theorem same_balls {f : ℕ → Fin 256} {a b n : ℕ} {c} (e : ballAfter 49 f a = ballAfter 49 f b) (h : Balls 49 f b c n) :
    Balls 49 f a c n := by
  unfold Balls at h ⊢; rwa [e]

theorem TAU_val : mldsa.TAU.val = 49 := by simp [mldsa.TAU]
theorem BALL_DRAWS_val : mldsa.ball.BALL_DRAWS.val = 1024 := by simp [mldsa.ball.BALL_DRAWS]
theorem ball_sign_spec (b : U8) :
    (if b = 1#u8 then fq.Q - 1#u32 else ok 1#u32) ⦃ v => (v.val : ℤ) = (if b.val = 1 then -1 else 1) % q ⦄ := by
  have hq := Q_val
  split
  · rename_i d
    have d' : b.val = 1 := by rw [d]; rfl
    step as ⟨v, hv⟩
    rw [if_pos d', hv, hq]; decide
  · rename_i d
    have d' : b.val ≠ 1 := fun e => d (by scalar_tac)
    rw [if_neg d']; exact (WP.spec_ok _).2 (by decide)

theorem ball_draws_spec (f : ℕ → Fin 256) (s : mldsa.keccak.Stream) (hs : Gives s f 8) (signs : Array U8 8#usize)
    (hb : ∀ k < 8, (signs.val[k]!).val = (f k).val) :
    mldsa.ball.sample_in_ball_loop s signs (Array.repeat 256#usize 0#u32) 0#usize 0#usize
      ⦃ r => Balls 49 f 1032 r.1 r.2.val ⦄ := by
  unfold mldsa.ball.sample_in_ball_loop
  refine loop.spec_decr_nat (fun x => 1024 - x.2.2.2.val)
    (fun x => Gives x.1 f (8 + x.2.2.2.val) ∧ x.2.2.2.val ≤ 1024 ∧ Balls 49 f (8 + x.2.2.2.val) x.2.1 x.2.2.1.val) _ _ _ ?_
    ⟨hs, by simp, by simp [ballAfter], by simp, fun k hk => ?_⟩
  · rintro ⟨s, c, n, d⟩ ⟨hs, hd, he, hn, hv⟩
    dsimp only at hs hd he hn hv ⊢
    have hT := TAU_val
    have hD := BALL_DRAWS_val
    have hN := N_val
    unfold mldsa.ball.sample_in_ball_loop.body
    split
    · split
      · have c1 : n.val < 49 := by scalar_tac
        have c0 : d.val < 1024 := by scalar_tac
        have st := after_succ 49 f (show 8 ≤ 8 + d.val by omega)
        step with byte_spec s hs as ⟨y, s', hy, hs'⟩
        step as ⟨j, hj⟩
        have hjv : j.val = (f (8 + d.val)).val := by rw [hj, ← hy]; simp
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        refine spec_bind (Pₘ := fun r => r.1 = s' ∧ Balls 49 f (8 + d.val + 1) r.2.1 r.2.2.val) ?_ ?_
        · split
          · have c2 : j.val ≤ i2.val := by scalar_tac
            step as ⟨i3, h3⟩
            step as ⟨i4, h4⟩
            step as ⟨i5, h5⟩
            step as ⟨c1, hc1⟩
            step as ⟨i6, h6⟩
            step as ⟨i7, h7⟩
            step as ⟨i8, h8'⟩
            step as ⟨i9, h9⟩
            step as ⟨i10, h10⟩
            step with ball_sign_spec as ⟨i11, h11⟩
            step as ⟨a, ha⟩
            step as ⟨n1, hn1⟩
            have hj2 : j.val < 256 := by omega
            have hi5 : i5.val < 256 := by omega
            have h7' : i7.val = (f (n.val / 8)).val := by rw [← hb _ (by omega), ← h6, h7, getElem!_pos]
            have sg : i10.val = 1 ↔ (f (n.val / 8)).val.testBit (n.val % 8) = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, h10, h9, Nat.shiftRight_eq_div_pow, h7', h8']
            unfold Balls
            rw [st, ballStep, if_pos ⟨by omega, by omega⟩]
            refine ⟨by dsimp only; omega, by omega, fun k hk => ?_⟩
            rw [ha, Refine.Mldsa.set_get _ _ _ _ (by simpa using hj2), hc1, Refine.Mldsa.set_get _ _ _ _ (by simpa using hi5)]
            dsimp only
            have e1 : (k = (f (8 + d.val)).val) ↔ k = j.val := by omega
            have e2 : (k = 256 - 49 + n.val) ↔ k = i5.val := by omega
            rw [he, Nat.add_sub_cancel_left]
            simp only [Function.update_apply, e1, e2]
            by_cases d1 : k = j.val
            · subst d1; rw [if_pos rfl, if_pos rfl, h11]; simp only [sg]
            · rw [if_neg d1, if_neg d1]
              by_cases d2 : k = i5.val
              · rw [if_pos d2, if_pos d2, h3, ← getElem!_pos, hv _ hj2, hjv]
              · rw [if_neg d2, if_neg d2]; exact hv k hk
          · have c2 : i2.val < j.val := by scalar_tac
            exact (WP.spec_ok _).2 ⟨rfl, by unfold Balls; rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩⟩
        · rintro ⟨_, c', n'⟩ ⟨rfl, h⟩
          step as ⟨d', hd'⟩
          exact ⟨by rw [hd']; exact hs', by omega, by rw [hd']; exact h, by omega⟩
      · have : d.val = 1024 := by scalar_tac
        exact (WP.spec_ok _).2 (same_balls (congrArg _ (by omega)) ⟨he, hn, hv⟩)
    · have : n.val = 49 := by scalar_tac
      have e := after_done (f := f) (show 8 ≤ 8 + d.val by omega) (by omega) (1024 - d.val)
      rw [show 8 + d.val + (1024 - d.val) = 1032 by omega] at e
      exact (WP.spec_ok _).2 (same_balls e ⟨he, hn, hv⟩)
  · rw [repeat_get (n := 256#usize) _ (by simpa using hk)]
    simp [ballAfter]

theorem ball_iff (n : ℕ) (rho : Common.Bytes) (a : R) : sampleInBall ml65 real ⟨n, 0, 0, 0⟩ rho = some a ↔
    (ballAfter 49 (real.H rho) n).2 = 256 ∧ ∀ k : Fin 256, a[k] = (ballAfter 49 (real.H rho) n).1 k :=
  sampleInBall_eq_some (by decide) rho a
theorem ball_done {rho : Common.Bytes} {m n : ℕ} {c : Array U32 256#usize} (h : Balls 49 (real.H rho) m c n) :
    (n = 49 → ∃ a, sampleInBall ml65 real ⟨m, 0, 0, 0⟩ rho = some a ∧ ∀ u < 256, ((c.val[u]!).val : ℤ) = a.toArray.getD u 0 % q) ∧
    (n ≠ 49 → sampleInBall ml65 real ⟨m, 0, 0, 0⟩ rho = none) := by
  obtain ⟨he, hn, hv⟩ := h
  refine ⟨fun e => ⟨Vector.ofFn fun k => (ballAfter 49 (real.H rho) m).1 k,
    (ball_iff m rho _).2 ⟨he.trans (by omega), fun k => by simp⟩, fun u hu => ?_⟩,
    fun e => Option.eq_none_iff_forall_ne_some.2 fun a e' => e ?_⟩
  · rw [hv u hu]; simp [hu]
  · have := ((ball_iff m rho a).1 e').1
    omega
theorem challenge_eq (rho : Common.Bytes) : challenge rho = sampleInBall ml65 real ⟨1032, 0, 0, 0⟩ rho := by
  unfold challenge; rfl

theorem sample_in_ball_spec (ct : Array U8 48#usize) : mldsa.ball.sample_in_ball ct ⦃ o => match o with
    | some c => ∃ a, challenge (bytes ct.val) = some a ∧ ∀ u < 256, ((c.val[u]!).val : ℤ) = a.toArray.getD u 0 % q
    | none => challenge (bytes ct.val) = none ⦄ := by
  unfold mldsa.ball.sample_in_ball
  step as ⟨x, hx⟩
  step as ⟨sl, hsl⟩
  step as ⟨x1, hx1⟩
  step as ⟨s, hs⟩
  step as ⟨s0, back, hs0, hback⟩
  step as ⟨st, s1, hl, hr, hg⟩
  have l0 : s0.val.length = 8 := by rw [hs0]; exact (Array.repeat 8#usize 0#u8).property
  rw [List.nil_append, shake256_eq, hsl, Array.val_to_slice] at hr hg
  have hbs : ∀ k < 8, ((back s1).val[k]!).val = (real.H (bytes ct.val) k).val := fun k hk => by
    rw [hback, Array.from_slice_val _ _ (by rw [hl, l0]; rfl), read_get hr (l0 ▸ hk), Nat.zero_add]
  step with ball_draws_spec (real.H (bytes ct.val)) st (by rwa [l0] at hg) (back s1) hbs as ⟨c, n, hc⟩
  have hT := TAU_val
  rw [challenge_eq]
  split
  · exact (WP.spec_ok _).2 ((ball_done hc).1 (by scalar_tac))
  · exact (WP.spec_ok _).2 ((ball_done hc).2 fun e => ‹¬ _› (by scalar_tac))

theorem high_eq {w : Common.Bytes} (hw : w.length = 768) {k u : ℕ} (hk : k < 6) (hu : u < 256) :
    high w k u = ((w.getD ((256 * k + u) / 2) 0).val / 2 ^ (4 * (u % 2)) % 16 : ℕ) := by
  have e := simpleBitUnpack_get ((w.drop (128 * k)).take 128) 15 ⟨u, hu⟩
  rw [show bitlen 15 = 4 by decide] at e
  refine (show high w k u = _ from by simp [high, hu]).trans (e.trans (congrArg _ ?_))
  have hl : ((w.drop (128 * k)).take 128).length = 128 := by simp; omega
  have v := Fips204.Pack.number_byte ((w.drop (128 * k)).take 128) (u / 2) (by omega)
  have d : Fips204.Pack.number ((w.drop (128 * k)).take 128) / 2 ^ (4 * u) =
      Fips204.Pack.number ((w.drop (128 * k)).take 128) / 256 ^ (u / 2) / 2 ^ (4 * (u % 2)) := by
    rw [Nat.div_div_eq_div_mul, Fips204.Pack.pow256, ← pow_add, show 8 * (u / 2) + 4 * (u % 2) = 4 * u by omega]
  have g : w.getD ((256 * k + u) / 2) 0 = ((w.drop (128 * k)).take 128)[u / 2]'(by omega) := by
    rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
    exact getElem_congr_idx (by omega)
  dsimp only
  rw [d, g, ← v]
  generalize Fips204.Pack.number _ / 256 ^ (u / 2) = N
  rcases Nat.mod_two_eq_zero_or_one u with c | c <;> rw [c] <;> omega

theorem w1_row_spec (w : Array U8 768#usize) (k : Usize) (hk : k.val < 6) : primes.w1_row w k ⦃ r =>
    ∀ u < 256, (r.val[u]!).val < 16 ∧ ((r.val[u]!).val : ℤ) = high (bytes w.val) k.val u ⦄ := by
  unfold primes.w1_row primes.w1_row_loop
  have hN := N_val
  refine spec_mono (Refine.Flat.fill_packed id _ (fun u v => v.val < 16 ∧ (v.val : ℤ) = high (bytes w.val) k.val u) _ _
    (by simp [hN]) ?_ ?_) fun r h => by rwa [hN] at h
  · intro u it it' o hu e
    have hw : w.val.length = 768 := by simp
    have := usize_big
    simp only [primes.w1_row_loop.body, e, bind_tc_ok, id]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨a, ha⟩
    have e7 : i7.val = i6.val % 2 ^ 4 := by rw [h7]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have e8 : i8.val = i7.val := by rw [h8]; simp
    subst ha
    refine ⟨i8, by omega, ?_, rfl⟩
    rw [high_eq (by simp) hk (by omega), show (256 * k.val + u.val) / 2 = i2.val by rw [h2, h1, hi, hN],
      bytes_getD (by scalar_tac), e8, e7, h6, Nat.shiftRight_eq_div_pow, h5, h4, h3]
    rfl
  · intro it it' o e
    simp [primes.w1_row_loop.body, e]

end Refine.Flat203.Code
