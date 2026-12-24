import Refine.Mldsa.Proof.Basic
import Refine.Mldsa.Proof.Keccak
import Fips204.Proof.Sample
/-! # SampleInBall: the loop, turn by turn -/
namespace Refine.Mldsa.Sample
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem read_get {f : ℕ → Fin 256} {i n : ℕ} {l : List U8} (h : bytes l = read f i n) {k : ℕ} (hk : k < n) :
    (l[k]!).val = (f (i + k)).val := by
  have hl : l.length = n := by rw [← bytes_length, h, read, List.length_ofFn]
  have e := congrArg (fun x : Bytes => x[k]?) h
  simp only [bytes, read, List.getElem?_map, List.getElem?_ofFn, dif_pos hk, List.getElem?_eq_getElem (hl ▸ hk : k < l.length),
    Option.map_some, Option.some.injEq] at e
  rw [getElem!_pos l k (hl ▸ hk), ← e, byte_val]
theorem repeat_get {T : Type} [Inhabited T] {n : Usize} (v : T) {k : ℕ} (hk : k < n.val) : (Array.repeat n v).val[k]! = v := by
  rw [Array.repeat_val, getElem!_pos _ k (by rw [List.length_replicate]; exact hk), List.getElem_replicate]

theorem after_succ (tau : ℕ) (f : ℕ → Fin 256) {n : ℕ} (h : 8 ≤ n) :
    ballAfter tau f (n + 1) = ballStep tau f (ballAfter tau f n) (f n) := by
  unfold ballAfter
  rw [show n + 1 - 8 = (n - 8) + 1 by omega, List.range'_concat, List.map_append, List.foldl_append, show 8 + 1 * (n - 8) = n by omega]
  rfl
theorem after_weight (tau : ℕ) (f : ℕ → Fin 256) (m : ℕ) : (∀ k, ((ballAfter tau f m).1 k).natAbs ≤ 1) ∧
    ∑ k ∈ Finset.range 256, ((ballAfter tau f m).1 k).natAbs + (256 - tau) = (ballAfter tau f m).2 :=
  ballStep_weight tau f _ _ (by simp) (by simp) (by simp)

/-- c and n hold the state of the standard's loop after the bytes 8 to m - 1, with c mod q. -/
def Balls (tau : ℕ) (f : ℕ → Fin 256) (m : ℕ) (c : Poly) (n : ℕ) : Prop :=
  (ballAfter tau f m).2 = 256 - tau + n ∧ n ≤ tau ∧ ∀ k < 256, ((c.val[k]!).val : ℤ) = (ballAfter tau f m).1 k % q

theorem unit_spec (b : U8) :
    (if b = 1#u8 then ring.Q - 1#u32 else ok 1#u32) ⦃ v => (v.val : ℤ) = (if b.val = 1 then -1 else 1) % q ⦄ := by
  have hq : ring.Q.val = 8380417 := by unfold ring.Q; rfl
  split
  · rename_i d
    have d' : b.val = 1 := by rw [d]; rfl
    step as ⟨v, hv⟩
    rw [if_pos d', hv, hq]; decide
  · rename_i d
    have d' : b.val ≠ 1 := fun e => d (by scalar_tac)
    rw [if_neg d']; exact (WP.spec_ok _).2 (by decide)

theorem ball_loop_spec (tau : Usize) (ht : tau.val ≤ 64) (bs : Array U8 256#usize) (f : ℕ → Fin 256)
    (hb : ∀ k < 256, (bs.val[k]!).val = (f k).val) :
    sample.try_sample_in_ball_loop { start := 8#usize, «end» := sample.BALL_BYTES } tau bs (Array.repeat 256#usize 0#u32) 0#usize
      ⦃ r => Balls tau.val f 256 r.1 r.2.val ⦄ := by
  unfold sample.try_sample_in_ball_loop
  refine range_loop _ 256 (fun t s => 8 ≤ t ∧ Balls tau.val f t s.1 s.2.val) _ _ _ (by simp [sample.BALL_BYTES]) (by simp) ⟨le_rfl, ?_, ?_, ?_⟩ ?_ ?_
  · simp [ballAfter]
  · simp
  · intro k hk
    rw [repeat_get (n := 256#usize) _ (by simpa using hk)]
    simp [ballAfter]
  · rintro i it it' ⟨c, n⟩ hi e ⟨h8, he, hn, hv⟩
    dsimp only at he hn hv ⊢
    simp only [sample.try_sample_in_ball_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    have hyf : y.val = (f i.val).val := by rw [← hb _ hi, hy, getElem!_pos]
    have hjv : j.val = (f i.val).val := by rw [hj, ← hyf]; scalar_tac
    have st := after_succ tau.val f h8
    split
    · rename_i c1
      have c1' : n.val < tau.val := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      split
      · rename_i c2
        have c2' : j.val ≤ i2.val := by scalar_tac
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨c1, hc1⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨i8, h8'⟩
        step as ⟨i9, h9⟩
        step as ⟨i10, h10⟩
        step with unit_spec as ⟨i11, h11⟩
        step as ⟨a, ha⟩
        step as ⟨n1, hn1⟩
        have hj2 : j.val < 256 := by omega
        have hi5 : i5.val < 256 := by omega
        have h7' : i7.val = (f (n.val / 8)).val := by rw [← hb _ (by omega), ← h6, h7, getElem!_pos]
        have sg : i10.val = 1 ↔ (f (n.val / 8)).val.testBit (n.val % 8) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, h10, h9, Nat.shiftRight_eq_div_pow, h7', h8']
        refine ⟨_, rfl, by omega, ?_⟩
        unfold Balls
        rw [st, ballStep, if_pos ⟨by omega, by omega⟩]
        refine ⟨by dsimp only; omega, by dsimp only; omega, fun k hk => ?_⟩
        rw [ha, set_get _ _ _ _ (by simpa using hj2), hc1, set_get _ _ _ _ (by simpa using hi5)]
        dsimp only
        have e1 : (k = (f i.val).val) ↔ k = j.val := by omega
        have e2 : (k = 256 - tau.val + n.val) ↔ k = i5.val := by omega
        rw [he, Nat.add_sub_cancel_left]
        simp only [Function.update_apply, e1, e2]
        by_cases d1 : k = j.val
        · subst d1; rw [if_pos rfl, if_pos rfl, h11]; simp only [sg]
        · rw [if_neg d1, if_neg d1]
          by_cases d2 : k = i5.val
          · rw [if_pos d2, if_pos d2, h3, ← getElem!_pos, hv _ hj2, hjv]
          · rw [if_neg d2, if_neg d2]; exact hv k hk
      · rename_i c2
        have c2' : i2.val < j.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨_, rfl, by omega, by unfold Balls; rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩⟩
    · rename_i c1
      have c1' : tau.val ≤ n.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, by omega, by unfold Balls; rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩⟩
  · rintro it ⟨c, n⟩ e ⟨_, h⟩
    simp only [sample.try_sample_in_ball_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

/-- The code's result is the standard's state after 256 bytes of SHAKE256, whether or not all turns were taken. -/
theorem ball_spec (seed : Slice U8) (tau : Usize) (ht : tau.val ≤ 64) :
    sample.try_sample_in_ball seed tau ⦃ c b => ∃ n, Balls tau.val (real.H (bytes seed.val)) 256 c n ∧ (b = true ↔ n = tau.val) ⦄ := by
  unfold sample.try_sample_in_ball
  step as ⟨x, hx⟩
  step as ⟨x1, hx1⟩
  step as ⟨s, hs⟩
  step as ⟨s0, back, hs0, hback⟩
  step as ⟨st, s1, hl, hr, _⟩
  rw [List.nil_append, shake256_eq] at hr
  have l0 : s0.val.length = 256 := by rw [hs0]; exact (Array.repeat 256#usize 0#u8).property
  have hbs : ∀ k < 256, ((back s1).val[k]!).val = (real.H (bytes seed.val) k).val := fun k hk => by
    rw [hback, Array.from_slice_val _ _ (by rw [hl, l0]; rfl), read_get hr (l0 ▸ hk), Nat.zero_add]
  step with ball_loop_spec tau ht (back s1) (real.H (bytes seed.val)) hbs as ⟨c, n, hc⟩
  exact ⟨_, hc, by rw [decide_eq_true_iff]; exact ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩⟩

theorem centre_small (w : ℕ) (t : ℤ) (ht : t.natAbs ≤ 1) (hw : (w : ℤ) = t % q) : modpm ((w : Fq).val) q = t := by
  rw [ZMod.val_natCast]
  simp only [modpm, q] at hw ⊢
  omega

variable {tau m n : ℕ} {f : ℕ → Fin 256} {c : Poly}
theorem Balls.red (h : Balls tau f m c n) : Red c := fun k hk => by
  have := h.2.2 k hk
  simp only [q] at this ⊢
  omega
theorem Balls.rq (h : Balls tau f m c n) (k : ℕ) (hk : k < 256) : (rq c)[k] = (((ballAfter tau f m).1 k : ℤ) : Fq) := by
  rw [Mldsa.rq, Vector.getElem_ofFn, ← Int.cast_natCast, h.2.2 k hk, ZMod.intCast_mod]
theorem Balls.centre (h : Balls tau f m c n) (k : ℕ) (hk : k < 256) : (centre1 (Mldsa.rq c))[k] = (ballAfter tau f m).1 k := by
  rw [centre1, Vector.getElem_map, Mldsa.rq, Vector.getElem_ofFn]
  exact centre_small _ _ ((after_weight tau f m).1 k) (h.2.2 k hk)
theorem Balls.norm (h : Balls tau f m c n) : norm1 (centre1 (Mldsa.rq c)) ≤ 1 :=
  (norm1_le _ _).2 fun k => by rw [Fin.getElem_fin, h.centre]; exact (after_weight tau f m).1 k
theorem Balls.weight (h : Balls tau f m c n) : ∑ j : Fin 256, (centre1 (Mldsa.rq c))[j].natAbs = n := by
  have := (after_weight tau f m).2
  rw [Finset.sum_congr rfl fun k _ => by rw [Fin.getElem_fin, h.centre],
    Fin.sum_univ_eq_sum_range fun k => ((ballAfter tau f m).1 k).natAbs]
  have := h.1
  omega
variable {P : Fips204.Params} {X : Xof} {b : Bound} {M : Bytes}
theorem Balls.ends (h : Balls P.tau (X.H M) b.ball c n) (ht : P.tau ≤ 64) : n = P.tau ↔ (sampleInBall P X b M).isSome := by
  have := h.1
  rw [Option.isSome_iff_exists]
  exact ⟨fun e => ⟨Vector.ofFn fun k => (ballAfter P.tau (X.H M) b.ball).1 k,
    (sampleInBall_eq_some ht M _).2 ⟨by omega, fun k => by simp⟩⟩, fun ⟨a, e⟩ => by
      have := ((sampleInBall_eq_some ht M a).1 e).1; omega⟩
theorem Balls.value (h : Balls P.tau (X.H M) b.ball c n) (ht : P.tau ≤ 64) : ∀ x ∈ sampleInBall P X b M, Mldsa.rq c = toRq x :=
  fun x hx => Vector.ext fun k hk => by
    rw [h.rq k hk, toRq, Vector.getElem_map]
    exact congrArg _ (((sampleInBall_eq_some ht M x).1 hx).2 ⟨k, hk⟩).symm

end Refine.Mldsa.Sample
