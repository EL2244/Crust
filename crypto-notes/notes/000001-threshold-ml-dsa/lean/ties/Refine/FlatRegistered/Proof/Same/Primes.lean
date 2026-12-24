-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Digits
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.FlatRegistered.Proof.Own.Grinds
import Refine.Flat.Proof.Packed
import Refine.Flat.Proof.Math.Both
/-! # The rounds over the two primes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (after)
open Aggregate.Registered (cutOf)

theorem first_eq {T : Type} [Inhabited T] (v : Array T 2#usize) : v.index_usize 0#usize = ok v.val[0]! := index_eq v _ (by decide)
theorem second_eq {T : Type} [Inhabited T] (v : Array T 2#usize) : v.index_usize 1#usize = ok v.val[1]! := index_eq v _ (by decide)
theorem fq_after_spec {u z : fq.F} {v : Array fq.F 2#usize} {x y m₀ m₂ : Fq} (hu : IsF u x) (h0 : IsF v.val[0]! m₀)
    (h2 : IsF v.val[1]! m₂) (hz : IsF z y) : primes.after_round fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithAddFF
      fq.F.Insts.CoreOpsArithSubFF fq.F.Insts.CoreOpsArithMulFF u v z ⦃ r => IsF r (after x m₀ m₂ y) ⦄ := by
  unfold primes.after_round
  rw [first_eq, bind_tc_ok, second_eq, bind_tc_ok]
  step with fq_sub_spec hu h0 as ⟨t, ht⟩
  step with fq_sub_spec ht h0 as ⟨t1, ht1⟩
  step with fq_sub_spec ht1 h2 as ⟨t2, ht2⟩
  step with fq_mul_spec hz h2 as ⟨t3, ht3⟩
  step with fq_add_spec ht2 ht3 as ⟨t4, ht4⟩
  step with fq_mul_spec hz ht4 as ⟨t5, ht5⟩
  exact fq_add_spec h0 ht5
theorem fp_after_spec {u z : fp.Fp} {v : Array fp.Fp 2#usize} {x y m₀ m₂ : Fp} (hu : IsG u x) (h0 : IsG v.val[0]! m₀)
    (h2 : IsG v.val[1]! m₂) (hz : IsG z y) : primes.after_round fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithAddFpFp
      fp.Fp.Insts.CoreOpsArithSubFpFp fp.Fp.Insts.CoreOpsArithMulFpFp u v z ⦃ r => IsG r (after x m₀ m₂ y) ⦄ := by
  unfold primes.after_round
  rw [first_eq, bind_tc_ok, second_eq, bind_tc_ok]
  step with fp_sub_spec hu h0 as ⟨t, ht⟩
  step with fp_sub_spec ht h0 as ⟨t1, ht1⟩
  step with fp_sub_spec ht1 h2 as ⟨t2, ht2⟩
  step with fp_mul_spec hz h2 as ⟨t3, ht3⟩
  step with fp_add_spec ht2 ht3 as ⟨t4, ht4⟩
  step with fp_mul_spec hz ht4 as ⟨t5, ht5⟩
  exact fp_add_spec h0 ht5

theorem after_eq_round_spec {u t z : fq.F} {v : Array fq.F 2#usize} {x w y m₁ m₂ : Fq} (hu : IsF u x) (ht : IsF t w)
    (h1 : IsF v.val[0]! m₁) (h2 : IsF v.val[1]! m₂) (hz : IsF z y) :
    primes.after_eq_round u t v z ⦃ r => IsF r (x - w * (m₁ + m₂) + y * (m₁ + y * m₂)) ⦄ := by
  unfold primes.after_eq_round
  rw [first_eq, bind_tc_ok, second_eq, bind_tc_ok]
  step with fq_add_spec h1 h2 as ⟨f, hf⟩
  step with fq_mul_spec ht hf as ⟨f1, hf1⟩
  step with fq_sub_spec hu hf1 as ⟨f2, hf2⟩
  step with fq_mul_spec hz h2 as ⟨f3, hf3⟩
  step with fq_add_spec h1 hf3 as ⟨f4, hf4⟩
  step with fq_mul_spec hz hf4 as ⟨f5, hf5⟩
  exact fq_add_spec hf2 hf5

/-- The claim on the digest is u times its start z, plus v. -/
def CarriedIs (d : primes.Carried) (dig : Bool) (z cl : Fp) : Prop :=
  ∃ u v, IsG d.from_ct u ∧ IsG d.rest v ∧ (dig → cl = u * z + v)
theorem carried_after {d : primes.Carried} {dig : Bool} {z cl : Fp} (h : CarriedIs d dig z cl) {w : Array fp.Fp 2#usize}
    {y : fp.Fp} {m₀ m₂ x m₀' m₂' x' : Fp} (h0 : IsG w.val[0]! m₀) (h2 : IsG w.val[1]! m₂) (hy : IsG y x)
    (e : dig → m₀ = m₀' ∧ m₂ = m₂' ∧ x = x') : d.after w y ⦃ r => CarriedIs r dig z (after cl m₀' m₂' x') ⦄ := by
  unfold primes.Carried.after
  obtain ⟨u, v, hu, hv, hc⟩ := h
  step with fp_mul_spec hu hy as ⟨f, hf⟩
  step with fp_after_spec hv h0 h2 hy as ⟨g, hg⟩
  refine ⟨_, _, hf, hg, fun hd => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := e hd
  rw [hc hd]; exact after_affine ..
/-- The messages and coins of a round. With no digest, the part over F' is any value. -/
def PrimeRoundIs (dig : Bool) (r : primes.Round) (o : (Fq × Fq) × (Fp × Fp) × Fq × Fp) : Prop :=
  IsF r.ring.val[0]! o.1.1 ∧ IsF r.ring.val[1]! o.1.2 ∧ IsF r.x o.2.2.1 ∧ ∃ m₀ m₂ y, IsG r.digest.val[0]! m₀ ∧
    IsG r.digest.val[1]! m₂ ∧ IsG r.y y ∧ (dig → m₀ = o.2.1.1 ∧ m₂ = o.2.1.2 ∧ y = o.2.2.2)
/-- The state of the rounds on n coordinates. -/
def BoundIs (dig : Bool) (n : ℕ) (z : Fp) (b : primes.Bound) (st : (Fq × (ℕ → Fq)) × Fp × (ℕ → Fp)) : Prop :=
  IsF b.ring st.1.1 ∧ Pt IsF b.xs.val n st.1.2 ∧ CarriedIs b.digest dig z st.2.1 ∧ b.ys.val.length = n ∧
    (dig → Pt IsG b.ys.val n st.2.2)
theorem zeros_F (n : Usize) : alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO n ⦃ v => Pt IsF v.val n.val 0 ⦄ :=
  WP.spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1 ▸ Pt.zeros IsF.zero
theorem zeros_G (n : Usize) : alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO n ⦃ v => Pt IsG v.val n.val 0 ⦄ :=
  WP.spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1 ▸ Pt.zeros IsG.zero

variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem prime_round_spec (h : Rep c a k tr s m) (dig : Bool) : primes.round tr dig ⦃ o =>
    Agrees (Rep c a 0) m (PrimeRoundIs dig) o.1 o.2 (oneRound (tape c) A B dig gR s) ⦄ := by
  unfold primes.round
  cases dig
  · simp only [Bool.false_eq_true, if_false, oneRound, ifDigest, pure_bind]
    unfold primes.ring_round
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsF) (read_f_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₀ y₀ s m rfl h₀ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsF) (read_f_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₁ y₁ s m rfl h₁ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ _ _ => True) (round_grind h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ _ _ s m rfl - h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.seq (val := (·.1)) (rd := (·.2)) (draw_f_spec h) ?_
    rintro ⟨x, tr⟩ y s m hx h
    step with fp_ONE_spec as ⟨f, hf⟩
    exact Agrees.pure ⟨h₀, h₁, hx, 0, 0, 1, IsG.zero, IsG.zero, hf, nofun⟩ (h.mono le_rfl (Nat.zero_le _))
  · simp only [if_true, oneRound, ifDigest]
    unfold primes.joined_round
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsF) (read_f_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₀ y₀ s m rfl h₀ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsF) (read_f_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₁ y₁ s m rfl h₁ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsG) (read_fp_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₂ y₂ s m rfl h₂ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ => IsG) (read_fp_spec h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ v₃ y₃ s m rfl h₃ h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ _ _ => True) (round_grind h) ?_ ?_
    swap
    · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
    rintro ⟨_, tr⟩ _ _ s m rfl - h
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.seq (val := (·.1)) (rd := (·.2)) (draw_f_spec h) ?_
    rintro ⟨x, tr⟩ y s m hx h
    refine Returns.seq (val := (·.1)) (rd := (·.2)) (draw_fp_spec (k := 0) (by simpa using h)) ?_
    rintro ⟨x', tr⟩ y' s m hx' h
    exact (WP.spec_ok _).2 (Agrees.pure ⟨h₀, h₁, hx, _, _, _, h₂, h₃, hx', fun _ => ⟨rfl, rfl, rfl⟩⟩ h)

theorem slot_rounds_spec {n : ℕ} {tf : ℕ → Fq} (h : Rep c a k tr s m) (dig : Bool) (batch : Slice fq.F)
    (ht : Pt IsF batch.val n tf) (z : Fp) : primes.slot_rounds tr dig batch ⦃ o => Agrees (Rep c a 0) m (BoundIs dig n z) o.1 o.2
      ((tape c).bothRounds A B dig gR (fun k c m₁ m₂ x => c - tf k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range n).reverse
        ((0, 0), z, 0) s) ⦄ := by
  unfold primes.slot_rounds primes.slot_rounds_loop
  have hl : batch.len.val = n := by simpa using ht.1
  step with fp_ONE_spec as ⟨f, hf⟩
  step with zeros_F as ⟨xs, hx⟩
  step with zeros_G as ⟨ys, hy⟩
  rw [hl] at hx hy
  refine steps_packed packBound spanBound (fun _ _ => rfl) _ _ _ (fun i => moved _ (n - 1 - i))
    (fun i => (tape c).bothRounds A B dig gR _ (List.range (n - i)).reverse)
    (fun x st s m => Rep c a 0 x.1 s m ∧ BoundIs dig n z x.2 st) (fun i hi => bothRounds_down _ A B dig gR _ (hl ▸ hi)) ?_ ?_
    (st := (tr, ⟨fq.F.ZERO, ⟨f, fp.Fp.ZERO⟩, xs, ys⟩)) (y := ((0, 0), z, 0))
    ⟨h.mono le_rfl (Nat.zero_le _), IsF.zero, hx, ⟨1, 0, hf, IsG.zero, fun _ => by simp⟩, hy.1, fun _ => hy⟩
  · rintro i it it' ⟨tr, b⟩ st s m hi e ⟨h, b1, b2, b3, b4, b5⟩
    have := b2.1
    have := ht.1
    simp only [primes.slot_rounds_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨j, hj⟩
    have ej : j.val = n - 1 - i.val := by omega
    refine WP.spec_bind (prime_round_spec h dig) ?_
    rintro ⟨r, tr'⟩ hr
    cases r with
    | Err e =>
      simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inr ⟨_, _, rfl, rfl, Agrees.err.1 hr⟩)
    | Ok v =>
      obtain ⟨o, s', m', e1, ⟨r0, r1, rx, m₀, m₂, y, d0, d1, dy, hd⟩, h'⟩ := Agrees.ok.1 hr
      simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨t, hs⟩
      step with after_eq_round_spec b1 (hs ▸ ht.get (by omega) : IsF t (tf j.val)) r0 r1 rx as ⟨g, hg⟩
      rw [ej] at hg
      step with carried_after b3 d0 d1 dy hd as ⟨d', hd'⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨_, back', _, hb'⟩
      refine .inl ⟨(tr', ⟨g, d', back v.x, back' v.y⟩), o, s', m', rfl, e1, h', hg, ?_, hd', ?_, fun c => ?_⟩
      · rw [hb, alloc.vec.Vec.set_val_eq, ej]; exact b2.set rx
      · rw [hb', alloc.vec.Vec.set_val_eq, List.length_set]; exact b4
      · rw [hb', alloc.vec.Vec.set_val_eq, ej]; exact (b5 c).set ((hd c).2.2 ▸ dy)
  · rintro it it' ⟨tr, b⟩ st s m e ⟨h, hb⟩
    simp only [primes.slot_rounds_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hl, Nat.sub_self]
    exact Agrees.pure hb h
theorem coefficient_rounds_spec (h : Rep c a k tr s m) (dig : Bool) {ring : fq.F} {d : primes.Carried} {x : Fq} {z cl : Fp}
    (hr : IsF ring x) (hc : CarriedIs d dig z cl) : primes.coefficient_rounds tr dig ring d ⦃ o =>
      Agrees (Rep c a 0) m (BoundIs dig 8 z) o.1 o.2
        ((tape c).bothRounds A B dig gR (fun _ => after) (List.range 8).reverse ((x, 0), cl, 0) s) ⦄ := by
  unfold primes.coefficient_rounds primes.coefficient_rounds_loop
  have hl : primes.COEFFICIENT_BITS.val = 8 := by simp [primes.COEFFICIENT_BITS]
  step with zeros_F as ⟨xs, hx⟩
  step with zeros_G as ⟨ys, hy⟩
  rw [hl] at hx hy
  refine steps_packed packBound spanBound (fun _ _ => rfl) _ _ _ (fun i => moved _ (8 - 1 - i))
    (fun i => (tape c).bothRounds A B dig gR _ (List.range (8 - i)).reverse)
    (fun x st s m => Rep c a 0 x.1 s m ∧ BoundIs dig 8 z x.2 st) (fun i hi => bothRounds_down _ A B dig gR _ (hl ▸ hi)) ?_ ?_
    (st := (tr, ⟨ring, d, xs, ys⟩)) (y := ((x, 0), cl, 0)) ⟨h.mono le_rfl (Nat.zero_le _), hr, hx, hc, hy.1, fun _ => hy⟩
  · rintro i it it' ⟨tr, b⟩ st s m hi e ⟨h, b1, b2, b3, b4, b5⟩
    have := b2.1
    simp only [primes.coefficient_rounds_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨j, hj⟩
    have ej : j.val = 8 - 1 - i.val := by omega
    refine WP.spec_bind (prime_round_spec h dig) ?_
    rintro ⟨r, tr'⟩ hr
    cases r with
    | Err e =>
      simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inr ⟨_, _, rfl, rfl, Agrees.err.1 hr⟩)
    | Ok v =>
      obtain ⟨o, s', m', e1, ⟨r0, r1, rx, m₀, m₂, y, d0, d1, dy, hd⟩, h'⟩ := Agrees.ok.1 hr
      simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      step with fq_after_spec b1 r0 r1 rx as ⟨g, hg⟩
      step with carried_after b3 d0 d1 dy hd as ⟨d', hd'⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨_, back', _, hb'⟩
      refine .inl ⟨(tr', ⟨g, d', back v.x, back' v.y⟩), o, s', m', rfl, e1, h', hg, ?_, hd', ?_, fun c => ?_⟩
      · rw [hb, alloc.vec.Vec.set_val_eq, ej]; exact b2.set rx
      · rw [hb', alloc.vec.Vec.set_val_eq, List.length_set]; exact b4
      · rw [hb', alloc.vec.Vec.set_val_eq, ej]; exact (b5 c).set ((hd c).2.2 ▸ dy)
  · rintro it it' ⟨tr, b⟩ st s m e ⟨h, hb⟩
    simp only [primes.coefficient_rounds_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hl, Nat.sub_self]
    exact Agrees.pure hb h
theorem digit_rounds_spec (h : Rep c a k tr s m) {n : ℕ} (N : Usize) (hl : N.val = n) {dig : Bool} {d : primes.Carried} {z cl : Fp}
    (hc : CarriedIs d dig z cl) : primes.digit_rounds tr N d ⦃ o => Agrees (Rep c a 0) m
      (fun r st => CarriedIs r.1 dig z st.1 ∧ Pt IsG r.2.val n st.2) o.1 o.2
        ((tape c).digitRounds B (List.range n).reverse (cl, 0) s) ⦄ := by
  unfold primes.digit_rounds primes.digit_rounds_loop
  step with zeros_G as ⟨ys, hy⟩
  rw [hl] at hy
  refine steps_packed (res' := Prod.fst) (rd' := Prod.snd) (Rep' := Rep c a 0)
    (R' := fun _ (r : primes.Carried × alloc.vec.Vec fp.Fp) (st : Fp × (ℕ → Fp)) =>
      CarriedIs r.1 dig z st.1 ∧ Pt IsG r.2.val n st.2) packDigits spanDigits
    (fun _ _ => rfl) _ N (digitRound (tape c) B)
    (fun i (st : Fp × (ℕ → Fp)) (o : Fp × Fp × Fp) => (after st.1 o.1 o.2.1 o.2.2, Function.update st.2 (n - 1 - i) o.2.2))
    (fun i => (tape c).digitRounds B (List.range (n - i)).reverse)
    (fun x st s m => Rep c a 0 x.1 s m ∧ CarriedIs x.2.1 dig z st.1 ∧ Pt IsG x.2.2.val n st.2)
    (fun i hi => digitRounds_down _ B (hl ▸ hi)) ?_ ?_ (st := (tr, d, ys)) (y := (cl, 0)) ⟨h.mono le_rfl (Nat.zero_le _), hc, hy⟩
  · rintro i it it' ⟨tr, d, ys⟩ st s m hi e ⟨h, b1, b2⟩
    have := b2.1
    simp only [primes.digit_rounds_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (read_fp_spec h) ?_
    rintro ⟨r | err, tr₁⟩ hr
    swap
    · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inr ⟨_, _, rfl, rfl, digitRound_first (Agrees.err.1 hr)⟩)
    obtain ⟨y₀, s₁, m₁, e₁, h₀, h⟩ := Agrees.ok.1 hr
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine WP.spec_bind (read_fp_spec h) ?_
    rintro ⟨r' | err, tr₂⟩ hr'
    swap
    · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inr ⟨_, _, rfl, rfl, digitRound_second e₁ (Agrees.err.1 hr')⟩)
    obtain ⟨y₁, s₂, m₂, e₂, h₁, h⟩ := Agrees.ok.1 hr'
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine WP.spec_bind (draw_fp_spec (k := 0) (h.mono le_rfl (by simpa using dp_le_cap))) ?_
    rintro ⟨y, tr₃⟩ ⟨y₂, s₃, m₃, e₃, h₂, h⟩
    simp only [Std.uncurry_apply_pair]
    refine WP.spec_bind (carried_after b1 (m₀ := y₀) (m₂ := y₁) h₀ h₁ h₂ fun _ => ⟨rfl, rfl, rfl⟩) fun d' hd' => ?_
    step as ⟨i1, h1⟩
    step as ⟨j, hj⟩
    step as ⟨_, back, _, hb⟩
    rw [or_assoc, or_assoc] at h
    refine .inl ⟨(tr₃, d', back y), (y₀, y₁, y₂), s₃, _, rfl, digitRound_some e₁ e₂ e₃, h, hd', ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, show j.val = n - 1 - i.val by omega]; exact b2.set h₂
  · rintro it it' ⟨tr, d, ys⟩ st s m e ⟨h, hb⟩
    simp only [primes.digit_rounds_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hl, Nat.sub_self]
    exact Agrees.pure hb h
theorem first_draws_spec {pin : pins.Pin} {dig rounded : Bool} {n g₂ : ℕ} (h : Rep c a k tr s m) (hn : pin.n.val = n)
    (hd : DigestIs pin dig rounded) (hg : pin.grind_first.val = g₂) (ok₁ : GrindOk g₂) (ok₂ : SubOk g₂)
    (h1 : dq * n ≤ afterGrind g₂ k) (h2 : dq * 8 + dp ≤ afterSub (afterGrind g₂ k - dq * n)) :
    primes.first_draws tr pin ⦃ o => Agrees (Rep c a 0) m
      (fun r f => Pt IsF r.1.val n f.1 ∧ Pt IsF r.2.1.val 8 f.2.1 ∧ IsG r.2.2 f.2.2) o.1 o.2
        (firstDraws (tape c) A B dig n g₂ s) ⦄ := by
  unfold primes.first_draws firstDraws
  subst hn hg
  have hl : primes.COEFFICIENT_BITS.val = 8 := by simp [primes.COEFFICIENT_BITS]
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ _ _ => True) (grind_spec h _ ok₁) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ _ _ s m rfl - h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.seq (val := (·.1)) (rd := (·.2)) (R := fun x y => Pt IsF x.val pin.n.val y)
    (draw_fs_spec pin.n (h.mono le_rfl (Nat.sub_add_cancel h1).le)) ?_
  rintro ⟨batch, tr⟩ tf s m h₀ h
  simp only [Std.uncurry_apply_pair]
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (R := fun _ _ _ => True) (grind_subfield_spec h _ ok₂) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ _ _ s m rfl - h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [← hl]
  refine Returns.seq (val := (·.1)) (rd := (·.2)) (R := fun x y => Pt IsF x.val primes.COEFFICIENT_BITS.val y)
    (draw_fs_spec (k := dp) primes.COEFFICIENT_BITS (h.mono le_rfl (by rw [hl]; omega))) ?_
  rintro ⟨rho, tr⟩ ρ s m h₁ h
  simp only [Std.uncurry_apply_pair, digested_spec hd, bind_tc_ok]
  cases dig
  · simp only [Bool.false_eq_true, if_false, ifDigest, pure_bind]
    exact (WP.spec_ok _).2 (Agrees.pure ⟨h₀, h₁, IsG.zero⟩ (h.mono le_rfl (Nat.zero_le _)))
  · simp only [if_true, ifDigest]
    refine Returns.seq (val := (·.1)) (rd := (·.2)) (draw_fp_spec (k := 0) (by simpa using h)) ?_
    rintro ⟨x, tr⟩ y s m hx h
    exact (WP.spec_ok _).2 (Agrees.pure ⟨h₀, h₁, hx⟩ h)

theorem primes_rounds_spec {pin : pins.Pin} {dig rounded : Bool} {n g₂ : ℕ} (start : Fp → Fp) (h : Rep c a k tr s m)
    (hn : pin.n.val = n) (hd : DigestIs pin dig rounded) (hg : pin.grind_first.val = g₂) (ok₁ : GrindOk g₂) (ok₂ : SubOk g₂)
    (h1 : dq * n ≤ afterGrind g₂ k) (h2 : dq * 8 + dp ≤ afterSub (afterGrind g₂ k - dq * n)) :
    primes.rounds tr pin ⦃ r tr' => Agrees (Rep c a 0) m (fun r x => RoundsIs r n (4 + (cutOf n).lc) dig start x) r tr'
      ((tape c).primes A B dig n (4 + (cutOf n).lc) g₂ gR start s) ⦄ := by
  unfold primes.rounds
  rw [digested_spec hd, bind_tc_ok, primes_eq]
  have bits : (if dig = true then do let d ← pin.digits; d.log_count else ok 0#usize) ⦃ r =>
      r.val = if dig then 4 + (cutOf n).lc else 0 ⦄ := by
    cases dig
    · exact (WP.spec_ok _).2 rfl
    · simp only [if_true]
      step with digits_spec pin as ⟨d, hc⟩
      exact hn ▸ log_count_spec hc
  refine WP.spec_bind bits fun db hb => ?_
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (first_draws_spec h hn hd hg ok₁ ok₂ h1 h2) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ ⟨batch, rho, pt⟩ f s m rfl ⟨f1, f2, f3⟩ h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (slot_rounds_spec h dig batch.deref (by simpa using f1) (start f.2.2)) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ u x s m rfl ⟨a1, a2, a3, -, a5⟩ h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (coefficient_rounds_spec h dig a1 a3) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ v y s m rfl ⟨b1, b2, b3, -, b5⟩ h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (res := (·.1)) (rd := (·.2)) (digit_rounds_spec h db hb b3) ?_ ?_
  swap
  · rintro ⟨_, _⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨_, tr⟩ ⟨d, digit⟩ z s m rfl ⟨⟨p, q, c1, c2, c3⟩, c4⟩ h
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, primes.digest_point]
  cases dig
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact (WP.spec_ok _).2 (Agrees.pure ⟨a2, b2, f2, b1, nofun, fun _ =>
      ⟨rfl, rfl, List.length_eq_zero_iff.1 c4.1⟩⟩ h)
  · simp only [if_true, bind_tc_ok]
    exact (WP.spec_ok _).2 (Agrees.pure ⟨a2, b2, f2, b1, fun _ => ⟨a5 rfl, b5 rfl, c4, f3, p, q, c1, c2, c3 rfl⟩,
      fun c => absurd rfl c⟩ h)

end Refine.FlatRegistered.Code
