-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegLeaf
import Refine.FlatRegistered.Proof.Same.RegCarried
import Refine.FlatRegistered.Proof.Same.Run
import Rust.FlatVerifyRegistered.Funs.RegisteredRounds
/-! # The tests on the folds -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Rust aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid field)

theorem by_powers_at {T R : Type} [Inhabited T] [CommRing R] (Is : T → R → Prop) (cp : core.marker.Copy T)
    (ad : core.ops.arith.Add T T T) (mu : core.ops.arith.Mul T T T)
    (hadd : ∀ a b x y, Is a x → Is b y → ad.add a b ⦃ r => Is r (x + y) ⦄)
    (hmul : ∀ a b x y, Is a x → Is b y → mu.mul a b ⦃ r => Is r (x * y) ⦄) {zero step : T} {γ : R} (h0 : Is zero 0)
    (hs : Is step γ) {n : ℕ} {p : ℕ → R} (v : Slice T) (hv : Pt Is v.val n p) :
    registered.rounds.by_powers cp ad mu zero step v ⦃ r => Is r (∑ i ∈ range n, γ ^ (i + 1) * p i) ⦄ := by
  have hl : v.len.val = n := by simpa using hv.1
  have hn := hv.1
  unfold registered.rounds.by_powers registered.rounds.by_powers_loop
  refine index_loop _ (fun j s => Is s (∑ i ∈ range j, γ ^ (i + 1) * p (n - j + i))) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · intro j it it' s hj e h
    rw [hl] at hj
    simp only [registered.rounds.by_powers_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨t, ht⟩
    have hp : Is t (p (n - 1 - j.val)) := by rw [ht, show n - 1 - j.val = i2.val by omega]; exact hv.get _
    refine WP.spec_bind (hadd _ _ _ _ h hp) fun t1 h1 => WP.spec_bind (hmul _ _ _ _ h1 hs) fun s1 h2 => ?_
    exact (WP.spec_ok _).2 ⟨s1, rfl, Flat203.horner_step γ p hj ▸ h2⟩
  · intro it it' s e h
    simp only [registered.rounds.by_powers_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨s, rfl, by simpa [hl] using h⟩
theorem fq_by_powers_spec {n : ℕ} {p : ℕ → Fq} {γ : Fq} {step : fq.F} (hs : IsF step γ) (v : Slice fq.F) (hv : Pt IsF v.val n p) :
    registered.rounds.by_powers fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithMulFF
      fq.F.ZERO step v ⦃ r => IsF r (∑ i ∈ range n, γ ^ (i + 1) * p i) ⦄ :=
  by_powers_at IsF _ _ _ (fun _ _ _ _ => fq_add_spec) (fun _ _ _ _ => fq_mul_spec) IsF.zero hs v hv
theorem fp_by_powers_spec {n : ℕ} {p : ℕ → Fp} {γ : Fp} {step : fp.Fp} (hs : IsG step γ) (v : Slice fp.Fp) (hv : Pt IsG v.val n p) :
    registered.rounds.by_powers fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.ZERO step v ⦃ r => IsG r (∑ i ∈ range n, γ ^ (i + 1) * p i) ⦄ :=
  by_powers_at IsG _ _ _ (fun _ _ _ _ => fp_add_spec) (fun _ _ _ _ => fp_mul_spec) IsG.zero hs v hv

/-! ## The weights of columns -/

theorem value_of_row_spec (c : Usize) : keys.value_of_row c ⦃ r =>
    r.1.val = (if c.val < 30 then c.val % 5 else if c.val < 36 then 5 else 6) ∧
      r.2.val = if c.val < 30 then c.val / 5 else if c.val < 36 then c.val - 30 else 0 ⦄ := by
  have hK : mldsa.K.val = 6 := by simp [mldsa.K]
  have hL : mldsa.L.val = 5 := by simp [mldsa.L]
  unfold keys.value_of_row
  step as ⟨i, hi⟩
  split
  · have : c.val < 30 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp [this, ha, hb, hL]
  · have h1 : ¬ c.val < 30 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split
    · have h2 : c.val < 36 := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨z, hz⟩
      simp [h1, h2, hz, hd, hL, hK]
    · have h2 : ¬ c.val < 36 := by scalar_tac
      step as ⟨d, hd⟩
      simp [h1, h2, hd, hL]
theorem RING_COLUMN_BITS_two : registered.rounds.RING_COLUMN_BITS ⦃ r => r.val = 2 ⦄ := by
  have h1 : primes.COEFFICIENT_BITS.val = 8 := by simp [primes.COEFFICIENT_BITS]
  have h2 : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  unfold registered.rounds.RING_COLUMN_BITS
  step as ⟨r, hr⟩
  omega

theorem column_weights_spec (o : Mid Fq Fp) (batch : Array fq.F 7#usize) (point : Slice fq.F) (hb : Pt IsF batch.val 7 o.φ)
    (hp : Pt IsF point.val 2 o.ph) :
    registered.rounds.column_weights batch point ⦃ r => Pt IsF r.val 148 (Pub.foldWeight A o) ⦄ := by
  have h1 := RING_COLUMNS_val
  unfold registered.rounds.column_weights registered.rounds.column_weights_loop
  refine WP.spec_bind (fq_eq_table_spec point hp (by omega)) fun high hh => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec fq.F) => Pt IsF v.val k (Pub.foldWeight A o)) _ _ _ _ (by simp) Pt.nil ?_ ?_
  · intro c it it' v hc e h
    have hv := h.1
    have h4 := hh.1
    simp only [registered.rounds.column_weights_loop.body, e, bind_tc_ok]
    step with RING_COLUMN_BITS_two as ⟨two, htwo⟩
    have hbits : two.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨row, hrow, _⟩
    have hrow' : row.val = c.val / 4 := by rw [hrow, htwo]; exact Nat.shiftRight_eq_div_pow _ 2
    step with value_of_row_spec row as ⟨m, k, hm, hk⟩
    have hm7 : m.val < 7 := by rw [hm]; split_ifs <;> omega
    have hk6 : k.val ≤ dq := by have := dq_range; rw [hk]; split_ifs <;> omega
    step as ⟨f, hf⟩
    step with RING_COLUMN_BITS_two as ⟨two', htwo'⟩
    step with Refine.Flat.one_shl two' (by omega) as ⟨four, h4'⟩
    have h4'' : four.val = 4 := by rw [h4', htwo']; rfl
    step as ⟨i4, hi4⟩
    rw [h4''] at hi4
    step as ⟨f1, hf1⟩
    refine WP.spec_bind (fq_mul_spec (hf ▸ hb.get (by simpa using hm7)) (hf1 ▸ hh.get (by omega))) fun f2 h2 => ?_
    refine WP.spec_bind (times_power_of_x_spec h2 k hk6) fun f3 h3 => ?_
    step as ⟨v', hv'⟩
    refine ⟨v', rfl, hv' ▸ (h.push (y := Pub.foldWeight A o c.val) ?_).congr fun i _ => by rw [Function.update_eq_self]⟩
    convert h3 using 1
    rw [Pub.foldWeight, hi4, hm, hk, hrow']
    split_ifs <;> ring
  · intro it it' v e h
    simp only [registered.rounds.column_weights_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨v, rfl, h1 ▸ h⟩

/-! ## The opened rows under these weights -/

theorem ring_leaf_at {l : registered.Leaf} {q : ℕ → Fq} (hl : ∀ c < 148, l.ring.val[c]!.val < 8380417 ∧ (l.ring.val[c]!.val : Fq) = q c)
    (ws : Slice fq.F) {p : ℕ → Fq} (hp : Pt IsF ws.val 148 p) :
    registered.rounds.plain.ring_leaf l ws ⦃ r => IsF r (∑ c ∈ range 148, p c * q c) ⦄ := by
  have h1 := RING_COLUMNS_val
  have hn := hp.1
  unfold registered.rounds.plain.ring_leaf registered.rounds.plain.ring_leaf_loop
  refine index_loop _ (fun k s => IsF s (∑ c ∈ range k, p c * q c)) _ _ _ _ (by simp) IsF.zero ?_ ?_
  · intro c it it' s hc e h
    simp only [registered.rounds.plain.ring_leaf_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    rw [index_eq l.ring c (by simpa [h1] using hc), bind_tc_ok]
    have hv := hl c.val (by omega)
    refine WP.spec_bind (fq_scale_spec (hf ▸ hp.get (by omega)) _ hv.1) fun f1 h2 => ?_
    refine WP.spec_bind (fq_add_spec h h2) fun s1 h3 => (WP.spec_ok _).2 ⟨s1, rfl, ?_⟩
    rwa [sum_range_succ, ← hv.2]
  · intro it it' s e h
    simp only [registered.rounds.plain.ring_leaf_loop.body, e, bind_tc_ok]
    rw [h1] at h
    exact (WP.spec_ok _).2 ⟨s, rfl, h⟩
theorem ring_leaf_spec {l : registered.Leaf} {w : ℕ → ℕ} (hl : LeafOf l w) (ws : Slice fq.F) {p : ℕ → Fq} (hp : Pt IsF ws.val 148 p) :
    registered.rounds.plain.ring_leaf l ws ⦃ r => IsF r (∑ c ∈ range 148, p c * (field w (23 * c) 23 : Fq)) ⦄ :=
  ring_leaf_at (q := fun c => (field w (23 * c) 23 : Fq))
    (fun c hc => ⟨by rw [hl.1 c hc]; exact Nat.mod_lt _ (by decide), by rw [hl.1 c hc, fq_cast_mod]⟩) ws hp
theorem digest_leaf_at {l : registered.Leaf} {q : ℕ → Fp}
    (hl : ∀ c < 128, l.digest.val[c]!.val < Aggregate.Flat.p ∧ (l.digest.val[c]!.val : Fp) = q c) (ws : Slice fp.Fp) {p : ℕ → Fp}
    (hp : Pt IsG ws.val 64 p) :
    registered.rounds.plain.digest_leaf l ws ⦃ r => IsG r (∑ c ∈ range 64, p c * (q c + B.x * q (64 + c))) ⦄ := by
  have h1 := DIGEST_COLUMNS_val
  have hn := hp.1
  unfold registered.rounds.plain.digest_leaf registered.rounds.plain.digest_leaf_loop
  step as ⟨half, hh⟩
  have hh' : half.val = 64 := by omega
  refine WP.spec_bind (index_loop _ (fun k (s : fp.Fp × fp.Fp) => IsG s.1 (∑ c ∈ range k, p c * q c) ∧
    IsG s.2 (∑ c ∈ range k, p c * q (64 + c))) (fun s => IsG s.1 (∑ c ∈ range 64, p c * q c) ∧
      IsG s.2 (∑ c ∈ range 64, p c * q (64 + c))) _ _ _ (by simp) ⟨IsG.zero, IsG.zero⟩ ?_ ?_) ?_
  · rintro c it it' ⟨s, t⟩ hc e ⟨h, h'⟩
    simp only [registered.rounds.plain.digest_leaf_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    rw [index_eq l.digest c (by simp; omega), bind_tc_ok]
    have hv := hl c.val (by omega)
    have hw := hl (64 + c.val) (by omega)
    have hf' : IsG f (p c.val) := hf ▸ hp.get (by omega)
    refine WP.spec_bind (fp_scale_spec hf' _ hv.1) fun f1 h2 => ?_
    refine WP.spec_bind (fp_add_spec h h2) fun s1 h3 => ?_
    step as ⟨g, hg⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = 64 + c.val := by omega
    rw [index_eq l.digest i2 (by simp; omega), bind_tc_ok, e2]
    refine WP.spec_bind (fp_scale_spec (hg ▸ hp.get (by omega)) _ hw.1) fun f3 h4 => ?_
    refine WP.spec_bind (fp_add_spec h' h4) fun t1 h5 => ?_
    rw [hv.2, ← sum_range_succ fun c => p c * q c] at h3
    rw [hw.2, ← sum_range_succ fun c => p c * q (64 + c)] at h5
    exact (WP.spec_ok _).2 ⟨(s1, t1), rfl, h3, h5⟩
  · rintro it it' ⟨s, t⟩ e h
    simp only [registered.rounds.plain.digest_leaf_loop.body, e, bind_tc_ok]
    rw [hh'] at h
    exact (WP.spec_ok _).2 ⟨(s, t), rfl, h⟩
  · rintro ⟨s, t⟩ ⟨h, h'⟩
    refine WP.spec_bind (times_x_spec h') fun f hf => WP.spec_mono (fp_add_spec h hf) fun r hr => ?_
    have e : ∑ c ∈ range 64, p c * (q c + B.x * q (64 + c)) =
        ∑ c ∈ range 64, p c * q c + B.x * ∑ c ∈ range 64, p c * q (64 + c) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rwa [e]
theorem digest_leaf_spec {l : registered.Leaf} {w : ℕ → ℕ} (hl : LeafOf l w) (ws : Slice fp.Fp) {p : ℕ → Fp}
    (hp : Pt IsG ws.val 64 p) : registered.rounds.plain.digest_leaf l ws ⦃ r => IsG r (∑ c ∈ range 64, p c *
      ((field w (3404 + 41 * c) 41 : Fp) + B.x * (field w (3404 + 41 * (64 + c)) 41 : Fp))) ⦄ :=
  digest_leaf_at (q := fun c => (field w (3404 + 41 * c) 41 : Fp))
    (fun c hc => ⟨by rw [hl.2 c hc]; exact Nat.mod_lt _ (by rw [p_val]; omega), by rw [hl.2 c hc, fp_cast_mod]⟩) ws hp

/-- A loop that pushes one value for each leaf. -/
theorem each_leaf {T R : Type} [Inhabited T] (Is : T → R → Prop) (ls : Slice registered.Leaf) (g : registered.Leaf → Result T)
    (p : ℕ → R) (hg : ∀ i (hi : i < ls.val.length), g ls.val[i] ⦃ r => Is r (p i) ⦄)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hb : ∀ it out, body (it, out) = (do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done out)
      | some i => do let l ← Slice.index_usize ls i; let f ← g l; let out1 ← out.push f; ok (.cont (it', out1)))) :
    loop body (⟨0#usize, ls.len⟩, alloc.vec.Vec.new T) ⦃ r => Pt Is r.val ls.val.length p ⦄ := by
  refine index_loop _ (fun k (v : alloc.vec.Vec T) => Pt Is v.val k p) _ _ _ _ (by simp) Pt.nil ?_ ?_
  · intro i it it' v hi e h
    have hv := h.1
    have hi' : i.val < ls.val.length := by simpa using hi
    have := ls.property
    simp only [hb, e, bind_tc_ok]
    step as ⟨l, hl⟩
    refine WP.spec_bind (hl ▸ hg _ hi') fun f hf => ?_
    step as ⟨v', hv'⟩
    exact ⟨v', rfl, hv' ▸ (h.push hf).congr fun j _ => by rw [Function.update_eq_self]⟩
  · intro it it' v e h
    simp only [hb, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨v, rfl, by simpa using h⟩

variable {P : Pub} {x : Tape.Points Fq Fp} {pl : Flat203.Reg.Places Fq Fp} {f : Flat203.Reg.Folds Fq Fp}
  {places : registered.rounds.Places} {sides : registered.rounds.Sides} {folds : registered.rounds.Folds}

theorem ring_holds_spec (ls : Slice registered.Leaf) (hl : ls.val.length = P.tq ∧ ∀ i (hi : i < ls.val.length), LeafOf ls.val[i] (f.row i))
    (hp : PlacesIs places pl) (hd : RegSidesIs sides P (Flat203.Reg.mid A B P x pl) f)
    (hf : FoldsIs folds P (Flat203.Reg.start A B P (Flat203.Reg.mid A B P x pl)) f) {rows v} (hr : IsF rows v) :
    registered.rounds.ring_holds places sides folds ls rows ⦃ r => ∃ b, r = .Ok b ∧ (b = true ↔ v = f.claim) ⦄ := by
  unfold registered.rounds.ring_holds registered.rounds.plain.ring_leaves registered.rounds.plain.ring_leaves_loop
  refine WP.spec_bind (column_weights_spec (Flat203.Reg.mid A B P x pl) _ _ hp.batch (deref_val _ ▸ hp.ring)) fun ws hw => ?_
  refine WP.spec_bind (each_leaf IsF ls (registered.rounds.plain.ring_leaf · ws.deref) _
    (fun i hi => ring_leaf_spec (hl.2 i hi) _ (deref_val _ ▸ hw)) _ fun _ _ => rfl) fun vs hv => ?_
  refine WP.spec_bind (fq_by_powers_spec hf.steps.1 _ (deref_val _ ▸ hv)) fun s hs => ?_
  refine WP.spec_bind (fq_add_spec hp.claims.1 hs) fun t ht => ?_
  refine WP.spec_bind (fq_add_spec ht hd.records.1) fun cl hc => ?_
  rw [hl.1] at hc
  refine WP.spec_bind (carF_from hf.claim hc) fun z hz => WP.spec_bind (fq_eq_spec hz hr) fun b hb => ?_
  exact (WP.spec_ok _).2 ⟨b, rfl, hb.trans eq_comm⟩
theorem digest_holds_spec (ls : Slice registered.Leaf)
    (hl : ls.val.length = P.tq ∧ ∀ i (hi : i < ls.val.length), LeafOf ls.val[i] (f.row i))
    (hp : PlacesIs places pl) (hd : RegSidesIs sides P (Flat203.Reg.mid A B P x pl) f)
    (hf : FoldsIs folds P (Flat203.Reg.start A B P (Flat203.Reg.mid A B P x pl)) f) {rows v} (hr : IsG rows v) :
    registered.rounds.digest_holds places sides folds ls rows ⦃ r => ∃ b, r = .Ok b ∧ (b = true ↔ v = f.claim') ⦄ := by
  unfold registered.rounds.digest_holds registered.rounds.plain.digest_leaves registered.rounds.plain.digest_leaves_loop
  refine WP.spec_bind (fp_eq_table_spec _ (deref_val _ ▸ hp.digest) (by omega)) fun ws hw => ?_
  refine WP.spec_bind (each_leaf IsG ls (registered.rounds.plain.digest_leaf · ws.deref) _
    (fun i hi => digest_leaf_spec (hl.2 i hi) _ (deref_val _ ▸ hw)) _ fun _ _ => rfl) fun vs hv => ?_
  refine WP.spec_bind (fp_by_powers_spec hf.steps.2 _ (deref_val _ ▸ hv)) fun s hs => ?_
  refine WP.spec_bind (fp_add_spec hp.claims.2 hs) fun t ht => ?_
  refine WP.spec_bind (fp_add_spec ht hd.records.2) fun cl hc => ?_
  rw [hl.1] at hc
  refine WP.spec_bind (carG_from hf.claim' hc) fun z hz => WP.spec_bind (fp_eq_spec hz hr) fun b hb => ?_
  exact (WP.spec_ok _).2 ⟨b, rfl, hb.trans eq_comm⟩

theorem reg_require_spec {R : Type} (rn : run.Runner R) (u : R) (rows : fq.F × fp.Fp) {v v'} (_hP : 1 ≤ P.tq ∧ P.tq ≤ 60)
    (hp : PlacesIs places pl) (hd : RegSidesIs sides P (Flat203.Reg.mid A B P x pl) f)
    (hf : FoldsIs folds P (Flat203.Reg.start A B P (Flat203.Reg.mid A B P x pl)) f) (hr : IsF rows.1 v ∧ IsG rows.2 v') :
    registered.rounds.require rn places sides folds rows u ⦃ r => Decides r (v = f.claim ∧ v' = f.claim') ⦄ := by
  obtain ⟨a, b⟩ := rows
  unfold registered.rounds.require
  refine WP.spec_bind (key_leaves_spec hf.opened) fun ls hl => ?_
  have hl' : ls.deref.val.length = P.tq ∧ ∀ i (hi : i < ls.deref.val.length), LeafOf ls.deref.val[i] (f.row i) := by
    simpa only [deref_val] using hl
  refine WP.spec_bind (ring_holds_spec _ hl' hp hd hf hr.1) ?_
  rintro _ ⟨b₁, rfl, h₁⟩
  refine WP.spec_bind (digest_holds_spec _ hl' hp hd hf hr.2) ?_
  rintro _ ⟨b₂, rfl, h₂⟩
  rw [← h₁, ← h₂]
  cases b₁ <;> cases b₂ <;> simp [paired_eq, need_eq, branch_ok, branch_err, residual_err, Decides]

end Refine.FlatRegistered.Code
