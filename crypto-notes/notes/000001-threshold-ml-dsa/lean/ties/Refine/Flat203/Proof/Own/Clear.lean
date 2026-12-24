import Refine.Flat203.Proof.Same.Sides
import Refine.Flat203.Proof.Own.Ball
import Refine.Flat203.Proof.Three
/-! # The public sums and the sides of the half form -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Half (challenge high)
open Aggregate.Flat (eqR)
open Rust (index_loop usize_big)
variable [X : Ext] {H : Aggregate.Half.Data} {x : Points Fq Fp}

/-- The statement holds the hash values and the w1 from which H reads its public tables. -/
def ClearIs (st : statement.held.Statement) (H : Aggregate.Half.Data) : Prop :=
  st.challenges.length = H.s ∧ st.w1.length = H.s ∧ ∀ j < H.s,
    (∀ u, H.c j u = (challenge (bytes st.challenges.val[j]!.val)).elim 0 (·.toArray.getD u 0)) ∧
      ∀ k u, H.w₁ j k u = high (bytes st.w1.val[j]!.val) k u
/-- Each signer's hash value gives a challenge. -/
def Balls (st : statement.held.Statement) (s : ℕ) : Prop := ∀ j < s, (challenge (bytes st.challenges.val[j]!.val)).isSome

omit X in
theorem poly_at_spec {e : ℕ → Fq} (p : Array U32 256#usize) (hp : ∀ u < 256, (p.val[u]!).val < 8380417) (eq : Slice fq.F)
    (he : Pt IsF eq.val 256 e) : sides.plain.poly_at p eq ⦃ r => IsF r (∑ u ∈ range 256, e u * (p.val[u]!).val) ⦄ := by
  unfold sides.plain.poly_at sides.plain.poly_at_loop
  refine WP.spec_bind (index_loop _ (fun k s => SumIs k s (∑ u ∈ range k, e u * (p.val[u]!).val))
    (fun s => SumIs 256 s (∑ u ∈ range 256, e u * (p.val[u]!).val)) _ _ _ (by simp) SumIs.zero ?_ ?_) fun s hs => reduced_spec hs
  · intro u it it' s hu e' hs
    rw [N_val] at hu
    have := he.1
    have hl : p.val.length = 256 := by simp
    simp only [sides.plain.poly_at_loop.body, e', bind_tc_ok]
    step as ⟨i, hi⟩
    have hi' : i = p.val[u.val]! := by rw [hi, getElem!_pos]
    step as ⟨f, hf⟩
    have hf' : IsF f (e u.val) := hf ▸ he.get (by omega)
    step with add_scaled_spec hs (by omega) i (hi' ▸ hp _ hu) hf' as ⟨s', h⟩
    exact ⟨_, rfl, by rw [sum_range_succ, mul_comm, ← hi']; exact h⟩
  · intro it it' s e' hs
    simp only [sides.plain.poly_at_loop.body, e', bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [N_val] at hs⟩

omit X in
theorem high_bits_at_spec {e : ℕ → Fq} (w : Array U8 768#usize) (eq : Slice fq.F) (he : Pt IsF eq.val 256 e) :
    sides.plain.high_bits_at w eq ⦃ r =>
      IsF r (∑ k ∈ range 6, (∑ u ∈ range 256, e u * high (bytes w.val) k u) * A.x ^ k) ⦄ := by
  unfold sides.plain.high_bits_at sides.plain.high_bits_at_loop
  refine index_loop _ (fun n s => IsF s (∑ k ∈ range n, (∑ u ∈ range 256, e u * high (bytes w.val) k u) * A.x ^ k)) _ _ _ _
    (by simp) IsF.zero ?_ ?_
  · intro k it it' s hk e' hs
    rw [K_val] at hk
    simp only [sides.plain.high_bits_at_loop.body, e', bind_tc_ok]
    step with w1_row_spec w k hk as ⟨a, ha⟩
    step with poly_at_spec a (fun u hu => (ha u hu).1.trans (by decide)) eq he as ⟨f, hf⟩
    step with times_power_of_x_spec hf k (hk.le.trans (by decide)) as ⟨f1, h1⟩
    step with fq_add_spec hs h1 as ⟨s', h2⟩
    refine ⟨_, rfl, h2.1.trans ?_, h2.2⟩
    rw [sum_range_succ _ k.val]
    refine congrArg (_ + · * _) (sum_congr rfl fun u hu => ?_)
    rw [← Int.cast_natCast, (ha u (mem_range.1 hu)).2]
    rfl
  · intro it it' s e' hs
    simp only [sides.plain.high_bits_at_loop.body, e', bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [K_val] at hs⟩

/-- A signer's two terms, if its hash value gives a challenge. -/
def TermIs (o : Option (Array fq.F 2#usize)) (y : Prop × Fq × Fq) : Prop := match o with
  | some v => y.1 ∧ IsF v.val[0]! y.2.1 ∧ IsF v.val[1]! y.2.2
  | none => ¬ y.1

omit X in
theorem shown_at_spec {e : ℕ → Fq} (ct : Array U8 48#usize) (w : Array U8 768#usize) (eq : Slice fq.F)
    (he : Pt IsF eq.val 256 e) : sides.plain.shown_at ct w eq ⦃ o => TermIs o ((challenge (bytes ct.val)).isSome,
      ∑ u ∈ range 256, e u * ((challenge (bytes ct.val)).elim 0 (·.toArray.getD u 0) : ℤ),
      ∑ k ∈ range 6, (∑ u ∈ range 256, e u * high (bytes w.val) k u) * A.x ^ k) ⦄ := by
  unfold sides.plain.shown_at
  refine WP.spec_bind (sample_in_ball_spec ct) fun o ho => ?_
  cases o with
  | none =>
    replace ho : challenge (bytes ct.val) = none := ho
    rw [ho]
    exact (WP.spec_ok _).2 Bool.false_ne_true
  | some c =>
    obtain ⟨a, ha, hc⟩ := ho
    replace ha : challenge (bytes ct.val) = some a := ha
    dsimp only
    step with poly_at_spec c (fun u hu => by have := hc u hu; simp only [Fips204.q] at this; omega) eq he as ⟨f, hf⟩
    step with high_bits_at_spec w eq he as ⟨f1, h1⟩
    rw [ha]
    refine ⟨rfl, ⟨hf.1.trans (sum_congr rfl fun u hu => ?_), hf.2⟩, h1⟩
    rw [← Int.cast_natCast, hc u (mem_range.1 hu), Option.elim_some, Int.emod_def]
    have : ((8380417 : ℕ) : Fq) = 0 := cast_self
    push_cast [Fips204.q] at this ⊢
    rw [this, zero_mul, sub_zero]

omit X in
theorem with_weights_spec {n m : ℕ} {y : ℕ → Prop × Fq × Fq} {p : ℕ → Fq} (terms : Slice (Option (Array fq.F 2#usize)))
    (ht : Pt TermIs terms.val n y) (w : Slice fq.F) (hw : Pt IsF w.val m p) (hn : n ≤ m) :
    sides.plain.with_weights terms w ⦃ o =>
      TermIs o (∀ j < n, (y j).1, ∑ j ∈ range n, p j * (y j).2.1, ∑ j ∈ range n, p j * (y j).2.2) ⦄ := by
  unfold sides.plain.with_weights sides.plain.with_weights_loop
  have hl : terms.len.val = n := by simpa using ht.1
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧
    (∀ j < x.1.start.val, (y j).1) ∧ IsF x.2.1 (∑ j ∈ range x.1.start.val, p j * (y j).2.1) ∧
      IsF x.2.2 (∑ j ∈ range x.1.start.val, p j * (y j).2.2)) _ _ _ ?_ 
    ⟨hl, by simp, by simp, by simpa using IsF.zero, by simpa using IsF.zero⟩
  rintro ⟨it, c, h⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    have := ht.1
    have := hw.1
    simp only [sides.plain.with_weights_loop.body, e, bind_tc_ok]
    step as ⟨t, e3⟩
    have g : TermIs t (y it.start.val) := e3 ▸ ht.get (by omega)
    cases t with
    | none => exact (WP.spec_ok _).2 fun a => g (a _ hi)
    | some v =>
      have hv : v.val.length = 2 := by simp
      dsimp only
      step as ⟨f, ef⟩
      have gf : IsF f (p it.start.val) := ef ▸ hw.get (by omega)
      step as ⟨f1, ef1⟩
      have g1 : IsF f1 (y it.start.val).2.1 := by rw [ef1, ← getElem!_pos]; exact g.2.1
      step with fq_mul_spec gf g1 as ⟨f2, g2⟩
      step with fq_add_spec h4 g2 as ⟨c1, gc⟩
      step as ⟨f3, ef3⟩
      have g3 : IsF f3 (p it.start.val) := ef3 ▸ hw.get (by omega)
      step as ⟨f4, ef4⟩
      have g4 : IsF f4 (y it.start.val).2.2 := by rw [ef4, ← getElem!_pos]; exact g.2.2
      step with fq_mul_spec g3 g4 as ⟨f5, g5⟩
      step with fq_add_spec h5 g5 as ⟨h', gh⟩
      refine ⟨by rw [e2, h1], by omega, fun j hj => ?_, ?_, ?_, by omega⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (e1 ▸ hj) with c | c
        · exact h3 j c
        · exact c ▸ g.1
      · rw [e1, sum_range_succ]; exact gc
      · rw [e1, sum_range_succ]; exact gh
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    simp only [sides.plain.with_weights_loop.body, e, bind_tc_ok]
    rw [show it'.start.val = n by omega] at h3 h4 h5
    exact (WP.spec_ok _).2 ⟨h3, h4, h5⟩

/-- The second public sum, with the rows added under the powers of X. -/
def highSum (H : Aggregate.Half.Data) (x : Points Fq Fp) : Fq :=
  ∑ j ∈ range H.s, eqR H.n x.xs j * ∑ k ∈ range 6, (∑ u ∈ range 256, eqR 8 x.xu u * H.w₁ j k u) * A.x ^ k

theorem clears_half {R : Type} (rn : run.Runner R) (ru : R) {st : statement.held.Statement} (hc : ClearIs st H)
    (hs : H.s ≤ 2 ^ H.n) (hs' : H.s ≤ 1024) : Clears rn ru st H.n x (Balls st H.s) (clearAt H x H.c) (highSum H x) := by
  intro slots xu h1 h2
  unfold primes.held.clear_sums sides.plain.public_side sides.plain.public_side_loop
  have hl : st.w1.len.val = H.s := by simpa using hc.2.1
  refine WP.spec_bind (Pₘ := fun o => TermIs o (Balls st H.s, clearAt H x H.c, highSum H x)) ?_ fun o ho => ?_
  · refine WP.spec_bind (fq_eq_table_spec xu h2 (by omega)) fun eq he => ?_
    refine WP.spec_bind (pushing_loop (R := TermIs) (p := fun j => ((challenge (bytes st.challenges.val[j]!.val)).isSome,
      ∑ u ∈ range 256, eqR 8 x.xu u * ((challenge (bytes st.challenges.val[j]!.val)).elim 0 (·.toArray.getD u 0) : ℤ),
      ∑ k ∈ range 6, (∑ u ∈ range 256, eqR 8 x.xu u * high (bytes st.w1.val[j]!.val) k u) * A.x ^ k)) _ _ _ rfl ?_ ?_)
      fun v hv => ?_
    · intro j it it' v hj e hv
      have := hc.1
      have := hc.2.1
      have := usize_big
      simp only [sides.plain.public_side_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with shown_at_spec a b eq.deref (by simpa using he) as ⟨o, ho⟩
      step as ⟨v', hv'⟩
      refine ⟨o, v', ?_, hv', rfl⟩
      rwa [ha, hb, ← getElem!_pos, ← getElem!_pos] at ho
    · intro it it' v e
      simp [sides.plain.public_side_loop.body, e]
    · rw [hl] at hv
      refine WP.spec_mono (with_weights_spec v.deref (by rw [Rust.deref_val]; exact hv) slots h1 hs) fun o ho => ?_
      rw [clearAt, highSum, sum_congr rfl fun j hj => by simp only [(hc.2.2 j (mem_range.1 hj)).1]; rfl,
        sum_congr (s₁ := range H.s) (f := fun j => _ * ∑ k ∈ range 6, _) rfl fun j hj => by
          simp only [(hc.2.2 j (mem_range.1 hj)).2]; rfl]
      exact ho
  · cases o <;> exact (WP.spec_ok _).2 ho

omit X in
theorem halfWeight_eq (m : ℕ) : halfWeight H x m =
    if m < 5 then seven H.toDigested x m else seven H.toDigested x 6 * A.x ^ (m - 5) := by
  have h32 : (32 : Fq) * algebraMap (ZMod 8380417) Fq 32⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap (ZMod 8380417) Fq), ← map_mul, show (32 : ZMod 8380417) * 32⁻¹ = 1 by decide +kernel, map_one]
  unfold halfWeight
  split
  · rw [seven, if_pos ‹_›]; exact weight_low A _ _ _ _ ‹_›
  · rw [show H.weight Aggregate.Flat3.nine x.rho x.xs x.xu (m + 1) = _ from weight_high A _ _ _ _ (by omega), seven,
      if_neg (by omega), if_neg (by omega), show m + 1 - 6 = m - 5 by omega]
    linear_combination (-(∑ i ∈ range 256, omega x.rho x.xu i) * A.x ^ (m - 5)) * h32

omit X in
theorem highSum_eq : highSum H x = ∑ k ∈ range 6, A.x ^ k * clearAt H x (H.w₁ · k) := by
  simp only [highSum, clearAt, mul_sum (s := range 6), mul_sum (s := range H.s)]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-- The sides of the half form refuse exactly if a hash value gives no challenge. -/
theorem sides_half_spec {R : Type} (rn : run.Runner R) (st : statement.held.Statement) (r : primes.Rounds) (run : R)
    (hst : StIs st true H.toDigested) (hf : st.pin.form = .Half) (hc : ClearIs st H)
    (hr : RoundsIs r H.n 4 true (shownAt B H.toDigested) x) :
    primes.held.sides rn st r run ⦃ o => match o with
      | .Ok sd => Balls st H.s ∧ SidesIs sd true H.toDigested x 11 (halfWeight H x) (halfRing H x)
      | .Err _ => ¬ Balls st H.s ⦄ := by
  refine WP.spec_mono (sides_spec rn run hst hr (clears_half rn run hc hst.few.1 hst.few.2)) fun o ho => ?_
  cases o with
  | Err e => exact ho
  | Ok sd =>
    rw [hf] at ho
    refine ⟨ho.1, ?_⟩
    convert ho.2 using 1
    · rfl
    · exact funext halfWeight_eq
    · have e5 : H.weight Aggregate.Flat3.nine x.rho x.xs x.xu 5 = seven H.toDigested x 5 := by
        rw [seven, if_neg (by omega), if_pos rfl, zero_sub]; exact weight_five A _ _ _ _
      have e (k : ℕ) : halfWeight H x (5 + k) = seven H.toDigested x 6 * A.x ^ k := by
        rw [halfWeight_eq, if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [wantOf, ← halfWeight_eq, halfRing, e5, e, highSum_eq, sum_mul, mul_sum (s := range 6), mul_sub,
        sum_sub_distrib]
      simp only [sum_range_succ, sum_range_zero]
      ring

end Refine.Flat203.Code
