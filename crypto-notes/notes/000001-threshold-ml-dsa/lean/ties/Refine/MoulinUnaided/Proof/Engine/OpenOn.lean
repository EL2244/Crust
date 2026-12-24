import Refine.MoulinUnaided.Proof.Engine.OpenMath
/-! # src/engine/openings.rs: the claims on values, and the test of the summed claims -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G}

theorem map_bits : MAP_BITS ⦃ b => b.val = 120 ⦄ := by
  unfold MAP_BITS; step as ⟨a, ha⟩; step as ⟨b, hb⟩; scalar_tac
theorem rows_congr {r m n f f'} (h : RowsAre r m n f) (e : ∀ g < count m, ∀ i < n, f g i = f' g i) : RowsAre r m n f' :=
  ⟨h.1, h.2, h.3, fun g hg i hi => (h.4 g hg i hi).trans (e g hg i hi)⟩
theorem Words.set {l : List U64} {n i : ℕ} {x : ℕ → ℤ} (h : Words l n x) (hi : i < n) {w : U64} {z : ℤ} (hw : (w.val : ℤ) = z) :
    Words (l.set i w) n (Function.update x i z) :=
  ⟨by simp [h.1], fun j hj => by
    rw [set_get _ _ _ (h.1 ▸ hi), Function.update_apply]; split_ifs
    exacts [hw, h.2 j hj]⟩
theorem q1 {g : Usize} (h : g.val < 4) : first .Q1 ≤ g.val ∧ g.val < first .Q1 + count .Q1 := ⟨Nat.zero_le _, h⟩
/-- Two elements in a row. -/
def two (x y : O) (n : ℕ) : ℤ := if n < 16384 then co x n else co y (n - 16384)
theorem inner_part (g c a : ℕ) {r : ℕ} (hr : r < 128) (y : O) {b : ℤ} (hy : ∀ j, |co y j| ≤ b) {s : ℤ}
    (e : s = ∑ t ∈ range 128, nega 128 (fun u => Int.bmod (refl (co (mapAt D ((32768 * c + 128 * 128 * a + 128 * u + t) / 16384)))
      ((32768 * c + 128 * 128 * a + 128 * u + t) % 16384)) (prime g)) (fun u => co y (128 * u + t)) r) :
    |s| ≤ 128 * (128 * (2 ^ 49 * b)) ∧ s ≡ -co (mapAt D (2 * c + a) * y) (128 * r) [ZMOD prime g] := by
  subst e
  have := (abs_nonneg _).trans (hy 0)
  refine ⟨abs_sum_le _ _ (n := 128) (card_range _).le (by positivity) fun t _ =>
    nega_abs_le (fun _ _ => centred_le _ _) (fun _ _ => hy _) hr, ?_⟩
  rw [← parts_meet _ _ hr]
  refine Int.ModEq.sum fun t ht => nega_modEq (fun u hu => ?_) (fun _ _ => .refl _) hr
  have := mem_range.1 ht
  rw [show (32768 * c + 128 * 128 * a + 128 * u + t) / 16384 = 2 * c + a by omega,
    show (32768 * c + 128 * 128 * a + 128 * u + t) % 16384 = 128 * u + t by omega]
  exact bmod_modEq _ _
theorem inner_maps (g i : ℕ) {lk sk : O} (b1 : ∀ j, |co lk j| ≤ 2 ^ 57) (b2 : ∀ j, |co sk j| ≤ 2 ^ 21) {s : ℤ}
    (e : s = innerParts 128 32768 (fun n => Int.bmod (refl (co (mapAt D (n / 16384))) (n % 16384)) (prime g)) (two lk sk) i) :
    |s| ≤ cap 2 ∧ s % prime g = coefs 128 (fun c => D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk) fun k => -(D.s.a k * sk)) i % prime g := by
  have hr : i % 128 < 128 := Nat.mod_lt _ (by decide)
  rw [innerParts, show 32768 / (128 * 128) = 2 from rfl, sum_range_succ, sum_range_one] at e
  obtain ⟨s0, m0⟩ := inner_part (D := D) g (i / 128) 0 hr lk b1 (s := _) (sum_congr rfl fun t ht => nega_congr (fun _ _ => rfl)
    (y := fun u => two lk sk (128 * 128 * 0 + 128 * u + t)) (fun u hu => by
      have := mem_range.1 ht; rw [two, if_pos (by omega)]; congr 1; omega) hr)
  obtain ⟨s1, m1⟩ := inner_part (D := D) g (i / 128) 1 hr sk b2 (s := _) (sum_congr rfl fun t ht => nega_congr (fun _ _ => rfl)
    (y := fun u => two lk sk (128 * 128 * 1 + 128 * u + t)) (fun u hu => by
      have := mem_range.1 ht; rw [two, if_neg (by omega)]; exact congrArg _ (by omega)) hr)
  subst e
  refine ⟨(abs_add_le _ _).trans ((add_le_add s0 s1).trans (le_trans (by norm_num) cap_two)), ?_⟩
  rw [coefs, show 16384 / 128 = 128 from rfl, weigh_maps, co_fold _ hr, co_neg, co_add, neg_add]
  exact m0.add m1
theorem bound_ok {n : ℕ} (h : n ≤ 128) : |(19 * 2 ^ 151 * n : ℤ)| < 2 ^ 191 ∧ 0 ≤ (19 * 2 ^ 151 * n : ℤ) ∧ (19 * 2 ^ 151 * n : ℤ) < 2 ^ 190 := by
  have : (19 * 2 ^ 151 * n : ℤ) ≤ 19 * 2 ^ 151 * 128 := by
    have : (n : ℤ) ≤ 128 := by exact_mod_cast h
    linarith
  rw [abs_of_nonneg (by positivity)]
  exact ⟨this.trans_lt (by norm_num), by positivity, this.trans_lt (by norm_num)⟩
theorem centred_q (x : ℤ) : |Int.bmod x (value .Q1)| < 2 ^ 190 := by
  have := bmod_half x (show value .Q1 % 2 = 1 by rw [value_eq.1]; rfl)
  have h : (value .Q1 : ℤ) < 2 ^ 190 := by rw [value_eq.1]; norm_num
  have := abs_nonneg (Int.bmod x (value .Q1))
  linarith
variable [X : Ext]
/-- A loop that writes the cells of row g in turn. -/
theorem cells_loop {σ : Type} (res : σ → ring.residues.Residues) (J : σ → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    {s : σ} {f : ℕ → ℕ → ℤ} {n g : ℕ} (z : ℕ → ℤ) (h : RowsAre (res s) .Q1 n f) (h0 : J s) {b : Usize} (hb : b.val = n)
    (hs : ∀ (c : Usize) it it' s F, c.val < n → nextOf it = ok (some c, it') → J s → RowsAre (res s) .Q1 n F → F g c = f g c →
      body (it, s) ⦃ t => ∃ s', t = cont (it', s') ∧ J s' ∧ RowsAre (res s') .Q1 n (Function.update F g (Function.update (F g) c (z c))) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ s' => J s' ∧ RowsAre (res s') .Q1 n (Function.update f g z) ⦄ := by
  refine index_loop _ (fun k s => J s ∧ RowsAre (res s) .Q1 n (Function.update f g fun c => if c < k then z c else f g c)) _ _ _ _
    (by simp) ⟨h0, by simpa using h⟩ ?_ ?_
  · rintro c it it' s hc e ⟨h1, h2⟩
    refine spec_mono (hs c it it' s _ (hb ▸ hc) e h1 h2 (by simp)) ?_
    rintro _ ⟨s', rfl, j, r⟩
    refine ⟨s', rfl, j, rows_congr r fun g' _ i _ => ?_⟩
    simp only [Function.update_apply]
    split_ifs with q
    · rw [Function.update_apply]
      by_cases e : i = c.val
      · rw [if_pos e, e]; exact (if_pos (by omega)).symm
      · rw [if_neg e]; exact if_congr (by omega) rfl rfl
    · rfl
  · rintro it it' s e ⟨h1, h2⟩
    rw [hd it it' s e]
    refine (spec_ok _).2 ⟨_, rfl, h1, rows_congr h2 fun g' _ i hi => ?_⟩
    simp only [Function.update_apply]
    split_ifs with q
    · exact if_pos (hb ▸ hi)
    · rfl
theorem on_maps {o : Openings} (h : MapsAre D o.maps) {l l' : Slice I64} {lk sk} (hl : Short l.val 1 1 (fun _ => lk) (2 ^ 57))
    (hs : Short l'.val 1 1 (fun _ => sk) (2 ^ 21)) : Openings.on o l l' ⦃ r =>
      Holds r .Q1 128 24 fun c => D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk) fun k => -(D.s.a k * sk) ⦄ := by
  have b1 := abs_co_le (hl.small 0 (by decide)); have b2 := abs_co_le (hs.small 0 (by decide))
  have l1 : l.val.length = 16384 := hl.ints.1
  have l2 : l'.val.length = 16384 := hs.ints.1
  have p2 : primesFor 120 = 2 := rfl
  unfold Openings.on
  refine spec_bind (mul_is (n := 32768) (by rw [n_val]; rfl) (by decide)) fun a _ => ?_
  simp only [secret_new, secret_deref, bind_tc_ok]
  have := usize_big
  refine spec_bind (secret_extend _ (fun _ => rfl) _ l (by simp [l1]; omega)) fun u hu => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ l' (by simp [hu]; omega)) fun u' hu' => spec_bind map_bits fun b hb => ?_
  refine spec_bind (evals_of_parts (w := 128) (n := 32768) (by decide) _ n_val b (by omega) _ (x := two lk sk) ⟨by simp [hu', hu, l1, l2], fun i hi => ?_⟩
    (by decide) fun i _ => ?_) fun ev hev => ?_
  · simp only [deref_val, hu', hu, with_capacity_val, List.nil_append, two]
    split_ifs with c
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l1 ▸ c), ← List.getElem!_eq_getElem?_getD, hl.ints.2 i c, coefs_one _ c]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, l1,
        hs.ints.2 _ (by omega), coefs_one _ (by omega)]
  · simp only [two]; split_ifs
    exacts [(b1 _).trans_lt (by norm_num), (b2 _).trans_lt (by norm_num)]
  refine spec_bind openings_val fun c hc => spec_bind (mul_is (n := 128 * 24) (by rw [hc, base_val]) (by decide)) fun m hm => ?_
  refine spec_bind (residues_zero _ m (by omega)) fun out ho => ?_
  rw [hm] at ho; rw [hb, p2] at hev
  unfold Openings.on_loop
  refine spec_mono (rows_loop (fun g z => ∀ i < 128 * 24, z i = coefs 128 (fun c => D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk)
    fun k => -(D.s.a k * sk)) i % prime g) _ (residues_iff.1 ho) rfl rfl (fun g it it' s F hg e hF _ => ?_) fun it it' s e => ?_) ?_
  · simp only [Openings.on_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind openings_val fun c hc => spec_bind (mul_is (n := 128 * 24) (by rw [hc, base_val]) (by decide)) fun m hm => ?_
    refine spec_bind map_bits fun b hb => spec_bind (sums_zero (e := 7) (by decide) _ base_val b (by omega) m (by rw [hm]; decide)) fun z hz => ?_
    refine spec_bind (centred_row_spec h g 0#usize o.maps.len hg (by rw [h.len, show (0#usize).val = 0 from rfl, Nat.zero_add])) fun r hr => spec_bind map_bits fun b' hb' => ?_
    rw [h.len] at hr
    refine spec_bind (evals_of_parts (w := 128) (n := 24 * 32768) (by decide) _ n_val b' (by omega) _ (by simpa using hr) (by decide)
      fun i _ => (centred_le _ _).trans_lt (by norm_num)) fun em hem => ?_
    rw [hb, hm, p2] at hz; rw [hb', p2] at hem
    refine spec_bind (add_inner_spec hz hem hev ⟨le_rfl, le_rfl⟩) fun z' hz' => prime_at hg.2 fun p hp => ?_
    refine spec_bind (row_mut_spec hF g hg) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
    refine spec_bind (sums_residues hz' (by decide) hp row r1.1) fun w hw => (spec_ok _).2
      ⟨_, fun i => (w.val[i]!).val, rfl, r2 w _ ⟨hw.1, fun _ _ => rfl⟩, fun i hi => ?_⟩
    obtain ⟨m1, m2⟩ := inner_maps (D := D) g i (by exact_mod_cast b1) (by exact_mod_cast b2) rfl
    exact ((hw.2 i hi).2 (by simpa using m1)).trans (by simpa [first] using m2)
  · simp only [Openings.on_loop.body, e, bind_tc_ok]; rfl
  · rintro r ⟨F, h1, h2⟩
    exact ⟨h1.residues fun g hg i hi => (h2 g hg i hi).trans (by rw [show first .Q1 + g = g from zero_add g]),
      fun k _ => by rw [weigh_eq]; exact In_fold _⟩
theorem test_sides {o : Openings} {pub t : ℕ → ℤ} (hp : Residues o.public .Q1 24 pub) {tot : ℕ → Fp}
    (ht : o.totals.val.length = 3 ∧ ∀ l < 3, Word o.totals.val[l]! (tot l)) {l : Slice ring.residues.Residues} {cl : ℕ → O}
    (hl : l.val.length = 24 ∧ ∀ c < 24, Holds l.val[c]! .Q1 128 1 fun _ => cl c) (e : ∀ c < 24, t c = Int.bmod (pub c + co (cl c) 0) (value .Q1))
    {n : Usize} (hn : n.val ≤ 128) : Openings.test o l n ⦃ r => Ends (fun _ _ => True) r (check .Openings (∀ k < 3,
      (∀ d < 8, |t (8 * k + d)| ≤ 19 * 2 ^ 151 * n.val) ∧ ((∑ d ∈ range 8, 45 ^ d * t (8 * k + d) : ℤ) : Fp) = tot k)) ⦄ := by
  unfold Openings.test
  simp only [Std.lift, bind_tc_ok, residues_clone]
  refine spec_bind bounds.2.2.2.2.2.1 fun b hb => spec_bind (mul_u64_spec _ _) fun bd hbd => ?_
  have cn : (UScalar.cast .U64 n).val = n.val := cast64 (by omega)
  rw [hb, cn, wrap_eq (bound_ok hn).1] at hbd
  refine spec_bind (Pₘ := fun r => Residues r .Q1 24 fun c => pub c + co (cl c) 0) ?_ fun r hr => ?_
  · unfold Openings.test_loop0
    refine spec_mono (rows_loop (fun g z => ∀ c < 24, z c = (pub c + co (cl c) 0) % prime g) _ (residues_iff.1 hp) rfl rfl
      (fun g it it' s F hg e hF e0 => ?_) fun it it' s e => ?_) ?_
    · simp only [Openings.test_loop0.body, e, bind_tc_ok]
      refine spec_bind openings_val fun m hm => ?_
      unfold Openings.test_loop0_loop0
      refine spec_bind (cells_loop id (fun _ => True) _ (g := g) (fun c => (pub c + co (cl c) 0) % prime g) hF trivial hm
        (fun c it it' s F' hc e _ hF' e1 => ?_) fun it it' s e => ?_) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h'.2, fun _ _ => rfl⟩
      · simp only [Openings.test_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (row_spec hF' g hg) fun row hrow => spec_bind (At.slice row (hrow.1 ▸ hc)) fun x hx => prime_at hg.2 fun p hp => ?_
        refine spec_bind (At.slice l (hl.1 ▸ hc)) fun r hr => spec_bind (row_spec (residues_iff.1 (hr ▸ (hl.2 c hc).res)) g hg) fun u hu => ?_
        refine spec_bind (At.slice u (by rw [hu.1]; simp)) fun y hy => ?_
        have ex : (x.val : ℤ) = pub c % prime g := by
          rw [hx, hrow.2 c hc]; exact e1.trans ((congrFun e0 c).trans (by rw [show first .Q1 + (g - first .Q1) = g from zero_add _]))
        have ey : (y.val : ℤ) = co (cl c) 0 % prime g := by
          rw [hy, show (0#usize).val = 0 from rfl, hu.2 0 (by decide), show first .Q1 + (g - first .Q1) = g from zero_add _]; rfl
        refine spec_bind (prime_add hp x y (word_lt ex) (word_lt ey)) fun w hw => spec_bind (row_mut_spec hF' g hg) fun ⟨s2, back⟩ ⟨r1, r2⟩ => ?_
        refine spec_bind (At.slice_set s2 (r1.1 ▸ hc) w) fun s3 h3 => (spec_ok _).2 ⟨_, rfl, trivial, r2 s3 _ (h3 ▸ Words.set r1 hc ?_)⟩
        rw [hw, ex, ey, ← Int.add_emod]
      · simp only [Openings.test_loop0_loop0.body, e, bind_tc_ok]; rfl
    · simp only [Openings.test_loop0.body, e, bind_tc_ok]; rfl
    · rintro r ⟨F, h1, h2⟩
      exact h1.residues fun g hg i hi => (h2 g hg i hi).trans (by rw [show first .Q1 + g = g from zero_add g])
  unfold Openings.test_loop1
  refine spec_bind (all_loop _ (fun k => (∀ d < 8, |t (8 * k + d)| ≤ 19 * 2 ^ 151 * n.val) ∧
    ((∑ d ∈ range 8, 45 ^ d * t (8 * k + d) : ℤ) : Fp) = tot k) _ _ true (by simp) (fun k it it' x _ hk e' => ?_) fun it it' x e => ?_) fun b hb => ?_
  · rw [lanes_val] at hk
    simp only [Openings.test_loop1.body, e', bind_tc_ok]
    refine spec_bind (Pₘ := fun y => (y.1 = true ↔ x = true ∧ ∀ d < 8, |t (8 * k + d)| ≤ 19 * 2 ^ 151 * n.val) ∧
      Bigs y.2.val 8 fun d => t (8 * k + d)) ?_ ?_
    · unfold Openings.test_loop1_loop0
      refine index_loop _ (fun j (y : Bool × alloc.vec.Vec ring.int192.I192) => (y.1 = true ↔ x = true ∧ ∀ d < j,
        |t (8 * k + d)| ≤ 19 * 2 ^ 151 * n.val) ∧ Bigs y.2.val j fun d => t (8 * k + d)) _ _ _ _ (by simp) ⟨by simp, rfl, by simp⟩ ?_ ?_
      · rintro j it it' ⟨y, v⟩ hj e' ⟨h1, h2⟩
        rw [digits_val] at hj
        simp only [Openings.test_loop1_loop0.body, e', bind_tc_ok]
        refine spec_bind (mul_is (n := 8 * k) (by rw [digits_val]) (by omega)) fun a ha => spec_bind (add_is (n := 8 * k + j) (by rw [ha]) (by omega))
          fun a' ha' => spec_bind (centred_spec hr a' (by omega)) fun w hw => ?_
        rw [ha', ← e _ (by omega)] at hw
        refine spec_bind (push_is v w (by rw [h2.1]; omega)) fun v' hv => spec_bind (At.vec v' (by simp [hv, h2.1])) fun w' hw' => ?_
        rw [hv, bang_push, if_pos h2.1.symm] at hw'
        have lt : |t (8 * k + j)| < 2 ^ 190 := e _ (show 8 * k.val + j.val < 24 by omega) ▸ centred_q _
        refine spec_bind (above_spec _ _ (by rw [hw', hw]; exact lt) (hbd ▸ (bound_ok hn).2)) fun m hm =>
          (spec_ok _).2 ⟨_, rfl, ?_, by simp [hv, h2.1], fun d hd => ?_⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, hm.eq_zero, h1, hw', hw, hbd, not_lt, Nat.forall_lt_succ_right, and_assoc]
        · rw [hv, bang_push, h2.1]
          split_ifs with q
          exacts [q ▸ hw, h2.2 d (by omega)]
      · rintro it it' ⟨y, v⟩ e h
        simp only [Openings.test_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [digits_val] at h⟩
    rintro ⟨y, v⟩ ⟨h1, h2⟩
    refine spec_bind (joined_spec (l := v.deref) (by simpa using h2)) fun f hf => spec_bind (At.vec _ (ht.1 ▸ hk)) fun f' hf' => ?_
    refine spec_bind (of_eq (a := decide (f = f')) rfl) fun b eb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    subst eb
    have w := hf' ▸ ht.2 k hk
    rw [Bool.and_eq_true, h1, decide_eq_true_eq, and_assoc, UScalar.eq_equiv, hf, w, (ZMod.val_injective _).eq_iff]
  · simp only [Openings.test_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [check_is, check]
    refine (spec_ok _).2 ?_
    rw [lanes_val] at hb
    split_ifs with c1 c2 c2
    exacts [trivial, c2 fun k hk => (hb.1 c1).2 k (Nat.zero_le _) hk, c1 (hb.2 ⟨rfl, fun k _ hk => c2 k hk⟩), rfl]
end Refine.MoulinUnaided.Engine.Op
