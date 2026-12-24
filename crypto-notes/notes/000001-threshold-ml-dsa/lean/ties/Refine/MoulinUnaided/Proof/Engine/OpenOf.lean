import Refine.MoulinUnaided.Proof.Engine.OpenAdd
/-! # src/engine/openings.rs: from the sums to the claims -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G} {ph : Fin 176 → O}

theorem card_pairs : #D.pairs ≤ 192 := (card_le_univ _).trans (by simp)
theorem card_cts : #D.cts ≤ 176 := (card_le_univ _).trans (by simp)
theorem co_digit_le (l d : ℕ) (p : Fin 192) {i : ℕ} (hi : i < 16384) : |co (digit D l d p) i| ≤ 22 := co_digit l d p hi ▸ dg_le _ _
/-- The sums on limbs fit one auxiliary prime, and a word with a sign. -/
theorem limb_sum_le (f : Fin 192 → ℤ) (h : ∀ p, |f p| ≤ 16384 * (22 * 2 ^ 33)) : |∑ p ∈ D.pairs, f p| ≤ cap 1 ∧ |∑ p ∈ D.pairs, f p| < 2 ^ 63 := by
  have := abs_sum_le D.pairs f card_pairs (by positivity) fun p _ => h p
  exact ⟨this.trans (by rw [cap_one]; norm_num), this.trans_lt (by norm_num)⟩
theorem prods_le (p : Fin 192) (n : ℕ) : |prods (digs D p) (lims D p) n| ≤ 16384 * (22 * 2 ^ 33) :=
  nega_abs_le (fun _ _ => digs_le _ _) (fun _ _ => limb_le _ _ _) (Nat.mod_lt _ (by decide))
theorem hid_le (p : Fin 192) (j : ℕ) : |hid D p j| ≤ 16384 * (22 * 2 ^ 33) :=
  nega_abs_le (x := co _) (fun _ hi => co_digit_le _ _ _ hi) (fun _ _ => limb_le _ _ _) (by decide)
theorem signed_eq {w : U64} {x : ℤ} (h : (w.val : ℤ) ≡ x [ZMOD 2 ^ 64]) (hx : |x| < 2 ^ 63) : signed w = x := by
  have := lt64 w; rw [signed_def, abs_lt] at *; unfold Int.ModEq at h; split_ifs <;> omega
theorem big_eq {w} {x : ℤ} (h : big w ≡ x [ZMOD 2 ^ 192]) (hx : |x| < 2 ^ 150) : big w = x := by
  have := big_range w; rw [abs_lt] at hx; unfold Int.ModEq at h; omega
theorem prods_at (p : Fin 192) {e m i : ℕ} (hm : m < 6) (hi : i < 16384) : prods (digs D p) (lims D p) (6 * 16384 * e + i + 16384 * m) =
    nega 16384 (co (digit D (e / 16) (e / 2 % 8) p)) (limbOf (co (if e % 2 = 0 then both D p else crossed D p)) m) i := by
  rw [prods, show (6 * 16384 * e + i + 16384 * m) / 16384 = 6 * e + m by omega, show (6 * 16384 * e + i + 16384 * m) % 16384 = i by omega]
  refine nega_congr (fun j hj => ?_) (fun j hj => ?_) hi
  · rw [digs, (at_row hj).1, (at_row hj).2, show (6 * e + m) / 12 / 8 = e / 16 by omega, show (6 * e + m) / 12 % 8 = e / 2 % 8 by omega]
  · rw [lims, (at_row hj).1, (at_row hj).2, show (6 * e + m) % 12 % 6 = m by omega,
      if_congr (show (6 * e + m) % 12 < 6 ↔ e % 2 = 0 by omega) rfl rfl]
theorem join_congr (g : ℕ) {f f' : ℕ → ℤ} (h : ∀ m < 6, f m = f' m) : join g f = join g f' := by
  unfold join; split <;> simp only [h _ (by decide : 0 < 6), h _ (by decide : 1 < 6), h _ (by decide : 2 < 6), h _ (by decide : 3 < 6),
    h _ (by decide : 4 < 6), h _ (by decide : 5 < 6)]
/-- The weights of lane l times A, and the public side without its terms in ms. -/
def singles (D : Scene G) (l : ℕ) : O := ∑ k ∈ D.cts, single D l k * D.s.a k
def side0 (D : Scene G) (c : ℕ) : ℤ := co (∑ p ∈ D.pairs, digit D (c / 8) (c % 8) p * D.dot p D.ct D.ct +
  if c % 8 = 0 then ∑ k ∈ D.cts, single D (c / 8) k * D.ct k else 0) 0
theorem side_eq (c : ℕ) : co (D.weigh (c / 8) (c % 8) D.J0 D.ct) 0 = side0 D c -
    co (D.weigh (c / 8) (c % 8) (D.J 0 fun _ => D.Ω 0) fun k => -(D.s.a k * 0)) 0 := by
  rw [weigh_eq, weigh_eq, co_fold_zero, co_fold_zero, side0, ← co_sub]
  simp only [Scene.J0, Scene.J, Scene.dot, Scene.quad, mul_zero, zero_mul, neg_zero, sum_const_zero, ite_self, add_zero, sub_zero, zero_sub,
    mul_neg, sum_neg_distrib, sub_neg_eq_add, mul_add, sum_add_distrib]
  rw [add_right_comm]

variable [X : Ext]
theorem singles_spec {v : alloc.vec.Vec ring.evals.Sums} (hl : v.val.length = 12) (h : ∀ j < 12, ∃ x, SumsAre v.val[j]! 14 2 16384 x ∧
    ∀ i < 16384, x i = ∑ k ∈ D.cts, nega 16384 (mods (D.s.a k) (j % 4)) (co (single D (j / 4) k)) i) {r F} (hr : RowsAre r .Q1 (3 * 16384) F) :
    Openings.of_loop0 v r ⦃ s => ∃ F, RowsAre s .Q1 (3 * 16384) F ∧
      ∀ g < 4, ∀ n < 3 * 16384, F g n = co (singles D (n / 16384)) (n % 16384) % prime g ⦄ := by
  unfold Openings.of_loop0
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec _ × _ => x.1.val.length) (fun x => ∃ j ≤ 12, x.1.val = v.val.take j ∧ ∃ F,
    RowsAre x.2 .Q1 (3 * 16384) F ∧ ∀ g < 4, ∀ n < 3 * 16384, j ≤ 4 * (n / 16384) + g → F g n = co (singles D (n / 16384)) (n % 16384) % prime g)
    _ _ _ ?_ ⟨12, le_rfl, (List.take_of_length_le hl.le).symm, F, hr, fun g _ n _ _ => by omega⟩
  rintro ⟨u, s⟩ ⟨j, hj, h1, F, h2, h3⟩
  dsimp only at h1 h2
  unfold Openings.of_loop0.body
  refine spec_bind (alloc.vec.Vec.pop_spec _ u) ?_
  rintro ⟨o, u'⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  rcases j with _ | j
  · obtain rfl : o = none := by simp [e1, h1]
    exact (spec_ok _).2 ⟨F, h2, fun g hg n hn => h3 g hg n hn (Nat.zero_le _)⟩
  have jl : j < v.val.length := by omega
  rw [h1, List.take_add_one, List.getElem?_eq_getElem jl, Option.toList_some] at e1 e2
  rw [List.getLast?_concat, ← getElem!_pos v.val j jl] at e1
  rw [List.dropLast_concat] at e2
  subst e1
  have len : u'.len.val = j := by simp [e2]; omega
  obtain ⟨x, s1, s2⟩ := h j (by omega)
  refine spec_bind (div_is (d := 4) rfl (by decide)) fun l el => spec_bind (rem_is (d := 4) rfl (by decide)) fun g eg => ?_
  rw [len] at el eg
  have hg : g.val < 4 := by omega
  refine prime_at hg fun p hp => spec_bind (row_mut_spec h2 g (q1 hg)) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
  refine spec_bind (mul_is (n := 16384 * l) (by rw [n_val]) (by omega)) fun a ha => spec_bind (add_is (n := l + 1) rfl (by omega)) fun b hb => ?_
  refine spec_bind (mul_is (n := a + 16384) (by rw [n_val, hb, ha]; ring) (by omega)) fun c hc => ?_
  refine spec_bind (part_mut row hc (by have := r1.1; dsimp only at this; omega)) fun ⟨out, back'⟩ ⟨p1, _, p3⟩ => ?_
  refine spec_bind (sums_residues s1 (by decide) hp out p1) fun w hw => (spec_ok _).2 ⟨⟨j, by omega, e2, _, r2 (back' w)
    (fun n => ((back' w).val[n]!).val) ⟨?_, fun _ _ => rfl⟩, fun g' hg' n hn le => ?_⟩, by simp [e2, h1]; omega⟩ <;>
  have pt := p3 w (fun n y => (y.val : ℤ) = co (singles D (n / 16384)) (n % 16384) % prime g) hw.1 fun i hi => by
    rw [(hw.2 i hi).2 (by
      rw [s2 i hi]
      exact (abs_sum_le _ _ card_cts (by positivity) fun k _ => nega_abs_le (y := co _) (fun _ _ => centred_le _ _) (fun _ hi => uncell_le _ hi) hi).trans
        (le_trans (by norm_num) cap_two)), s2 i hi, ha, (at_row hi).1, (at_row hi).2, singles, co_sum, ← el, ← eg]
    exact Int.ModEq.sum fun k _ => by
      rw [mul_comm, co_mul_one _ _ hi]; exact nega_modEq (fun _ _ => bmod_modEq _ _) (fun _ _ => .refl _) hi
  · exact pt.1.trans r1.1
  · rw [show g.val - first .Q1 = g.val from rfl, Function.update_apply]
    split_ifs with q
    · subst q
      by_cases z : n / 16384 = l
      · exact pt.2.1 n (by omega) (by omega)
      · exact (congrArg (fun y : U64 => (y.val : ℤ)) (pt.2.2 n (by omega))).trans ((r1.2 n hn).trans (h3 _ hg n hn (by omega)))
    · exact h3 g' hg' n hn (by omega)
theorem map_row {sg F} (hs : RowsAre sg .Q1 (3 * 16384) F)
    (hF : ∀ g < 4, ∀ n < 3 * 16384, F g n = co (singles D (n / 16384)) (n % 16384) % prime g) {lm : alloc.vec.Vec U64}
    (ll : lm.val.length = 16384 * 288) (hl : ∀ n < 16384 * 288, signed lm.val[n]! = ∑ p ∈ D.pairs, prods (digs D p) (lims D p) n)
    {x : alloc.vec.Vec U64} (hx : x.val.length = 16384) {g e l : Usize} (hg : g.val < 4) (he : e.val < 48) (el : l.val = e.val / 16)
    {b : Bool} (hb : b = true ↔ e.val % 16 = 1) : Openings.of_loop1_loop0_loop0 ⟨0#usize, ring.N⟩ sg lm x g e l b ⦃ r =>
      Words r.val 16384 fun i => co (mapAt D e) i % prime g ⦄ := by
  unfold Openings.of_loop1_loop0_loop0
  refine cells (fun v : alloc.vec.Vec U64 => v.val) (fun _ => True) (fun i w => (w.val : ℤ) = co (mapAt D e) i % prime g) _ _ _ _ trivial
    (fun i it it' v hi ex _ hv _ => ?_) (by rw [n_val, hx]) fun it it' v ex _ hp => ?_
  · rw [n_val] at hi
    simp only [Openings.of_loop1_loop0_loop0.body, ex, bind_tc_ok, secret_deref]
    refine spec_bind (Pₘ := fun s => (s.val : ℤ) = co (if e.val % 16 = 1 then singles D (e / 16) else 0) i % prime g)
      (ite_spec (fun q => ?_) fun q => (spec_ok _).2 (by rw [if_neg (mt hb.2 q), co_zero]; rfl)) fun s hs' => prime_at hg fun p hp => ?_
    · refine spec_bind (row_spec hs g (q1 hg)) fun row hrow => spec_bind (mul_is (n := 16384 * l) (by rw [n_val]) (by omega)) fun a ha => ?_
      refine spec_bind (add_is (n := 16384 * l + i) (by rw [ha]) (by omega)) fun c hc => spec_mono (At.slice row (by rw [hrow.1]; omega)) fun w hw => ?_
      rw [hw, hrow.2 c (by omega), if_pos (hb.1 q), ← el]
      exact (hF g hg c (by omega)).trans (by rw [hc, (at_row hi).1, (at_row hi).2])
    refine spec_bind (mul_is (n := 6 * 16384) (by rw [limbs_val, n_val]) (by decide)) fun a ha => ?_
    refine spec_bind (mul_is (n := 6 * 16384 * e) (by rw [ha]) (by omega)) fun a1 h1 => ?_
    refine spec_bind (add_is (n := 6 * 16384 * e + i) (by rw [h1]) (by omega)) fun a2 h2 => ?_
    refine spec_bind (unlimb_spec hg (by rw [deref_val, ll, n_val]; omega) (by rw [deref_val, ll]; decide) (by rw [n_val]; decide)) fun u hu => ?_
    refine spec_bind (prime_add hp u s (word_lt hu) (word_lt hs')) fun w hw => spec_bind (At.vec_cell v (by omega)) fun ⟨_, back⟩ ⟨_, eb⟩ =>
      (spec_ok _).2 ⟨_, w, rfl, trivial, eb w, ?_⟩
    rw [hw, hu, hs', ← Int.add_emod, mapAt, co_add, co_sum, deref_val, n_val, h2, join_congr g fun m hm => (hl _ (by omega)).trans
      (sum_congr rfl fun p _ => prods_at p hm hi), join_sum]
    exact (Int.ModEq.sum fun p _ => join_nega _ _ hg hi).add_right _
  · simp only [Openings.of_loop1_loop0_loop0.body, ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp.1.trans hx, fun i hi => hp.2.1 i (Nat.zero_le _) (by rw [n_val]; omega)⟩
theorem of_spec {T : Totals} {acc} (hm : SumsAre T.maps 14 1 (16384 * 288) acc)
    (ea : ∀ n, acc n = ∑ p ∈ D.pairs, prods (digs D p) (lims D p) n) (hp : Paired T.paired.val fun j => ∑ p ∈ D.pairs, hid D p j)
    (hs : SumsPart D T fun _ => D.cts) (tot) :
    Openings.of T tot ⦃ o => MapsAre D o.maps ∧ Residues o.public .Q1 24 (side0 D) ∧ o.totals = tot ⦄ := by
  unfold Openings.of
  refine spec_bind (mul_is (n := 3 * 16384) (by rw [lanes_val, n_val]) (by decide)) fun a ha => ?_
  refine spec_bind (residues_zero _ a (by omega)) fun z hz => ?_
  refine spec_bind (sums_words hm fun n _ => ea n ▸ (limb_sum_le _ fun p => prods_le p n).1) fun lm hlm => ?_
  refine spec_bind (singles_spec hs.1 (fun j hj => (hs.2.2 j hj).1) (residues_iff.1 (ha ▸ hz))) fun sg ⟨F, s1, s2⟩ => ?_
  refine spec_bind openings_val fun b hb => spec_bind (mul_is (n := 48) (by rw [hb]; rfl) (by decide)) fun b1 h1 => ?_
  refine spec_bind (mul_is (n := 48 * 16384) (by rw [h1, n_val]) (by decide)) fun b2 h2 => spec_bind (residues_zero _ b2 (by omega)) fun mp hmp => ?_
  refine spec_bind openings_val fun c hc => spec_bind (residues_zero _ c (by omega)) fun pb hpb => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun x hx => ?_
  refine spec_bind (Pₘ := fun r => MapsAre D r.1 ∧ Residues r.2 .Q1 24 (side0 D)) ?_ fun ⟨_, _⟩ h => (spec_ok _).2 ⟨h.1, h.2, rfl⟩
  unfold Openings.of_loop1
  refine index_loop _ (fun g (r : _ × _ × alloc.vec.Vec U64) => (∃ F, RowsAre r.1 .Q1 (48 * 16384) F ∧ ∀ g' < g, ∀ n < 48 * 16384,
    F g' n = refl (co (mapAt D (n / 16384))) (n % 16384) % prime g') ∧ (∃ F, RowsAre r.2.1 .Q1 24 F ∧ ∀ g' < g, ∀ c < 24, F g' c = side0 D c % prime g') ∧
    r.2.2.val.length = 16384) _ _ _ _ (by simp) ⟨⟨_, residues_iff.1 (h2 ▸ hmp), by simp⟩, ⟨_, residues_iff.1 (hc ▸ hpb), by simp⟩,
      by rw [hx.1, List.length_replicate, n_val]⟩ ?_ ?_
  · rintro g it it' ⟨m, pu, x⟩ hg e ⟨⟨F1, m1, m2⟩, ⟨F2, u1, u2⟩, hx⟩
    have hg : g.val < 4 := hg
    simp only [Openings.of_loop1.body, e, bind_tc_ok]
    refine spec_bind openings_val fun b hb => spec_bind (mul_is (n := 48) (by rw [hb]; rfl) (by decide)) fun b1 h1 => ?_
    refine spec_bind (Pₘ := fun r => (∃ F, RowsAre r.1 .Q1 (48 * 16384) F ∧ ∀ g' < g.val + 1, ∀ n < 48 * 16384,
      F g' n = refl (co (mapAt D (n / 16384))) (n % 16384) % prime g') ∧ r.2.val.length = 16384) ?_ fun ⟨m', x'⟩ ⟨a1, a2⟩ => ?_
    · unfold Openings.of_loop1_loop0
      refine index_loop _ (fun e (r : _ × alloc.vec.Vec U64) => (∃ F, RowsAre r.1 .Q1 (48 * 16384) F ∧ ∀ g', ∀ n < 48 * 16384,
        g' < g.val ∨ g' = g.val ∧ n < 16384 * e → F g' n = refl (co (mapAt D (n / 16384))) (n % 16384) % prime g') ∧ r.2.val.length = 16384)
        _ _ _ _ (by simp) ⟨⟨F1, m1, fun g' n hn q => m2 g' (by simpa using q) n hn⟩, hx⟩ ?_ ?_
      · rintro k it it' ⟨m, x⟩ hk e ⟨⟨F, m1, m2⟩, hx⟩
        simp only [Openings.of_loop1_loop0.body, e, bind_tc_ok]
        refine spec_bind (mul_is (n := 16) (by rw [digits_val]; rfl) (by decide)) fun c hc => spec_bind (div_is hc (by decide)) fun l el => ?_
        refine spec_bind (mul_is (n := 16) (by rw [digits_val]; rfl) (by decide)) fun c' hc' => spec_bind (rem_is hc' (by decide)) fun r er => ?_
        refine spec_bind (map_row s1 s2 hlm.1 (fun n hn => (hlm.2 n hn).trans (ea n)) hx hg (by omega) el
          (by rw [decide_eq_true_eq, UScalar.eq_equiv, er]; rfl)) fun y hy => spec_bind (row_mut_spec m1 g (q1 hg)) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
        refine spec_bind (mul_is (n := 16384 * k) (by rw [n_val]) (by omega)) fun a ha => spec_bind (add_is (n := k + 1) rfl (by omega)) fun b hb => ?_
        refine spec_bind (mul_is (n := a + 16384) (by rw [n_val, hb, ha]; ring) (by omega)) fun c hc => ?_
        refine spec_bind (part_mut row hc (by have := r1.1; dsimp only at this; omega)) fun ⟨out, back'⟩ ⟨p1, _, p3⟩ => ?_
        refine spec_bind (reflect_spec hg (x := y.deref) (by rw [deref_val]; exact hy) p1) fun w hw => ?_
        have pt := p3 w (fun n y => (y.val : ℤ) = refl (co (mapAt D (n / 16384))) (n % 16384) % prime g) hw.1 fun i hi => by
          rw [hw.2 i hi, ha, (at_row hi).1, (at_row hi).2]
        refine (spec_ok _).2 ⟨_, rfl, ⟨_, r2 (back' w) (fun n => ((back' w).val[n]!).val) ⟨pt.1.trans r1.1, fun _ _ => rfl⟩,
          fun g' n hn q => ?_⟩, hy.1⟩
        rw [show g.val - first .Q1 = g.val from rfl, Function.update_apply]
        split_ifs with z
        · subst z
          by_cases z : n < a.val
          · exact (congrArg (fun y : U64 => (y.val : ℤ)) (pt.2.2 n (.inl z))).trans ((r1.2 n hn).trans (m2 _ n hn (by omega)))
          · exact pt.2.1 n (by omega) (by omega)
        · exact m2 g' n hn (by omega)
      · rintro it it' ⟨m, x⟩ e ⟨⟨F, m1, m2⟩, hx⟩
        simp only [Openings.of_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ⟨F, m1, fun g' h n hn => m2 g' n hn (by omega)⟩, hx⟩
    refine spec_bind openings_val fun c hc => ?_
    unfold Openings.of_loop1_loop1
    refine spec_bind (cells_loop id (fun _ => True) _ (g := g) (fun c => side0 D c % prime g) u1 trivial hc
      (fun c it it' s F' hc e _ hF' _ => ?_) fun it it' s e => ?_) fun s' h' => (spec_ok _).2 ⟨_, rfl, a1, ⟨_, h'.2, fun g' h c hc => ?_⟩, a2⟩
    · simp only [Openings.of_loop1_loop1.body, e, bind_tc_ok]
      refine spec_bind (rem_is digits_val (by decide)) fun r er => ?_
      refine spec_bind (Pₘ := fun s => (s.val : ℤ) = co (if c.val % 8 = 0 then ∑ k ∈ D.cts, single D (c / 8) k * D.ct k else 0) 0 % prime g)
        (ite_spec (fun q => prime_at hg fun p hp => ?_) fun q => (spec_ok _).2 ?_) fun s hs' => prime_at hg fun p hp' => ?_
      · refine spec_bind (div_is digits_val (by decide)) fun l el => spec_bind (mul_is (n := 4 * (c / 8)) (by rw [el]; rfl) (by omega)) fun a ha => ?_
        refine spec_bind (add_is (n := 4 * (c / 8) + g) (by rw [ha]) (by omega)) fun j hj => spec_bind (At.vec _ (by rw [hs.2.1]; omega)) fun y hy => ?_
        have ey := hy ▸ (hs.2.2 j (by omega)).2
        refine spec_mono (of_wide_spec hp y (ey ▸ (ones_le _ _).trans_lt (by norm_num))) fun w hw => ?_
        rw [hw, ey, if_pos (by rw [← er, q]; rfl), co_sum]
        exact Int.ModEq.sum fun k _ => by
          rw [one, show j.val / 4 = c / 8 by omega, show j.val % 4 = g by omega, co_mul_one _ _ (by decide)]
          exact nega_modEq (fun _ _ => .refl _) (fun _ _ => Int.mod_modEq _ _) (by decide)
      · rw [if_neg fun z : c.val % 8 = 0 => q (UScalar.eq_of_val_eq (er.trans z)), co_zero]; rfl
      refine spec_bind (mul_is (n := 6 * c) (by rw [limbs_val]) (by omega)) fun a ha => ?_
      refine spec_bind (unlimb_spec hg (by rw [deref_val, hp.1]; simp; omega) (by rw [deref_val, hp.1]; decide) (by decide)) fun u hu => ?_
      refine spec_bind (prime_add hp' u s (word_lt hu) (word_lt hs')) fun w hw => spec_bind (row_mut_spec hF' g (q1 hg)) fun ⟨s2, back⟩ ⟨r1, r2⟩ => ?_
      refine spec_bind (At.slice_set s2 (r1.1 ▸ hc) w) fun s3 h3 => (spec_ok _).2 ⟨_, rfl, trivial, r2 s3 _ (h3 ▸ Words.set r1 hc ?_)⟩
      rw [hw, hu, hs', ← Int.add_emod, side0, co_add, co_sum, deref_val, ha, join_congr g (f' := fun m => ∑ p ∈ D.pairs,
        nega 16384 (co (digit D (c / 8) (c % 8) p)) (limbOf (co (D.dot p D.ct D.ct)) m) 0) fun m hm => ?_, join_sum]
      · exact (Int.ModEq.sum fun p _ => join_nega _ _ hg (by decide)).add_right _
      · rw [show (1#usize).val * m = m from one_mul m, signed_eq (hp.2 _ (by omega)) (limb_sum_le _ fun p => hid_le p _).2]
        exact sum_congr rfl fun p _ => by
          rw [hid, show (6 * c.val + m) / 48 = c / 8 by omega, show (6 * c.val + m) / 6 % 8 = c % 8 by omega, show (6 * c.val + m) % 6 = m by omega]
    · simp only [Openings.of_loop1_loop1.body, e, bind_tc_ok]; rfl
    · rw [Function.update_apply]; split_ifs with z
      exacts [z ▸ rfl, u2 g' (by omega) c hc]
  · rintro it it' ⟨m, pu, x⟩ e ⟨⟨F1, m1, m2⟩, ⟨F2, u1, u2⟩, -⟩
    simp only [Openings.of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1.residues fun g hg n hn => (m2 g hg n hn).trans (by rw [show first .Q1 + g = g from zero_add g]),
      u1.residues fun g hg n hn => (u2 g hg n hn).trans (by rw [show first .Q1 + g = g from zero_add g])⟩
end Refine.MoulinUnaided.Engine.Op
