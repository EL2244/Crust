import Refine.MoulinMajority.Proof.Packed.Signs
open Moulin MoulinMajority MoulinMajority.Packed
/-! # The claims on the roots, and the sums of signs of round 4 -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (RelationsIs Writing Pending PsAre)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Dealt} {p : packed.Packed} {seen : List OpenedRelation}

/-- The two claims on root n. -/
def rootPair (t : MoulinMajority.Task G) (n : ℕ) : List Pending := let β := given t false 3 n
  [⟨[(plainValue t n - β, plainValue t n + β)], 0, 0⟩, ⟨[(given t false 3 (roots t + n), β)], -1, 0⟩]
theorem roots_spec (S : Signed p t v) (γ : ℕ → Broadcast G) : p.roots ⦃ p' => ∃ w : coins.Work, p' = { p with work := w } ∧ w.plain = p.work.plain ∧
    w.next.val = rest t false + roots t ∧ RelationsIs w.relations v (seenTo t γ 3) [] false ⦄ := by
  have h := S.layout; have F := h.facts; have m := h.max; have cs := F.counts; have er := h.roots; have sm := h.small
  have kk := Plan.k_le _ F.products.1 F.products.2
  obtain ⟨k, k1, k2⟩ := S.given
  have c3 : (count t false).1 = rest t false + start t 11 + 24 := rfl
  have s4 : roots t ≤ start t 11 := (show roots t = start t 4 by simp [start, zeroed]).trans_le (start_mono t (by omega))
  have e3 : place t false 3 = (count t false).1 := by simp [place, Finset.sum_range_succ, gives_false]
  have q1 := congrArg (·[0]?) h.pieces; have q2 := congrArg (·[1]?) h.pieces
  rw [nats_at (by simp)] at q1 q2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at q1 q2
  have len (n) : ((List.range n).flatMap (rootPair t)).length = 2 * n ∧ (Eng.pairsOf [] ((List.range n).flatMap (rootPair t))).length = 2 * n := by
    induction n with
    | zero => simp [Eng.pairsOf]
    | succ n ih => simp [Eng.pairsOf, List.range_succ, rootPair] at ih ⊢; omega
  unfold packed.Packed.roots packed.Packed.roots_loop
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  have : a.val * b.val ≤ 2048 * 3200 := Nat.mul_le_mul (by rw [ha, q1]; omega) (by rw [hb, q2]; omega)
  step as ⟨c, hc⟩
  refine spec_bind (Eng.with_room_spec c) fun r0 h0 => ?_
  refine spec_bind (Circ.span_loop _ (fun n r => RelationsIs r v [] ((List.range n).flatMap (rootPair t)) false)
    (fun r => RelationsIs r v [] ((List.range (roots t)).flatMap (rootPair t)) false) _ _ _ (by simp) (h0 v)
    (fun n it it' r _ hn e I => ?_) fun it it' r e I => ?_) fun r1 h1 => ?_
  · obtain ⟨l1, l2⟩ := len n.val
    unfold packed.Packed.roots_loop.body
    simp only [e, bind_tc_ok, secret_deref]
    refine spec_bind (h.rest_spec false) fun i hi => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (fps_vec S.plain i1 (by omega)) fun x hx => spec_bind (fps_vec k2 n (by omega)) fun y hy => ?_
    rw [hi1, hi] at hx; rw [← e3] at hy
    refine spec_bind (Circ.sub_spec _ _ _ _ hx hy) fun f hf => spec_bind (Circ.add_spec _ _ _ _ hx hy) fun g hg => ?_
    refine spec_bind (Eng.product_spec I (p := plainValue t n.val - given t false 3 n.val) (q := plainValue t n.val + given t false 3 n.val) hf hg
      (by simp) (by simp only [List.length_append, List.length_nil]; omega)) fun r2 h2 => ?_
    refine spec_bind (Eng.close_spec h2 (vh := 0) (mh := 0) Circ.zero_fp Circ.zero_fp
      (by simp only [List.length_append, List.length_nil, List.length_cons]; omega)) fun r3 h3 => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (fps_vec k2 i2 (by omega)) fun z hz => ?_
    rw [hi2, er, ← e3] at hz
    have l3 : ∀ x : Pending, (Eng.pairsOf [] ((List.range n.val).flatMap (rootPair t) ++ [x])).length = 2 * n.val + x.pairs.length := fun x => by
      rw [← l2]; simp [Eng.pairsOf]
    refine spec_bind (Eng.product_spec h3 (p := given t false 3 (roots t + n.val)) (q := given t false 3 n.val) hz hy
      (by simp) (by simp only [List.length_append, List.length_nil, List.length_cons, l3]; omega)) fun r4 h4 => ?_
    refine spec_bind (Pts.neg_p _ Circ.one_fp) fun u hu => spec_bind (Eng.close_spec h4 (vh := -1) (mh := 0) hu Circ.zero_fp
      (by simp only [List.length_append, List.length_nil, List.length_cons, l3]; omega)) fun r5 h5 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [List.range_succ, rootPair] using h5
  · unfold packed.Packed.roots_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, er ▸ I⟩
  refine spec_bind (Eng.waiting_spec h1) fun ⟨_, r2⟩ ⟨_, h2⟩ => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i3 rfl) fun z hz => ?_
  refine spec_bind (Eng.land_spec h2 z.deref (List.replicate (2 * roots t) 0) ?_ (by rw [(len _).1]; simp)) fun ⟨_, r4⟩ ⟨_, h4⟩ => ?_
  · rw [deref_val, hz.1, h3, er]
    exact ⟨fun x hx => List.eq_of_mem_replicate hx ▸ Circ.zero_fp.1, by rw [List.map_replicate]; exact congrArg _ Circ.zero_fp.2⟩
  refine spec_bind (h.rest_spec false) fun i hi => ?_
  step as ⟨i5, h5⟩
  refine ⟨_, rfl, rfl, by dsimp only; omega, ?_⟩
  convert h4 using 1
  rw [← (len _).1, ← List.map_const', List.zipWith_map_right, List.zipWith_self]
  simp [seenTo, checkedAt, List.map_flatMap, landed, rootPair, Pending.shown]

/-- Claim j of round 4. -/
def sumClaim (t : MoulinMajority.Task G) (j : ℕ) : Relation Affine :=
  let e := j / (44 * polysPerUnit t); let p := inBlock t 1 (e / 3) (j % (44 * polysPerUnit t))
  if 3 * polysPerVector t ≤ j then ⟨[Packed.sign t 2⁻¹ (19 * polysPerVector t + j)], (2⁻¹ : Fp) • 1, false⟩ else if e % 3 = 0 then ⟨signs t Nonce.V p, 0, false⟩
  else if e % 3 = 1 then ⟨(List.range' 14 7).map fun e => Packed.sign t 2⁻¹ (inBlock t 22 e p), (7 / 2 : Fp) • 1, false⟩
  else ⟨[Packed.sign t 1 (inBlock t 22 21 p)], 0, false⟩
theorem claims_four (t : MoulinMajority.Task G) : claimsAt t 4 = (List.range (zeroed t 4)).map (sumClaim t) := rfl
theorem sum_spec (S : Signed p t v) {first : ℕ} {l : List (Relation Affine)} (W : WorkAt t v seen [] first p.work l)
    (hm : first + l.length < start t 11) (room : (Eng.pairsOf seen []).length + seen.length + 17 * (l.length + 2) < 2 ^ 32)
    (j : Usize) (hj : j.val < zeroed t 4) :
    p.sum j ⦃ p' => ∃ w, p' = { p with work := w } ∧ WorkAt t v seen [] first w (l ++ [sumClaim t j.val]) ⦄ := by
  have h := S.layout; have F := h.facts; have m := h.max; have := F.c_le; have := F.c_pos; have ec := h.c; have eb := h.b
  have := F.B_le; have := F.T_le; have bb := F.B_blocks
  have pa : hadamard.PALEY.val = 44 := by unfold hadamard.PALEY; rfl
  have sg : dist.SIGNS.val = 14 := law_counts.1
  have bt : dist.BITS.val = 7 := law_counts.2.1
  have z4 : zeroed t 4 = 3 * polysPerVector t + 764 * attemptGroups t := rfl
  have er : roots t = 22 * polysPerVector t + 764 * attemptGroups t := rfl
  have len := pairs_masked (t := t) (seen := seen) [] first W.short
  have lm : ([] ++ masked t first l).length = l.length := by simp [masked]
  have close {r cur} (Wr : Writing r v seen ([] ++ masked t first l) cur false) (hc : cur.length ≤ 16) {x : U64} {y : Affine} (hx : Fp1 x (y v))
      (e : sumClaim t j.val = ⟨cur, y, false⟩) : (do let w ← coins.Work.masked (written p r).work x; ok { written p r with work := w }) ⦃ p' =>
      ∃ w, p' = { p with work := w } ∧ WorkAt t v seen [] first w (l ++ [sumClaim t j.val]) ⦄ := by
    refine spec_bind (masked_spec (w := (written p r).work) h.ok W.plain W.next hm Wr hx (by simp only [List.length_append] at lm ⊢; omega))
      fun w ⟨e1, e2, e3⟩ => (spec_ok _).2 ⟨w, rfl, e1 ▸ W.plain, ?_, ?_, ?_⟩
    · rw [e2]; have := W.next; simp; omega
    · simpa [masked, List.zipIdx_append, e] using e3
    · intro c hc'
      rcases List.mem_append.1 hc' with hc' | hc'
      exacts [W.short c hc', by rw [List.mem_singleton.1 hc', e]; exact hc]
  have : hadamard.PALEY.val * p.l.c.val = 44 * polysPerUnit t := by rw [pa, ec]
  unfold packed.Packed.sum
  step as ⟨b, hb⟩
  replace hb : b.val = 44 * polysPerUnit t := by omega
  step as ⟨i, hi⟩; step as ⟨kind, hk⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  have d1 := Nat.div_add_mod j.val b.val; have d2 := Nat.mod_lt j.val (show 0 < b.val by omega)
  have : b.val * i2.val ≤ b.val * i1.val := Nat.mul_le_mul_left _ (by omega)
  rw [← h1] at d1
  step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨q, hq⟩; step as ⟨i5, h5⟩
  have eq : q.val = inBlock t 1 (j.val / (44 * polysPerUnit t) / 3) (j.val % (44 * polysPerUnit t)) := by
    rw [hq, h3, h4, h2, h1, hb, inBlock, Nat.mod_mod, Nat.div_eq_of_lt (show j.val % (44 * polysPerUnit t) < 44 * polysPerUnit t from hb ▸ d2)]; simp
  rw [hi, hb] at hk
  split
  · step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨f, hf⟩
    refine spec_bind (sign_spec S W.relations hf i7 (by omega) (by simp) (by simp only [List.length_append, List.length_nil] at lm ⊢; omega))
      fun _ ⟨r, e, Wr⟩ => ?_
    subst e
    step as ⟨g, hg⟩
    exact close Wr (show 1 ≤ 16 by decide) (y := (2⁻¹ : Fp) • 1) (Pts.fp1_congr hg (mul_one _).symm)
      (by rw [sumClaim, if_pos (by scalar_tac), h7, h6, eb]; rfl)
  have lt : j.val < 3 * polysPerVector t := by scalar_tac
  have qb : q.val < polysPerVector t := by
    have : i1.val < 3 * (t.attempts / 4) := by rw [h1, hb]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_left_comm, ← bb]; exact lt)
    have : b.val * (i2.val + 1) ≤ b.val * (t.attempts / 4) := Nat.mul_le_mul_left _ (by omega)
    rw [bb, ← hb]; rw [Nat.mul_succ] at this; omega
  split
  · refine spec_bind (signs_spec S W.relations dist.V weights_v q qb (by simp) (by simp only [List.length_append, List.length_nil] at lm ⊢; omega))
      fun _ ⟨r, e, Wr⟩ => ?_
    subst e
    exact close Wr (by simp [signs]) (y := 0) Circ.zero_fp (by rw [sumClaim, if_neg (by omega), if_pos (by scalar_tac), eq]; rfl)
  split
  · step as ⟨i6, h6⟩
    unfold packed.Packed.sum_loop
    refine spec_bind (Circ.span_loop _ (fun k (p' : packed.Packed) => ∃ r, p' = written p r ∧ Writing r v seen ([] ++ masked t first l)
        ((List.range' 14 (k - 14)).map fun e => Packed.sign t 2⁻¹ (inBlock t 22 e q.val)) false)
      (fun p' => ∃ r, p' = written p r ∧ Writing r v seen ([] ++ masked t first l)
        ((List.range' 14 7).map fun e => Packed.sign t 2⁻¹ (inBlock t 22 e q.val)) false) _ _ _ (by omega)
      ⟨_, rfl, by rw [sg]; exact W.relations⟩ (fun e it it' p' e1 e2 ex ⟨r, e3, I⟩ => ?_) fun it it' p' ex ⟨r, e3, I⟩ => ?_) fun _ ⟨r, e, Wr⟩ => ?_
    · subst e3
      unfold packed.Packed.sum_loop.body
      simp only [ex, bind_tc_ok]
      refine spec_bind runs_spec fun n hn => spec_bind (in_block_spec (p := written p r) h n e q (by omega) (by omega) (by omega)) fun x hx => ?_
      have lt := F.inBlock_lt (n := 22) (e := e.val) (by omega) qb
      rw [hn] at hx
      refine spec_bind half_spec fun f hf => spec_bind (sign_spec (p := written p r) ⟨h, S.plain, S.given⟩ I hf x (by omega) (by rw [List.length_map, List.length_range']; omega)
        (by simp only [List.length_append, List.length_nil, List.length_map, List.length_range'] at lm ⊢; omega)) fun _ ⟨r2, e2, W2⟩ =>
        (spec_ok _).2 ⟨_, rfl, r2, e2, ?_⟩
      rw [show e.val + 1 - 14 = e.val - 14 + 1 by omega, List.range'_concat, List.map_append, show 14 + 1 * (e.val - 14) = e.val by omega]
      rwa [hx] at W2
    · unfold packed.Packed.sum_loop.body
      simp only [ex, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r, e3, by rwa [show i6.val - 14 = 7 by omega] at I⟩
    · subst e
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Pts.from_p _ (k := 7) (by
        have := UScalar.hcast_inBounds_spec .I64 dist.BITS (by rw [bt]; scalar_tac)
        simp only [Std.lift, spec_ok, bt] at this; exact this)) fun f hf => spec_bind half_spec fun g hg =>
        spec_bind (Circ.mul_spec _ _ _ _ hg hf) fun y hy => ?_
      exact close Wr (show 7 ≤ 16 by decide) (y := (7 / 2 : Fp) • 1) (Pts.fp1_congr hy (by show _ = (7 / 2 : Fp) * 1; rw [mul_one, div_eq_inv_mul, Int.cast_ofNat]))
        (by rw [sumClaim, if_neg (by omega), if_neg (by scalar_tac), if_pos (by scalar_tac), eq])
  · step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    refine spec_bind (in_block_spec h i8 i7 q (by omega) (by omega) (by omega)) fun x hx => ?_
    have lt := F.inBlock_lt (n := 22) (e := 21) (by omega) qb
    rw [h8, show i7.val = 21 by omega] at hx
    refine spec_bind (sign_spec S W.relations Circ.one_fp x (by omega) (by simp) (by simp only [List.length_append, List.length_nil] at lm ⊢; omega))
      fun _ ⟨r, e, Wr⟩ => ?_
    subst e
    exact close Wr (by simp) (y := 0) Circ.zero_fp (by rw [sumClaim, if_neg (by omega), if_neg (by scalar_tac), if_neg (by scalar_tac), hx, eq]; rfl)
/-- The claims of round 4, under the masks after the roots. -/
theorem sums_spec (S : Signed p t v) (γ : ℕ → Broadcast G) (hn : p.work.next.val = rest t false + roots t)
    (R : RelationsIs p.work.relations v (seenTo t γ 3) [] false) (n : Usize) (e : n.val = zeroed t 4) :
    packed.Packed.fourth_loop ⟨0#usize, n⟩ p ⦃ p' => ∃ w, p' = { p with work := w } ∧
      WorkAt t v (seenTo t γ 3) [] (start t 4) w (claimsAt t 4) ⦄ := by
  have F := S.layout.facts; have := F.B_le; have := F.T_le
  have s4 : start t 4 = roots t := by simp [start, zeroed]
  have z4 : zeroed t 4 = 3 * polysPerVector t + 764 * attemptGroups t := rfl
  have er : roots t = 22 * polysPerVector t + 764 * attemptGroups t := rfl
  have s5 := start_succ t (show 3 ≤ 4 by omega); have s6 := start_mono t (show 4 + 1 ≤ 11 by omega)
  have l1 : (seenTo t γ 3).length = 2 * roots t ∧ (Eng.pairsOf (seenTo t γ 3) []).length = 2 * roots t := by
    simp [Eng.pairsOf, seenTo, checkedAt, landed, List.map_flatMap, List.flatMap_assoc, Nat.mul_comm]
  unfold packed.Packed.fourth_loop
  refine Circ.span_loop _ (fun k (p' : packed.Packed) => ∃ w, p' = { p with work := w } ∧
    WorkAt t v (seenTo t γ 3) [] (start t 4) w ((List.range k).map (sumClaim t))) _ _ _ _ (by simp)
    ⟨_, rfl, S.plain, by simp [hn, s4], by simpa [masked] using R, by simp⟩ (fun j it it' p' _ hj ex ⟨w, e1, I⟩ => ?_) fun it it' p' ex ⟨w, e1, I⟩ => ?_
  · subst e1
    unfold packed.Packed.fourth_loop.body
    simp only [ex, bind_tc_ok]
    refine spec_bind (sum_spec (p := { p with work := w }) ⟨S.layout, I.plain, S.given⟩ I (by simp; omega) (by simp [l1.2, l1.1]; omega) j (by omega))
      fun _ ⟨w', e2, W⟩ => (spec_ok _).2 ⟨_, rfl, w', e2, by rwa [List.range_succ, List.map_append]⟩
  · unfold packed.Packed.fourth_loop.body
    simp only [ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, w, e1, by rwa [claims_four, ← e]⟩
end Refine.Moulin.Packed
