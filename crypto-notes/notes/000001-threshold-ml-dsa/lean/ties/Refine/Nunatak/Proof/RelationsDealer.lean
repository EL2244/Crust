import Refine.Nunatak.Proof.RelationsDealerMath
/-! # The parts of the dealer's proof -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open _root_.Nunatak.Engine.Adder (dealerRel₁ dealerRel₂ carryRel₁ carryRel₂ prodRel₁ prodRel₂ firstTriples stepTriples)
open Classical

variable {side : Side} {words : ℕ} {index carry : Planes} {s : Shares} {L : ℕ → Local (shape side).n} {v : Bool}

/-- The relations of the dealer's proof at each coordinate. -/
abbrev dRels (side : Side) (v : Bool) (L : ℕ → Local (shape side).n) : ℕ → List (List Bit × Bit) :=
  fun c => dealerRels (shape side) v (L c)
theorem dRels_length (c : ℕ) : (dRels side v L c).length = dealtCount side :=
  dealerRels_length v (L c) (shape_bounds side).2.2.2
theorem tgtF_carry {c i e : ℕ} (hi : i < (shape side).n - 1) (he : e < 2) : tgtF (dRels side v L) c (2 * i + e) =
    ((if v then carryRel₂ (L c) i else carryRel₁ (L c) i).1[e]'(by cases v <;> simp [carryRel₁, carryRel₂] <;> omega)) := by
  have bd := shape_bounds side
  have hj : i < (dRels side v L c).length := by rw [dRels_length]; simp [dealtCount]; omega
  unfold tgtF
  rw [dealerRels_slot v (L c) bd.2.2.2 hj he]
  congr 2
  exact dealerRels_carry v (L c) bd.2.2.2 hi hj
theorem tgtL_carry {c i : ℕ} (hi : i < (shape side).n - 1) :
    tgtL (dRels side v L) c i = (if v then carryRel₂ (L c) i else carryRel₁ (L c) i).2 := by
  have bd := shape_bounds side
  have hj : i < (dRels side v L c).length := by rw [dRels_length]; simp [dealtCount]; omega
  unfold tgtL
  rw [dealerRels_const v (L c) bd.2.2.2 hj, dealerRels_carry v (L c) bd.2.2.2 hi hj]
/-- The three targets of the relation of carry i. -/
theorem tgt_carry {c i : ℕ} (hi : i < (shape side).n - 1) :
    tgtF (dRels side v L) c (2 * i) = (if v then (L c).own i + carryAt (L c).half i else (L c).own i) ∧
    tgtF (dRels side v L) c (2 * i + 1) = (if v then (L c).own i else carryAt (L c).half i) ∧
    tgtL (dRels side v L) c i = carryAt (L c).half (i + 1) + (L c).own i * carryAt (L c).half i := by
  have a := tgtF_carry (side := side) (v := v) (L := L) (c := c) hi (e := 0) (by omega)
  have b := tgtF_carry (side := side) (v := v) (L := L) (c := c) hi (e := 1) (by omega)
  have d := tgtL_carry (side := side) (v := v) (L := L) (c := c) hi
  refine ⟨a.trans ?_, b.trans ?_, d.trans ?_⟩ <;> cases v <;> rfl
theorem prodRel_factors (v : Bool) (t : Bit × Bit × Bit) : (prodRelOf v t).1 = if v then [t.2.1, t.1] else [t.1, t.2.1] := by
  cases v <;> rfl
theorem prodRel_const (v : Bool) (t : Bit × Bit × Bit) : (prodRelOf v t).2 = t.2.2 + t.1 * t.2.1 := by
  cases v <;> rfl
/-- The three targets of a product relation at relation r, from the triple. -/
theorem tgt_prod {c r : ℕ} {t : Bit × Bit × Bit} (hr : r < dealtCount side)
    (e : (dRels side v L c)[r]'(by rw [dRels_length]; exact hr) = prodRelOf v t) :
    tgtF (dRels side v L) c (2 * r) = (if v then t.2.1 else t.1) ∧ tgtF (dRels side v L) c (2 * r + 1) = (if v then t.1 else t.2.1) ∧
      tgtL (dRels side v L) c r = t.2.2 + t.1 * t.2.1 := by
  have bd := shape_bounds side
  have hj : r < (dRels side v L c).length := by rw [dRels_length]; exact hr
  have a := dealerRels_slot v (L c) bd.2.2.2 hj (e := 0) (by omega)
  have b := dealerRels_slot v (L c) bd.2.2.2 hj (e := 1) (by omega)
  simp only [e, prodRel_factors] at a b
  refine ⟨?_, ?_, ?_⟩
  · unfold tgtF; rw [show 2 * r = 2 * r + 0 by rfl, a]; cases v <;> rfl
  · unfold tgtF; rw [b]; cases v <;> rfl
  · unfold tgtL; rw [dealerRels_const v (L c) bd.2.2.2 hj]; simp only [e, prodRel_const]

/-- The loop of the carries at word w. -/
theorem carries_spec {w} {P₀ P : nunatak.adder.Part} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (hI : Shaped index (shape side).n words) (hC : Shaped carry (shape side).n words)
    (hL : ∀ c < 64 * words, ∀ i < (shape side).n, bitAt index i c = (L c).own i ∧ bitAt carry i c = carryAt (L c).half i)
    (h : InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w (fun _ => False) (fun _ => False) P)
    (k : Usize) (ek : k.val = (shape side).n - 1) :
    adder.dealer_part_loop0_loop0 ⟨0#usize, k⟩ index.words index.data carry v P wu ⦃ Q =>
      InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w (· < 2 * ((shape side).n - 1))
        (· < (shape side).n - 1) Q ⦄ := by
  have bd := shape_bounds side
  unfold adder.dealer_part_loop0_loop0
  refine index_loop _ (fun j (Q : nunatak.adder.Part) => InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words
    P₀ w (· < 2 * j) (· < j) Q) _ _ k P (by simp) (h.mono (fun _ => by simp) fun _ => by simp) ?_ ?_
  · intro i it it' Q hi e hQ
    have hi' : i.val < (shape side).n - 1 := ek ▸ hi
    simp only [adder.dealer_part_loop0_loop0.body, e, bind_tc_ok]
    have ix : ({ words := index.words, data := index.data } : Planes) = index := rfl
    rw [ix]
    step with planes_get_spec hI i wu (by omega) (ew ▸ hw') as ⟨x, ex⟩
    step with planes_get_spec hC i wu (by omega) (ew ▸ hw') as ⟨kc, ekc⟩
    have bx (t : ℕ) (ht : t < 64) : bit x.val t = (L (64 * w + t)).own i.val := by
      rw [ex, ew, ← at_pair _ _ _ ht]; exact (hL _ (by omega) _ (by omega)).1
    have bk (t : ℕ) (ht : t < 64) : bit kc.val t = carryAt (L (64 * w + t)).half i.val := by
      rw [ekc, ew, ← at_pair _ _ _ ht]; exact (hL _ (by omega) _ (by omega)).2
    have big := usize_big
    have cnt : (shape side).n - 1 ≤ dealtCount side := by simp [dealtCount]; omega
    have tg (t : ℕ) := tgt_carry (side := side) (v := v) (L := L) (c := 64 * w + t) hi'
    split
    · rename_i hv
      step as ⟨i1, ei1⟩
      step as ⟨i2, ei2⟩
      step with hQ.setF hw' i1 i2 (by omega) (fun t ht => by
        rw [ei2, bit_xor, bx t ht, bk t ht, ei1, (tg t).1, if_pos hv]) wu ew as ⟨Q1, q1⟩
      step as ⟨i3, ei3⟩
      step as ⟨i4, ei4⟩
      step with q1.setF hw' i4 x (by omega) (fun t ht => by
        rw [bx t ht, ei4, ei3, (tg t).2.1, if_pos hv]) wu ew as ⟨Q2, q2⟩
      step as ⟨j1, ej1⟩
      step with planes_get_spec hC j1 wu (by omega) (ew ▸ hw') as ⟨y, ey⟩
      step as ⟨y1, ey1⟩
      step as ⟨y2, ey2⟩
      step with q2.setL hw' i y2 (by omega) (fun t ht => by
        rw [ey2, bit_xor, ey1, bit_and, bx t ht, bk t ht, ey, ej1, ew, ← at_pair _ _ _ ht,
          (hL _ (by omega) _ (by omega)).2, (tg t).2.2]) wu ew as ⟨Q3, q3⟩
      refine ⟨_, rfl, q3.mono (fun s => ?_) (fun j => ?_)⟩
      · simp only [ei1, ei4, ei3]; omega
      · omega
    · rename_i hv
      step as ⟨i1, ei1⟩
      step with hQ.setF hw' i1 x (by omega) (fun t ht => by
        rw [bx t ht, ei1, (tg t).1, if_neg hv]) wu ew as ⟨Q1, q1⟩
      step as ⟨i3, ei3⟩
      step as ⟨i4, ei4⟩
      step with q1.setF hw' i4 kc (by omega) (fun t ht => by
        rw [bk t ht, ei4, ei3, (tg t).2.1, if_neg hv]) wu ew as ⟨Q2, q2⟩
      step as ⟨j1, ej1⟩
      step with planes_get_spec hC j1 wu (by omega) (ew ▸ hw') as ⟨y, ey⟩
      step as ⟨y1, ey1⟩
      step as ⟨y2, ey2⟩
      step with q2.setL hw' i y2 (by omega) (fun t ht => by
        rw [ey2, bit_xor, ey1, bit_and, bx t ht, bk t ht, ey, ej1, ew, ← at_pair _ _ _ ht,
          (hL _ (by omega) _ (by omega)).2, (tg t).2.2]) wu ew as ⟨Q3, q3⟩
      refine ⟨_, rfl, q3.mono (fun s => ?_) (fun j => ?_)⟩
      · simp only [ei1, ei4, ei3]; omega
      · omega
  · intro it it' Q e hQ
    simp only [adder.dealer_part_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ek ▸ hQ⟩

/-- The targets of the product relations of the first digit and of the binary steps. -/
theorem tgt_first {c q : ℕ} (hq : q < 4) :
    let T := (firstTriples (L c) 3)[q]'(by simp [firstTriples_three]; omega)
    tgtF (dRels side v L) c (2 * ((shape side).n - 1 + q)) = (if v then T.2.1 else T.1) ∧
      tgtF (dRels side v L) c (2 * ((shape side).n - 1 + q) + 1) = (if v then T.1 else T.2.1) ∧
      tgtL (dRels side v L) c ((shape side).n - 1 + q) = T.2.2 + T.1 * T.2.1 := by
  have bd := shape_bounds side
  have hr : (shape side).n - 1 + q < dealtCount side := by simp [dealtCount]; omega
  exact tgt_prod hr (dealerRels_first v (L c) bd.2.2.2 hq _)
theorem tgt_step {c q : ℕ} (hq : q < (shape side).b - 3) :
    tgtF (dRels side v L) c (2 * ((shape side).n + 3 + q)) =
        (if v then (L c).a (3 + q) else maskAt (L c).half (3 + q)) ∧
      tgtF (dRels side v L) c (2 * ((shape side).n + 3 + q) + 1) =
        (if v then maskAt (L c).half (3 + q) else (L c).a (3 + q)) ∧
      tgtL (dRels side v L) c ((shape side).n + 3 + q) =
        prodAt (L c).half (3 + q) + maskAt (L c).half (3 + q) * (L c).a (3 + q) := by
  have bd := shape_bounds side
  have hr : (shape side).n + 3 + q < dealtCount side := by simp [dealtCount]; omega
  exact tgt_prod hr (dealerRels_step v (L c) bd.2.2.2 hq _ (by omega))

/-- A product relation of the dealer's proof at relation r. -/
theorem dealer_prod {w} {P₀ P : nunatak.adder.Part} {dF dL : ℕ → Prop} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (h : InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w dF dL P) (r : Usize)
    (hr : r.val < dealtCount side) (y z x : U64) (T : ℕ → Bit × Bit × Bit)
    (hy : ∀ t < 64, bit y.val t = (T (64 * w + t)).1) (hz : ∀ t < 64, bit z.val t = (T (64 * w + t)).2.1)
    (hx : ∀ t < 64, bit x.val t = (T (64 * w + t)).2.2)
    (hT : ∀ t < 64, tgtF (dRels side v L) (64 * w + t) (2 * r.val) = (if v then (T (64 * w + t)).2.1 else (T (64 * w + t)).1) ∧
      tgtF (dRels side v L) (64 * w + t) (2 * r.val + 1) = (if v then (T (64 * w + t)).1 else (T (64 * w + t)).2.1) ∧
      tgtL (dRels side v L) (64 * w + t) r.val = (T (64 * w + t)).2.2 + (T (64 * w + t)).1 * (T (64 * w + t)).2.1) :
    adder.product_relation P r wu y z x v ⦃ Q => InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w
      (fun s => dF s ∨ s = 2 * r.val ∨ s = 2 * r.val + 1) (fun j => dL j ∨ j = r.val) Q ⦄ := by
  have bd := shape_bounds side
  exact product_relation_in h hw' r wu ew y z x v (by omega) (by simp [dealtCount]; omega) hr
    (fun t => (T (64 * w + t)).1) (fun t => (T (64 * w + t)).2.1) (fun t => (T (64 * w + t)).2.2) hy hz hx hT

/-- The loop of the binary steps' products at word w. -/
theorem steps_spec {w} {P₀ P : nunatak.adder.Part} (hw' : w < words) (wu : Usize) (ew : wu.val = w)
    (hS : HoldsLocal side words L s)
    (h : InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w (· < 2 * ((shape side).n + 3))
      (· < (shape side).n + 3) P) (at' : Usize) (eat : at'.val = (shape side).n - 1) (bu : Usize) (eb : bu.val = (shape side).b) :
    adder.dealer_part_loop0_loop1 ⟨3#usize, bu⟩ s.mask s.masked v P wu at' s.a ⦃ Q =>
      InWord (dRels side v L) (2 * dealtCount side) (dealtCount side) words P₀ w (· < 2 * dealtCount side)
        (· < dealtCount side) Q ⦄ := by
  have bd := shape_bounds side
  obtain ⟨s1, s2, s3, s4, hS⟩ := hS
  unfold adder.dealer_part_loop0_loop1
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => 3 ≤ k ∧ InWord (dRels side v L) (2 * dealtCount side)
    (dealtCount side) words P₀ w (· < 2 * ((shape side).n + k)) (· < (shape side).n + k) Q) _ _ bu P
    (by simp; omega) ⟨le_rfl, h⟩ ?_ ?_
  · rintro i it it' Q hi e ⟨h3, hQ⟩
    have hi' : i.val < (shape side).b := eb ▸ hi
    simp only [adder.dealer_part_loop0_loop1.body, e, bind_tc_ok]
    step with planes_get_spec s3 i wu hi' (ew ▸ hw') as ⟨m, em⟩
    step with planes_get_spec s4 i wu hi' (ew ▸ hw') as ⟨x, ex⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step with planes_get_spec s1 i wu (by omega) (ew ▸ hw') as ⟨y, ey⟩
    have q : i.val - 3 < (shape side).b - 3 := by omega
    have er : i3.val = (shape side).n + 3 + (i.val - 3) := by omega
    step with dealer_prod hw' wu ew hQ i3 (by simp [dealtCount]; omega) m y x
      (fun c => (maskAt (L c).half i.val, (L c).a i.val, prodAt (L c).half i.val))
      (fun t ht => by rw [em, ew, ← at_pair _ _ _ ht]; exact ((hS _ (by omega)).2.2 _ h3 hi').1)
      (fun t ht => by rw [ey, ew, ← at_pair _ _ _ ht]; exact (hS _ (by omega)).1 _ (by omega))
      (fun t ht => by rw [ex, ew, ← at_pair _ _ _ ht]; exact ((hS _ (by omega)).2.2 _ h3 hi').2)
      (fun t ht => by
        have := tgt_step (side := side) (v := v) (L := L) (c := 64 * w + t) q
        rw [show 3 + (i.val - 3) = i.val by omega] at this
        rw [er]; exact this) as ⟨Q', q'⟩
    refine ⟨_, rfl, by omega, q'.mono (fun s => ?_) (fun j => ?_)⟩
    · rw [er]; omega
    · rw [er]; omega
  · rintro it it' Q e ⟨h3, hQ⟩
    simp only [adder.dealer_part_loop0_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, hQ.mono (fun s => ?_) (fun j => ?_)⟩
    · simp only [dealtCount, eb]; omega
    · simp only [dealtCount, eb]; omega

theorem products_dealer (side : Side) : (products side .Dealer).sum = 2 * dealtCount side ∧
    (products side .Dealer).length = dealtCount side := by
  simp [products, List.sum_replicate, mul_comm]
/-- A part whose words all hold their targets holds the relations. -/
theorem Done.isPart {rels : ℕ → List (List Bit × Bit)} {F R : ℕ} {P : nunatak.adder.Part} (h : Done rels F R words words P)
    (hF : (factorsOf (rels 0)).length = F) (hR : (rels 0).length = R) : IsPart P words rels := by
  refine ⟨hF ▸ h.1, hR ▸ h.2.1, fun c hc => ⟨fun s => ?_, fun j => ?_⟩⟩
  · have := (h.2.2 (c / 64) (by omega) (c % 64) (Nat.mod_lt _ (by omega))).1 s
    rw [bitAt_wd, this, if_pos (by omega), Nat.div_add_mod]; rfl
  · have := (h.2.2 (c / 64) (by omega) (c % 64) (Nat.mod_lt _ (by omega))).2 j
    rw [bitAt_wd, this, if_pos (by omega), Nat.div_add_mod]; rfl

theorem dealer_part_spec (side : Side) (words : ℕ) (index carry : Planes) (s : Shares) (L : ℕ → Local (shape side).n)
    (v : Bool) (hw : words < 2 ^ 20) (hI : Shaped index (shape side).n words) (hC : Shaped carry (shape side).n words)
    (hS : HoldsLocal side words L s)
    (hL : ∀ c < 64 * words, ∀ i < (shape side).n, bitAt index i c = (L c).own i ∧ bitAt carry i c = carryAt (L c).half i) :
    adder.dealer_part side index carry s v ⦃ P =>
      IsPart P words fun c => if v then dealerRel₂ (shape side) (L c) else dealerRel₁ (shape side) (L c) ⦄ := by
  have bd := shape_bounds side
  have ew := hI.1
  obtain ⟨pd1, pd2⟩ := products_dealer side
  have hS' := hS
  obtain ⟨s1, s2, s3, s4, hS⟩ := hS
  unfold adder.dealer_part
  step with Part.new_spec side .Dealer index.words (ew ▸ hw) as ⟨P, p1, p2, z1, z2⟩
  rw [pd1, ew] at p1; rw [pd2, ew] at p2
  unfold adder.dealer_part_loop0
  refine index_loop _ (fun k (Q : nunatak.adder.Part) => Done (dRels side v L) (2 * dealtCount side) (dealtCount side) words k Q)
    _ _ _ P (by simp) (Done.start p1 p2 z1 z2) ?_ ?_
  · intro wu it it' Q hwu e hQ
    have hw' : wu.val < words := ew ▸ hwu
    simp only [adder.dealer_part_loop0.body, e, bind_tc_ok]
    step with width_shape as ⟨n1, en1⟩
    step as ⟨i1, ei1⟩
    step with carries_spec (P₀ := Q) hw' wu rfl hI hC hL (hQ.inWord hw') i1 (by omega) as ⟨Q1, q1⟩
    step with width_shape as ⟨n2, en2⟩
    step as ⟨at', eat⟩
    have ga (j : Usize) (hj : j.val < 3) : adder.Planes.get s.a j wu ⦃ y => ∀ t < 64,
        bit y.val t = (L (64 * wu.val + t)).a j.val ⦄ :=
      spec_mono (planes_get_spec s1 j wu (by omega) hw') fun y ey t ht => by
        rw [ey, ← at_pair _ _ _ ht]; exact (hS _ (by omega)).1 _ (by omega)
    have gp (j : Usize) (hj : j.val < 4) : adder.Planes.get s.product j wu ⦃ y => ∀ t < 64,
        bit y.val t = (L (64 * wu.val + t)).half (.first ⟨j.val, hj⟩) ⦄ :=
      spec_mono (planes_get_spec s2 j wu hj hw') fun y ey t ht => by
        rw [ey, ← at_pair _ _ _ ht]; exact (hS _ (by omega)).2.1 ⟨j.val, hj⟩
    have tf0 (t : ℕ) := tgt_first (side := side) (v := v) (L := L) (c := 64 * wu.val + t) (q := 0) (by omega)
    have tf1 (t : ℕ) := tgt_first (side := side) (v := v) (L := L) (c := 64 * wu.val + t) (q := 1) (by omega)
    have tf2 (t : ℕ) := tgt_first (side := side) (v := v) (L := L) (c := 64 * wu.val + t) (q := 2) (by omega)
    have tf3 (t : ℕ) := tgt_first (side := side) (v := v) (L := L) (c := 64 * wu.val + t) (q := 3) (by omega)
    simp only [firstTriples_three, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at tf0 tf1 tf2 tf3
    have eat' : at'.val = (shape side).n - 1 := by omega
    step with ga 0#usize (by simp) as ⟨y0, b0⟩
    step with ga 1#usize (by simp) as ⟨y1, b1⟩
    step with gp 0#usize (by simp) as ⟨y2, b2⟩
    step with dealer_prod hw' wu rfl q1 at' (by simp [dealtCount]; omega) y0 y1 y2
      (fun c => ((L c).a 0, (L c).a 1, (L c).half (.first 0))) b0 b1 b2
      (fun t ht => by rw [eat']; exact tf0 t) as ⟨Q2, q2⟩
    step as ⟨r1, er1⟩
    step with ga 0#usize (by simp) as ⟨y3, b3⟩
    step with ga 2#usize (by simp) as ⟨y4, b4⟩
    step with gp 1#usize (by simp) as ⟨y5, b5⟩
    step with dealer_prod hw' wu rfl q2 r1 (by simp [dealtCount]; omega) y3 y4 y5
      (fun c => ((L c).a 0, (L c).a 2, (L c).half (.first 1))) b3 b4 b5
      (fun t ht => by rw [er1, eat']; exact tf1 t) as ⟨Q3, q3⟩
    step as ⟨r2, er2⟩
    step with ga 1#usize (by simp) as ⟨y6, b6⟩
    step with ga 2#usize (by simp) as ⟨y7, b7⟩
    step with gp 2#usize (by simp) as ⟨y8, b8⟩
    step with dealer_prod hw' wu rfl q3 r2 (by simp [dealtCount]; omega) y6 y7 y8
      (fun c => ((L c).a 1, (L c).a 2, (L c).half (.first 2))) b6 b7 b8
      (fun t ht => by rw [er2, eat']; exact tf2 t) as ⟨Q4, q4⟩
    step as ⟨r3, er3⟩
    step with gp 0#usize (by simp) as ⟨y9, b9⟩
    step with ga 2#usize (by simp) as ⟨y10, b10⟩
    step with gp 3#usize (by simp) as ⟨y11, b11⟩
    step with dealer_prod hw' wu rfl q4 r3 (by simp [dealtCount]; omega) y9 y10 y11
      (fun c => ((L c).half (.first 0), (L c).a 2, (L c).half (.first 3))) b9 b10 b11
      (fun t ht => by rw [er3, eat']; exact tf3 t) as ⟨Q5, q5⟩
    step with precision_shape as ⟨bu, ebu⟩
    step with steps_spec hw' wu rfl hS' (q5.mono (fun x => by rw [er3, er2, er1, eat']; omega)
      (fun j => by rw [er3, er2, er1, eat']; omega)) at' eat' bu ebu as ⟨Q6, q6⟩
    refine ⟨_, rfl, InWord.done hQ hw' (q6.all (fun c x hx => ?_) (fun c j hj => ?_))⟩
    · exact dealerRels_beyondF v (L c) bd.2.2.2 (by simp [dealtCount] at hx ⊢; omega)
    · exact dealerRels_beyondL v (L c) bd.2.2.2 (by simp [dealtCount] at hj ⊢; omega)
  · intro it it' Q e hQ
    simp only [adder.dealer_part_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, (ew ▸ hQ).isPart ?_ ?_⟩
    · show (factorsOf (dealerRels (shape side) v (L 0))).length = _
      rw [factorsOf_length, dealerRels_two v _ bd.2.2.2, List.sum_replicate, dealtCount]; simp [mul_comm]
    · show (dealerRels (shape side) v (L 0)).length = _
      rw [dealerRels_length v _ bd.2.2.2, dealtCount]

end Refine.Nunatak
