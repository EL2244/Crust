import Refine.SeedEngine.Proof.CheckBits.CrossParts
/-! # The inner products of all pairs of blocks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

/-- The term of place i in the inner product of the blocks m and n. -/
def term (g : check.Groups k.K) (x : Mem) (m n i : ℕ) : K := ∑ l ∈ range 256, wAt g m i * gen ^ l * lAt g x m i l * rAt g x n i l
theorem term_out (g : check.Groups k.K) (x : Mem) (m n : ℕ) {i : ℕ} (h : g.size.val ≤ i) : term g x m n i = 0 := by
  simp [term, wAt, entryAt, h.not_gt]
/-- w, a and b hold the weights and the planes of the D places from t on. -/
def Laid (M D t : ℕ) (g : check.Groups k.K) (x : Mem) (w a b : List k.K) : Prop := ∀ i < D, ∀ m < 8,
  (∀ c < M, elK w[M * (8 * i + m) + c]! = wAt g m (t + i) * zeta M ^ c) ∧
    ∀ l < 256, pt M a (M * (8 * i + m)) l = lAt g x m (t + i) l ∧ pt M b (M * (8 * i + m)) l = rAt g x m (t + i) l
theorem side_div {M : Usize} (hM : Degree M.val) : check.bits.SIDE / M ⦃ D => M.val * D.val = 32 ⦄ := by
  have h0 : 0 < M.val := by rcases hM with h | h | h <;> omega
  step as ⟨D, hD⟩
  rw [hD, check.bits.SIDE]
  rcases hM with h | h | h <;> rw [h] <;> rfl

theorem crossRow_spec (M : Usize) (hM : Degree M.val) {D t : ℕ} (hD : M.val * D = 32) {g : check.Groups k.K} {w a b : Array k.K 256#usize}
    (h : Laid M.val D t g x w.val a.val b.val) (sums : Array k.Wide 64#usize) (left p : Array k.K 32#usize) (m : Usize) (hm : m.val < 8)
    (hl : ∀ i < D, ∀ c < M.val, left.val[M.val * i + c]! = w.val[M.val * (8 * i + m.val) + c]!) :
    check.bits.cross_loop1_loop1_loop1 M ⟨0#usize, 8#usize⟩ sums a b left p m ⦃ r _ => ∀ j < 64, sumK r.val[j]! =
      sumK sums.val[j]! + if j / 8 = m.val then ∑ i ∈ range D, term g x (j / 8) (j % 8) (t + i) else 0 ⦄ := by
  have h0 : 0 < M.val := by rcases hM with h | h | h <;> omega
  unfold check.bits.cross_loop1_loop1_loop1
  refine index_loop _ (fun n r => ∀ j < 64, sumK r.1.val[j]! = sumK sums.val[j]! +
    if j / 8 = m.val ∧ j % 8 < n then ∑ i ∈ range D, term g x (j / 8) (j % 8) (t + i) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' ⟨r, q⟩ hn e I
    have hn : n.val < 8 := hn
    dsimp only at I
    simp only [check.bits.cross_loop1_loop1_loop1.body, e, bind_tc_ok, lift]
    step with side_div hM as ⟨D', hD'⟩
    obtain rfl : D = D'.val := Nat.eq_of_mul_eq_mul_left h0 (hD.trans hD'.symm)
    step with crossProducts_spec M D' hM hD as ⟨q', hq⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨u, back, hu, hb⟩
    step as ⟨v, hv⟩
    have dotv : dot (elsK left.to_slice.val) (elsK q'.to_slice.val) = ∑ i ∈ range D'.val, term g x m.val n.val (t + i) := by
      rw [Gaps.dot_sum (by simp), Array.val_to_slice, Array.val_to_slice, show left.val.length = M.val * D'.val by simp [hD], sum_runs]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have e1 : ∀ c ∈ range M.val, elK left.val[M.val * i + c]! * elK q'.val[M.val * i + c]! =
          wAt g m.val (t + i) * (zeta M.val ^ c * elK q'.val[M.val * i + c]!) := fun c hc => by
        rw [hl i hi c (mem_range.1 hc), (h i hi m.val hm).1 c (mem_range.1 hc), mul_assoc]
      rw [sum_congr rfl e1, ← mul_sum, planes_sum, mul_sum, term]
      refine sum_congr rfl fun l hl => ?_
      have hl := mem_range.1 hl
      rw [hq i hi l, ((h i hi m.val hm).2 l hl).1, ((h i hi n.val hn).2 l hl).2]
      ring
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [hb, Gaps.get_array _ _ (by scalar_tac)]
    split
    · subst j
      have e2 : i2.val / 8 = m.val := by omega
      have e3 : i2.val % 8 = n.val := by omega
      have := I i2.val hj
      rw [if_neg (by omega), add_zero, getElem!_pos r.val _ (by simpa using hj)] at this
      rw [hv, dotv, hu, this, if_pos (by omega), e2, e3]
    · rw [I j hj]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, q⟩ e I
    simp only [check.bits.cross_loop1_loop1_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [I j hj]
    congr 1
    exact if_congr (by simp; omega) rfl rfl

theorem crossRows_spec (M : Usize) (hM : Degree M.val) {D t : ℕ} (hD : M.val * D = 32) {g : check.Groups k.K} {w a b : Array k.K 256#usize}
    (h : Laid M.val D t g x w.val a.val b.val) (sums : Array k.Wide 64#usize) (left p : Array k.K 32#usize) :
    check.bits.cross_loop1_loop1 M ⟨0#usize, 8#usize⟩ sums w a b left p ⦃ r _ _ => ∀ j < 64, sumK r.val[j]! =
      sumK sums.val[j]! + ∑ i ∈ range D, term g x (j / 8) (j % 8) (t + i) ⦄ := by
  have h0 : 0 < M.val := by rcases hM with h | h | h <;> omega
  unfold check.bits.cross_loop1_loop1
  refine index_loop _ (fun m r => ∀ j < 64, sumK r.1.val[j]! = sumK sums.val[j]! +
    if j / 8 < m then ∑ i ∈ range D, term g x (j / 8) (j % 8) (t + i) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' ⟨r, u, q⟩ hm e I
    have hm : m.val < 8 := hm
    dsimp only at I
    simp only [check.bits.cross_loop1_loop1.body, e, bind_tc_ok]
    step with side_div hM as ⟨D', hD'⟩
    obtain rfl : D = D'.val := Nat.eq_of_mul_eq_mul_left h0 (hD.trans hD'.symm)
    step with crossLeft_spec M D' h0 hD as ⟨u', hu⟩
    step with crossRow_spec M hM hD h r u' q m hm hu as ⟨r', q', hr⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [hr j hj, I j hj]
    rcases lt_trichotomy (j / 8) m.val with c | c | c
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg (by omega), if_pos c, if_pos (by omega), add_zero]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  · rintro it it' ⟨r, u, q⟩ e I
    simp only [check.bits.cross_loop1_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [I j hj, if_pos (by simp; omega)]

theorem crossColumns_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (D : Usize) (hD : M.val * D.val = 32) (f : Array k.K 64#usize)
    (hf : ∀ j < 8 * M.val, elK f.val[j]! = zeta M.val ^ (j % M.val)) (w a b : Array k.K 256#usize) (run : Usize) (hr : run.val < 2 ^ 32) :
    check.bits.cross_loop1_loop0 M ⟨0#usize, D⟩ s g.entries g.weights g.size f w a b run
      ⦃ w' a' b' => Laid M.val D.val (D.val * run.val) g x w'.val a'.val b'.val ⦄ := by
  have hd : Degree M.val := hM ▸ hP.degree
  have h0 : 2 ≤ M.val ∧ M.val ≤ 8 := hM ▸ hP.deg_bounds
  have := umax W
  have hD' : D.val ≤ 32 := hD ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hrun : D.val * run.val ≤ 32 * 2 ^ 32 := Nat.mul_le_mul hD' hr.le
  unfold check.bits.cross_loop1_loop0
  refine index_loop _ (fun n r => Laid M.val n (D.val * run.val) g x r.1.val r.2.1.val r.2.2.val) _ _ _ _ (by simp)
    (fun i hi => by simp at hi) ?_ ?_
  · rintro i it it' ⟨w, a, b⟩ hi e I
    dsimp only at I
    obtain ⟨b1, -⟩ := eight_le (m := 0) hD hi (by norm_num)
    have b4 : M.val * (i.val + 1) = M.val * i.val + M.val := Nat.mul_succ ..
    simp only [check.bits.cross_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i2, h2⟩
    have b5 : i2.val * i.val = 8 * (M.val * i.val) := by rw [h2, Nat.mul_assoc]
    step as ⟨t, ht⟩
    rw [b5] at ht
    step with side_div hd as ⟨D', hD'⟩
    obtain rfl : D = D' := UScalar.eq_of_val_eq (Nat.eq_of_mul_eq_mul_left (by omega) (hD.trans hD'.symm))
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨w1, bw, hw1, lw, hbw⟩
    step as ⟨a1, ba, ha1, la, hba⟩
    step as ⟨b1', bb, hb1, lb, hbb⟩
    have lw : w1.val.length = 256 - t.val := lw
    have la : a1.val.length = 256 - t.val := la
    have lb : b1'.val.length = 256 - t.val := lb
    refine spec_bind (column_spec W hP hs M hM g hg i5 f.to_slice w1 a1 b1' (by simp; omega) (by omega) (by omega) (by omega)) ?_
    rintro ⟨w2, a2, b2⟩ ⟨⟨l1, l2, l3⟩, -, hc⟩
    refine (spec_ok _).2 ⟨_, rfl, fun j hj m hm => ?_⟩
    dsimp only at *
    rw [hbw, hba, hbb]
    have e8 : M.val * (8 * j + m) = 8 * (M.val * j) + M.val * m := by ring
    have mid : ∀ (u v : List k.K), u.length = 256 → v.length = 256 - t.val → ∀ c < M.val,
        (u.setSlice! t.val v)[8 * (M.val * i.val) + M.val * m + c]! = v[M.val * m + c]! := fun u v hu hv c hc => by
      have := place_lt hm hc
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
      congr 1; omega
    have low : j < i.val → ∀ (u v : List k.K), ∀ c < M.val,
        (u.setSlice! t.val v)[M.val * (8 * j + m) + c]! = u[M.val * (8 * j + m) + c]! := fun lt u v c hc => by
      have := place_lt (show 8 * j + m < 8 * i.val by omega) hc
      rw [Nat.mul_left_comm] at this
      exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
    by_cases c : j = i.val
    · subst j
      rw [e8, ← h4, ← h5]
      refine ⟨fun c hc' => ?_, fun l hl => ?_⟩
      · have := place_lt hm hc'
        rw [mid _ _ (by simp) (by omega) c hc', (hc m hm).1 c hc', Array.val_to_slice, hf _ (by omega), Nat.mul_add_mod,
          Nat.mod_eq_of_lt hc']
      · rw [pt_same (mid _ _ (by simp) (by omega)), pt_same (mid _ _ (by simp) (by omega))]
        exact (hc m hm).2 l hl
    · have lt : j < i.val := by omega
      refine ⟨fun c hc' => ?_, fun l hl => ?_⟩
      · rw [low lt _ _ c hc']; exact (I j lt m hm).1 c hc'
      · rw [pt_same (low lt _ _), pt_same (low lt _ _)]; exact (I j lt m hm).2 l hl
  · rintro it it' ⟨w, a, b⟩ e I
    simp only [check.bits.cross_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem crossRuns_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) {D : ℕ} (hD : M.val * D = 32) (f : Array k.K 64#usize)
    (hf : ∀ j < 8 * M.val, elK f.val[j]! = zeta M.val ^ (j % M.val)) (sums : Array k.Wide 64#usize) (hz : ∀ j < 64, sumK sums.val[j]! = 0)
    (w a b : Array k.K 256#usize) (left p : Array k.K 32#usize) (n : Usize) (hn : n.val ≤ 2 ^ 32) :
    check.bits.cross_loop1 M ⟨0#usize, n⟩ s g.entries g.weights g.size f sums w a b left p
      ⦃ r _ _ _ => ∀ j < 64, sumK r.val[j]! = ∑ i ∈ range (D * n.val), term g x (j / 8) (j % 8) i ⦄ := by
  have hd : Degree M.val := hM ▸ hP.degree
  have h0 : 2 ≤ M.val ∧ M.val ≤ 8 := hM ▸ hP.deg_bounds
  unfold check.bits.cross_loop1
  refine index_loop _ (fun t r => ∀ j < 64, sumK r.1.val[j]! = ∑ i ∈ range (D * t), term g x (j / 8) (j % 8) i) _ _ _ _ (by simp)
    (by simpa using hz) ?_ ?_
  · rintro t it it' ⟨r, w, a, b, u, q⟩ ht e I
    dsimp only at I
    simp only [check.bits.cross_loop1.body, e, bind_tc_ok]
    step with side_div hd as ⟨D', hD'⟩
    obtain rfl : D = D'.val := Nat.eq_of_mul_eq_mul_left (by omega) (hD.trans hD'.symm)
    step with crossColumns_spec W hP hs M hM g hg D' hD f hf w a b t (by omega) as ⟨w', a', b', hl⟩
    step with crossRows_spec M hd hD hl r u q as ⟨r', u', q', hr⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [hr j hj, I j hj, Nat.mul_succ, sum_range_add]
  · rintro it it' ⟨r, w, a, b, u, q⟩ e I
    simp only [check.bits.cross_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem crossOut_spec (sums : Array k.Wide 64#usize) (out : alloc.vec.Vec k.K) (h : out.val = []) :
    check.bits.cross_loop2 ⟨0#usize, 64#usize⟩ sums out ⦃ r => r.val.length = 64 ∧ ∀ j < 64, elK r.val[j]! = sumK sums.val[j]! ⦄ := by
  unfold check.bits.cross_loop2
  refine index_loop _ (fun t r => r.val.length = t ∧ ∀ j < t, elK r.val[j]! = sumK sums.val[j]!) _ _ _ _ (by simp) (by simp [h]) ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2⟩
    have hm : m.val < 64 := hm
    have := usize_big
    simp only [check.bits.cross_loop2.body, e, bind_tc_ok]
    step with Gaps.read_array as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun j hj => ?_⟩
    rw [hr]
    by_cases c : j = m.val
    · rw [c, ← hu, ← hv, ← h1]; simp
    · rw [← h2 j (by omega)]; congr 1; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show j < r.val.length by omega)]
  · intro it it' r e I
    simp only [check.bits.cross_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem cross_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) : check.bits.cross M P s g ⦃ r => r.val.length = 64 ∧ ∀ m < 8, ∀ n < 8, elK r.val[8 * m + n]! =
      ∑ i ∈ range g.size.val, ∑ l ∈ range 256, wAt g m i * gen ^ l * lAt g x m i l * rAt g x n i l ⦄ := by
  have hd : Degree M.val := hM ▸ hP.degree
  have h0 : 2 ≤ M.val ∧ M.val ≤ 8 := hM ▸ hP.deg_bounds
  unfold check.bits.cross
  step with powers_spec W hP M hM as ⟨z, hz⟩
  step as ⟨o, ho⟩
  step as ⟨i, hi⟩
  step with crossFactors_spec (by omega) h0.2 i hi as ⟨f, hf⟩
  step with side_div hd as ⟨D, hD⟩
  have d0 : 0 < D.val := Nat.pos_of_ne_zero fun c => by rw [c] at hD; omega
  step as ⟨n, hn⟩
  have hsize := hg.size
  have n1 : n.val ≤ 2 ^ 32 := by
    have : D.val ≤ 32 := hD ▸ Nat.le_mul_of_pos_left _ (by omega)
    rw [hn]; exact (Nat.div_le_self ..).trans (by omega)
  have n2 : g.size.val ≤ D.val * n.val := by
    have := Nat.div_add_mod (g.size.val + D.val - 1) D.val
    have := Nat.mod_lt (g.size.val + D.val - 1) d0
    rw [hn]; omega
  refine spec_bind (crossRuns_spec W hP hs M hM g hg hD f (fun j hj => by rw [hf j hj, hz _ (Nat.mod_lt _ (by omega))]) _
    (fun j hj => by
      rw [← ho, Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]) _ _ _ _ _ n n1) ?_
  rintro ⟨sums, a, b, p⟩ hsums
  step with crossOut_spec sums (alloc.vec.Vec.with_capacity k.K 64#usize) rfl as ⟨out, lo, hout⟩
  refine spec_bind (wipe_wides _) fun _ _ => spec_bind (wipe_Ks _) fun _ _ => spec_bind (wipe_Ks _) fun _ _ =>
    spec_bind (wipe_Ks _) fun _ _ => (spec_ok _).2 ⟨lo, fun m hm n' hn' => ?_⟩
  rw [hout _ (by omega), hsums _ (by omega), show (8 * m + n') / 8 = m by omega, show (8 * m + n') % 8 = n' by omega]
  exact (sum_subset (range_subset_range.2 n2) fun i _ hi => term_out g x m n' (by simpa using hi)).symm

end Refine.SeedEngine.Batch.Proof.Bits
