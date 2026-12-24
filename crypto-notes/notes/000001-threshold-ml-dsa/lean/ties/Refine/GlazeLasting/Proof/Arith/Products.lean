import Refine.GlazeLasting.Proof.Arith.Gather
/-! # Butterflies and sums of products in lanes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem w32add (a b : U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem w32sub (a b : U32) : (core.num.U32.wrapping_sub a b).val = (a.val + (2 ^ 32 - b.val)) % 2 ^ 32 := by simp [U32.size, U32.numBits]
/-- The limbs of 16 Q. -/
def multiple (i : ℕ) : ℕ := if i = 0 then 2 ^ 28 - 16 * 10239 else 2 ^ 28 - 2
theorem multiple_spec : zq.four.MULTIPLE ⦃ r => ∀ i < 5, (r.val[i]!).val = multiple i ⦄ := by
  unfold zq.four.MULTIPLE
  have : (UScalar.cast .U32 zq.FOLD).val = 10239 := by rw [to32, fold_val]; rfl
  have s : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  step*
  intro i hi
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals simp [multiple, *]
theorem both_spec {b x t u v} (hx : IsFour b x u) (ht : IsFour (2 ^ 27 + 2 ^ 8) t v) (hb : b + 2 ^ 28 ≤ 2 ^ 32) :
    zq.four.Four.both x t ⦃ r r' => IsFour (b + 2 ^ 28) r (fun l => u l + v l) ∧ IsFour (b + 2 ^ 28) r' fun l => u l - v l ⦄ := by
  rw [isFour_iff] at hx ht
  obtain ⟨mu, emu, hmu⟩ := spec_imp_exists multiple_spec
  let J (p : ℕ → ℕ → Prop) (s d : Grid .U32 5#usize) : Prop := ∀ i < 5, ∀ l < 4,
    cell s i l = (if p i l then cell x i l + cell t i l else cell x i l) ∧ cell d i l = if p i l then cell x i l + multiple i - cell t i l else cell x i l
  have J_congr {p q : ℕ → ℕ → Prop} {s d} (h : J p s d) (e : ∀ i < 5, ∀ l < 4, p i l ↔ q i l) : J q s d := fun i hi l hl => by
    simpa only [e i hi l hl] using h i hi l hl
  unfold zq.four.Four.both zq.four.Four.both_loop0
  refine spec_bind (index_loop _ (fun m (σ : zq.four.Four × Grid .U32 5#usize × Grid .U32 5#usize) => t = σ.1 ∧ J (fun i _ => i < m) σ.2.1 σ.2.2)
    (fun σ => J (fun _ _ => True) σ.1 σ.2) _ _ _ (by simp) ⟨rfl, by simp [J]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨_, s, d⟩ hj e ⟨rfl, h1⟩
    simp only [zq.four.Four.both_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold zq.four.Four.both_loop0_loop0
    have hj' : j.val < 5 := by simpa using hj
    rw [lanes_eq]
    refine spec_bind (index_loop _ (fun m (σ : zq.four.Four × Grid .U32 5#usize × Grid .U32 5#usize) => t = σ.1 ∧ J (fun i l => i < j.val ∨ i = j.val ∧ l < m) σ.2.1 σ.2.2)
      (fun σ => t = σ.1 ∧ J (fun i _ => i < j.val + 1) σ.2.1 σ.2.2) _ _ _ (by simp) ⟨rfl, J_congr h1 (by simp)⟩ ?_ ?_) ?_
    · rintro k it it' ⟨_, s, d⟩ hk e ⟨rfl, h2⟩
      have hk' : k.val < 4 := by simpa using hk
      simp (disch := first | assumption | decide) only [zq.four.Four.both_loop0_loop0.body, e, emu, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift]
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun i hi l hl => ?_⟩
      have h3 := h2 i hi l hl
      dsimp only at h3 ⊢
      rw [cell_set _ _ _ hj hk, cell_set _ _ _ hj hk]
      by_cases c : i = j.val ∧ l = k.val
      · obtain ⟨rfl, rfl⟩ := c
        rw [if_neg (by omega), if_neg (by omega)] at h3
        have b1 := (hx _ hl).1 _ hi; have b2 := (ht _ hl).1 _ hi
        have b3 : 2 ^ 27 + 2 ^ 8 ≤ multiple j.val ∧ multiple j.val < 2 ^ 28 := by unfold multiple; split <;> omega
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), w32add, w32sub, w32add, hmu _ hi, ← h3.1]
        rw [← h3.1] at b1; have := h3.2.trans h3.1.symm
        unfold cell at *; omega
      · rw [if_neg c, if_neg c, h3.1, h3.2]
        have : (i < j.val ∨ i = j.val ∧ l < k.val) ↔ (i < j.val ∨ i = j.val ∧ l < k.val + 1) := by omega
        by_cases g : i < j.val ∨ i = j.val ∧ l < k.val
        · rw [if_pos g, if_pos g, if_pos (this.1 g), if_pos (this.1 g)]; exact ⟨rfl, rfl⟩
        · rw [if_neg g, if_neg g, if_neg (mt this.2 g), if_neg (mt this.2 g)]; exact ⟨rfl, rfl⟩
    · rintro it it' ⟨_, s, d⟩ e ⟨rfl, h2⟩
      simp only [zq.four.Four.both_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, J_congr h2 fun i hi l hl => by rw [four_val]; omega⟩
    · rintro ⟨_, s, d⟩ ⟨rfl, h2⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, h2⟩
  · rintro it it' ⟨_, s, d⟩ e ⟨rfl, h2⟩
    simp only [zq.four.Four.both_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, J_congr h2 fun i hi l hl => by simpa using hi⟩
  · rintro ⟨s, d⟩ h
    simp only [J, if_true] at h
    have b3 (i) : 2 ^ 27 + 2 ^ 8 ≤ multiple i ∧ multiple i < 2 ^ 28 := by unfold multiple; split <;> omega
    refine (spec_ok _).2 ⟨isFour_iff.2 fun l hl => ⟨fun i hi => ?_, ?_⟩, isFour_iff.2 fun l hl => ⟨fun i hi => ?_, ?_⟩⟩
    · have := (hx _ hl).1 _ hi; have := (ht _ hl).1 _ hi; rw [(h i hi l hl).1]; omega
    · rw [(h 0 (by omega) l hl).1, (h 1 (by omega) l hl).1, (h 2 (by omega) l hl).1, (h 3 (by omega) l hl).1, (h 4 (by omega) l hl).1,
        ← (hx l hl).2, ← (ht l hl).2]
      push_cast; ring
    · have := (hx _ hl).1 _ hi; have := b3 i; rw [(h i hi l hl).2]; omega
    · rw [(h 0 (by omega) l hl).2, (h 1 (by omega) l hl).2, (h 2 (by omega) l hl).2, (h 3 (by omega) l hl).2, (h 4 (by omega) l hl).2,
        ← (hx l hl).2, ← (ht l hl).2, eq_sub_iff_add_eq, ← Nat.cast_add]
      have t0 := (ht _ hl).1 0 (by omega); have t1 := (ht _ hl).1 1 (by omega); have t2 := (ht _ hl).1 2 (by omega)
      have t3 := (ht _ hl).1 3 (by omega); have t4 := (ht _ hl).1 4 (by omega)
      refine cast_eq (k := 0) (l := 16) ?_
      simp only [multiple, if_true, OfNat.ofNat_ne_zero, one_ne_zero, if_false]
      clear * - t0 t1 t2 t3 t4; omega

/-- The sum of nine words at their weights. -/
def worth (s : Grid .U64 9#usize) (l : ℕ) : ℕ := ∑ i ∈ range 9, 2 ^ (27 * i) * cell s i l
theorem worth_add {s s' : Grid .U64 9#usize} {l p d} (hp : p < 9) (h : ∀ i < 9, cell s' i l = cell s i l + if i = p then d else 0) :
    worth s' l = worth s l + 2 ^ (27 * p) * d := by
  unfold worth
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi), Nat.mul_add], sum_add_distrib]
  simp [hp]
theorem nine_val : (9#usize).val = 9 := by simp
theorem add_product_four {B A A' s t x y u v} (h : IsSums B s t) (hx : IsFour A x u) (hy : IsFour A' y v) (hB : B + 5 * A * A' < 2 ^ 64) :
    zq.four.Sums.add_product s x y ⦃ r => IsSums (B + 5 * A * A') r fun l => t l + u l * v l ⦄ := by
  have pr (i j l) (hi : i < 5) (hj : j < 5) (hl : l < 4) : cell x i l * cell y j l ≤ A * A' := prod_le ((hx l hl).1 i hi) ((hy l hl).1 j hj)
  let row (i n l : ℕ) : ℕ := ∑ j ∈ range n, 2 ^ (27 * (i + j)) * (cell x i l * cell y j l)
  unfold zq.four.Sums.add_product zq.four.Sums.add_product_loop0
  refine index_loop _ (fun m (σ : zq.four.Sums × zq.four.Four × zq.four.Four) => σ.2 = (x, y) ∧ ∀ l < 4, (∀ p < 9, cell σ.1 p l ≤ B + m * (A * A')) ∧
    worth σ.1 l = worth s l + ∑ i ∈ range m, row i 5 l) _ _ _ _ (by simp) ⟨rfl, fun l hl => ⟨by simpa using (isSums_iff.1 h l hl).1, by simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨s1, _⟩ hi e ⟨rfl, h1⟩
    simp only [zq.four.Sums.add_product_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold zq.four.Sums.add_product_loop0_loop0
    have hi' : i.val < 5 := by simpa using hi
    let K (n : ℕ) (s' : Grid .U64 9#usize) : Prop := ∀ l < 4, (∀ p < 9, cell s' p l ≤ B + i.val * (A * A') + if p < i.val + n then A * A' else 0) ∧
      worth s' l = worth s l + ∑ i ∈ range i.val, row i 5 l + row i.val n l
    refine spec_bind (index_loop _ (fun n (σ : zq.four.Sums × zq.four.Four × zq.four.Four) => σ.2 = (x, y) ∧ K n σ.1) (fun σ => σ.2 = (x, y) ∧ K 5 σ.1)
      _ _ _ (by simp) ⟨rfl, fun l hl => ⟨fun p hp => ((h1 l hl).1 p hp).trans (Nat.le_add_right _ _), by simpa [row] using (h1 l hl).2⟩⟩ ?_ ?_) ?_
    · rintro j it it' ⟨s2, _⟩ hj e ⟨rfl, h2⟩
      simp only [zq.four.Sums.add_product_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      unfold zq.four.Sums.add_product_loop0_loop0_loop0
      have hj' : j.val < 5 := by simpa using hj
      obtain ⟨q, eq, hq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := j) (by scalar_tac))
      have hq' : q.val < (9#usize).val := by rw [nine_val]; omega
      rw [lanes_eq]
      let M (m : ℕ) (s' : Grid .U64 9#usize) : Prop := ∀ l < 4, ∀ p < 9, cell s' p l = cell s2 p l + if p = q.val ∧ l < m then cell x i.val l * cell y j.val l else 0
      refine spec_bind (index_loop _ (fun n (σ : zq.four.Sums × zq.four.Four × zq.four.Four) => σ.2 = (x, y) ∧ M n σ.1) (fun σ => σ.2 = (x, y) ∧ M 4 σ.1)
        _ _ _ (by simp) ⟨rfl, by simp [M]⟩ ?_ ?_) ?_
      · rintro k it it' ⟨s3, _⟩ hk e ⟨rfl, h3⟩
        have hk' : k.val < 4 := by simpa using hk
        simp (disch := first | assumption | decide) only [zq.four.Sums.add_product_loop0_loop0_loop0.body, e, eq, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift]
        refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl p hp => ?_⟩
        have h4 := h3 l hl p hp
        dsimp only at h4 ⊢
        rw [cell_set _ _ _ hq' hk]
        by_cases c : p = q.val ∧ l = k.val
        · obtain ⟨rfl, rfl⟩ := c
          have b1 := (h2 _ hl).1 _ hp; have b2 := pr _ _ _ hi' hj' hl
          have b3 : i.val * (A * A') ≤ 4 * (A * A') := Nat.mul_le_mul_right _ (by omega)
          rw [if_neg (by omega)] at h4 b1
          rw [if_pos ⟨rfl, rfl⟩, if_pos (by omega), wadd, wmul, up64, up64]
          rw [Nat.mul_assoc] at hB
          dsimp only at b1
          unfold cell at *; omega
        · rw [if_neg c, h4]
          simp only [show (p = q.val ∧ l < k.val + 1) ↔ (p = q.val ∧ l < k.val) by omega]
      · rintro it it' ⟨s3, _⟩ e ⟨rfl, h3⟩
        simp only [zq.four.Sums.add_product_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, rfl, four_val ▸ h3⟩
      · rintro ⟨s3, _⟩ ⟨rfl, h3⟩
        refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => ⟨fun p hp => ?_, ?_⟩⟩
        · have b1 := (h2 _ hl).1 _ hp; have b2 := pr _ _ _ hi' hj' hl; have := h3 l hl p hp
          dsimp only at *
          split_ifs at * <;> omega
        · rw [worth_add (s := s2) (p := q.val) (d := cell x i.val l * cell y j.val l) (by omega) fun p hp => by simpa [hl] using h3 l hl p hp, (h2 l hl).2]
          simp only [row, sum_range_succ, hq, Nat.add_assoc]
    · rintro it it' ⟨s2, _⟩ e ⟨rfl, h2⟩
      simp only [zq.four.Sums.add_product_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h2⟩
    · rintro ⟨s2, _⟩ ⟨rfl, h2⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => ⟨fun p hp => ?_, ?_⟩⟩
      · have := (h2 l hl).1 p hp; rw [Nat.succ_mul]; dsimp only at *; split_ifs at this <;> omega
      · rw [(h2 l hl).2, sum_range_succ, Nat.add_assoc]
  · rintro it it' ⟨s1, _⟩ e ⟨rfl, h1⟩
    simp only [zq.four.Sums.add_product_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, isSums_iff.2 fun l hl => ⟨fun p hp => by simpa [Nat.mul_assoc] using (h1 l hl).1 p hp, ?_⟩⟩
    have := (h1 l hl).2
    rw [show (5#usize).val = 5 by simp] at this
    show ((worth s1 l : ℕ) : ZQ) = _
    rw [this, ← (h l hl).2, ← (hx l hl).2, ← (hy l hl).2, ← Nat.cast_mul, ← Nat.cast_add, sum_mul_sum]
    refine congrArg _ (congrArg₂ _ rfl (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
    rw [Nat.mul_add, pow_add]; unfold cell; ac_rfl
theorem add_small_four {B A s t x u} (k : U64) (h : IsSums B s t) (hx : IsFour A x u) (hk : k.val < 2 ^ 54) (hB : B + 2 * A * 2 ^ 27 < 2 ^ 64) :
    zq.four.Sums.add_small s x k ⦃ r => IsSums (B + 2 * A * 2 ^ 27) r fun l => t l + (k.val : ℕ) * u l ⦄ := by
  have pr (i l w) (hi : i < 5) (hl : l < 4) : cell x i l * (w % 2 ^ 27) ≤ A * 2 ^ 27 := prod_le ((hx l hl).1 i hi) (Nat.mod_lt _ (by norm_num))
  unfold zq.four.Sums.add_small zq.four.Sums.add_small_loop0
  refine index_loop _ (fun m (σ : zq.four.Sums × zq.four.Four) => x = σ.2 ∧ ∀ l < 4,
    (∀ p < 9, cell σ.1 p l ≤ B + (if p < m then A * 2 ^ 27 else 0) + if p ≤ m ∧ 0 < m then A * 2 ^ 27 else 0) ∧
    worth σ.1 l = worth s l + ∑ i ∈ range m, 2 ^ (27 * i) * cell x i l * k.val) _ _ _ _ (by simp) ⟨rfl, fun l hl => ⟨by simpa using (isSums_iff.1 h l hl).1, by simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨s1, _⟩ hi e ⟨rfl, h1⟩
    simp only [zq.four.Sums.add_small_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold zq.four.Sums.add_small_loop0_loop0
    have hi' : i.val < 5 := by simpa using hi
    obtain ⟨q, eq, hq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    replace hq : q.val = i.val + 1 := by scalar_tac
    have hq' : q.val < (9#usize).val := by rw [nine_val]; omega
    have hi9 : i.val < (9#usize).val := by omega
    rw [lanes_eq]
    let M (m : ℕ) (s' : Grid .U64 9#usize) : Prop := ∀ l < 4, ∀ p < 9, cell s' p l = cell s1 p l +
      (if p = i.val ∧ l < m then cell x i.val l * (k.val % 2 ^ 27) else 0) + if p = q.val ∧ l < m then cell x i.val l * (k.val / 2 ^ 27 % 2 ^ 27) else 0
    refine spec_bind (index_loop _ (fun n (σ : zq.four.Sums × zq.four.Four) => x = σ.2 ∧ M n σ.1) (fun σ => x = σ.2 ∧ M 4 σ.1)
      _ _ _ (by simp) ⟨rfl, by simp [M]⟩ ?_ ?_) ?_
    · rintro j it it' ⟨s3, _⟩ hj e ⟨rfl, h3⟩
      have hj' : j.val < 4 := by simpa using hj
      simp (disch := first | assumption | decide) only [zq.four.Sums.add_small_loop0_loop0.body, e, eq, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift, low27_eq, srl27]
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl p hp => ?_⟩
      have h4 := h3 l hl p hp
      have keep : ((Std.Array.set s3 i (Std.Array.set s3.val[i.val]! j (core.num.U64.wrapping_add s3.val[i.val]!.val[j.val]!
          (core.num.U64.wrapping_mul (UScalar.cast .U64 x.val[i.val]!.val[j.val]!) (k &&& low27))))).val[q.val]!.val[j.val]!).val = cell s3 q.val j.val :=
        (cell_set _ _ _ hi9 hj _ _ _).trans (if_neg (by omega))
      dsimp only at h4 ⊢
      rw [cell_set _ _ _ hq' hj, cell_set _ _ _ hi9 hj, wadd, keep, wmul, wadd, wmul, up64, and27, and27, srl_val]
      have b1 := (h1 _ hl).1 _ hp; have b2 := pr i.val l k.val hi' hl; have b3 := pr i.val l (k.val / 2 ^ 27) hi' hl
      dsimp only at b1
      by_cases c : l = j.val
      · subst c
        rw [if_neg (by omega), if_neg (by omega)] at h4
        have b0 : cell s1 p j.val ≤ B + A * 2 ^ 27 ∨ p < i.val := by clear * - b1; split_ifs at b1 <;> omega
        show (if _ then (_ + cell x i.val j.val * _ % _) % _ else if _ then (cell s3 i.val j.val + cell x i.val j.val * _ % _) % _ else _) = _
        generalize cell x i.val j.val * (k.val % 2 ^ 27) = U, cell x i.val j.val * (k.val / 2 ^ 27 % 2 ^ 27) = V at *
        by_cases c1 : p = q.val
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), ← c1, h4]; clear * - b0 b3 hB c1 hq; omega
        · by_cases c2 : p = i.val
          · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), ← c2, h4]; clear * - b0 b2 hB c2; omega
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h4]
      · rw [if_neg (by omega), if_neg (by omega), h4]
        simp only [show l < j.val + 1 ↔ l < j.val by omega]
    · rintro it it' ⟨s3, _⟩ e ⟨rfl, h3⟩
      simp only [zq.four.Sums.add_small_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, four_val ▸ h3⟩
    · rintro ⟨s3, _⟩ ⟨rfl, h3⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => ⟨fun p hp => ?_, ?_⟩⟩
      · have b1 := (h1 _ hl).1 _ hp; have b2 := pr i.val l k.val hi' hl; have b3 := pr i.val l (k.val / 2 ^ 27) hi' hl; have := h3 l hl p hp
        dsimp only at b1 this ⊢
        generalize cell x i.val l * (k.val % 2 ^ 27) = U, cell x i.val l * (k.val / 2 ^ 27 % 2 ^ 27) = V at *
        clear * - b1 b2 b3 this hq hl
        split_ifs at * <;> omega
      · have : worth s3 l = worth s1 l + 2 ^ (27 * i.val) * (cell x i.val l * (k.val % 2 ^ 27)) + 2 ^ (27 * q.val) * (cell x i.val l * (k.val / 2 ^ 27 % 2 ^ 27)) := by
          unfold worth
          rw [sum_congr rfl fun p hp => by rw [h3 l hl p (mem_range.1 hp), Nat.mul_add, Nat.mul_add], sum_add_distrib, sum_add_distrib]
          simp [hl, show i.val < 9 by omega, show q.val < 9 by omega]
        rw [this, (h1 l hl).2, sum_range_succ, hq, Nat.mod_eq_of_lt (a := k.val / 2 ^ 27) (by omega)]
        conv_rhs => enter [2, 2, 2]; rw [← Nat.mod_add_div k.val (2 ^ 27)]
        ring
  · rintro it it' ⟨s1, _⟩ e ⟨rfl, h1⟩
    simp only [zq.four.Sums.add_small_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, isSums_iff.2 fun l hl => ⟨fun p hp => ?_, ?_⟩⟩
    · have := (h1 l hl).1 p hp; refine this.trans ?_; clear * -; split_ifs <;> omega
    · have := (h1 l hl).2
      rw [show (5#usize).val = 5 by simp] at this
      show ((worth s1 l : ℕ) : ZQ) = _
      rw [this, ← (h l hl).2, ← (hx l hl).2, ← Nat.cast_mul, ← Nat.cast_add, ← sum_mul, Nat.mul_comm]
      rfl
end Refine.GlazeLasting.Arith.Own
