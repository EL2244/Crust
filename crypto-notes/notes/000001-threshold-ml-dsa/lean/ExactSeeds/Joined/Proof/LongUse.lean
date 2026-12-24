import ExactSeeds.Joined.Statement.LongMet
import ExactSeeds.Joined.Proof.Long
/-! # Long streams from a cipher, with counts by use -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Suite Long
open SeedEngine.Keyed (Distinct toLabel prg prp expanding expanded Counter Parts)
open SeedEngine.Setup.Setting (setSolver setTerms hiddenSets revealed wiredSimulator Wire)
open SeedEngine.Setup.Proof.Sets (sum_sets)
open scoped BigOperators ENNReal

namespace Long
/-! ## Sums and squares -/

theorem sum_near {ι : Type} (s : Finset ι) {f g : ι → ℝ} {e : ℝ} (k : ∀ m, |f m - g m| ≤ e) :
    |∑ m ∈ s, f m - ∑ m ∈ s, g m| ≤ #s * e := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => k m).trans (by rw [nsmul_eq_mul]))
theorem range_near {n : ℕ} {f g : ℕ → ℝ} {e : ℝ} (k : ∀ m, |f m - g m| ≤ e) : |∑ m ∈ range n, f m - ∑ m ∈ range n, g m| ≤ n * e :=
  (sum_near _ k).trans_eq (by rw [card_range])
/-- At blocks of 128 bits and `2⁶⁶` starts, the squares sum to at most the price. -/
theorem squares_le (c₁ b₁ c₂ b₂ size : ℕ) {s₀ s₁ N : ℕ} (hN : N = 2 ^ 128) (hs : s₀ + s₁ ≤ 2 ^ 66) :
    (c₁ * (s₀ + s₁) * (b₁ * (b₁ - 1) / 2 / N) + c₂ * (size * s₁) * (b₂ * (b₂ - 1) / 2 / N) : ℝ) ≤
      (c₁ * b₁ ^ 2 + size * c₂ * b₂ ^ 2) / 2 ^ 63 := by
  have sq (b : ℕ) : (b * (b - 1) / 2 / N : ℝ) ≤ b ^ 2 / 2 / 2 ^ 128 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat]
    have : (0 : ℝ) ≤ b := b.cast_nonneg
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (by norm_num)) (by positivity)
  have pos (b : ℕ) : (0 : ℝ) ≤ b * (b - 1) / 2 / N := by
    rcases b with _ | b
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have s' : (s₀ + s₁ : ℝ) ≤ 2 ^ 66 := by exact_mod_cast hs
  have s'' : (s₁ : ℝ) ≤ 2 ^ 66 := by exact_mod_cast (Nat.le_add_left _ _).trans hs
  calc _ ≤ (c₁ : ℝ) * 2 ^ 66 * (b₁ ^ 2 / 2 / 2 ^ 128) + c₂ * (size * 2 ^ 66) * (b₂ ^ 2 / 2 / 2 ^ 128) :=
        add_le_add (mul_le_mul (by gcongr) (sq _) (pos _) (by positivity)) (mul_le_mul (by gcongr) (sq _) (pos _) (by positivity))
    _ = _ := by ring
/-- More than `n` blocks in at most `c` parts have squares above `n² / c`. -/
theorem squares_gt {c₁ b₁ n c : ℕ} (h : n < c₁ * b₁) (hc : c₁ ≤ c) : ((n : ℝ) ^ 2) < c * (c₁ * b₁ ^ 2) := by
  have : n ^ 2 < c * (c₁ * b₁ ^ 2) := (Nat.pow_lt_pow_left h two_ne_zero).trans_le
    ((show (c₁ * b₁) ^ 2 = c₁ * (c₁ * b₁ ^ 2) by ring).trans_le (Nat.mul_le_mul_right _ hc))
  exact_mod_cast this
/-- What more than `n` blocks cost at three parts, and how many parts a price of `2⁻²⁵` then needs. -/
theorem price_gt {z : Cut} {size n parts : ℕ} {ε : ℝ} (h : n < z.c₁ * z.b₁) (three : 3 * 2 ^ 63 * ε ≤ n ^ 2)
    (many : (parts : ℝ) * 2 ^ 38 ≤ n ^ 2) :
    n < z.c₁ * z.b₁ ∧ (z.c₁ ≤ 3 → ε < z.price size) ∧ (z.price size ≤ 1 / 2 ^ 25 → parts < z.c₁) := by
  have more : (0 : ℝ) ≤ size * z.c₂ * z.b₂ ^ 2 := by positivity
  refine ⟨h, fun c => ?_, fun p => not_le.1 fun c => ?_⟩ <;> have := squares_gt h c <;> unfold Cut.price at *
  · rw [lt_div_iff₀ (by positivity)]
    push_cast at this
    linarith
  · rw [div_le_iff₀ (by positivity)] at p
    have le : (z.c₁ * z.b₁ ^ 2 : ℝ) ≤ 2 ^ 38 := by linarith
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg parts)]

/-! ## Lengths -/

/-- A reading within `δ` of uniform reaches the share `1 - δ` of all values. -/
theorem share_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : β → α} {δ : ℝ}
    (h : statDist ((unif β).map f) (unif α) ≤ δ) : (1 - δ) * Fintype.card α ≤ Fintype.card β := by
  have a := (event_le_add_statDist _ _ {a | a ∈ Set.range f}).trans (add_le_add le_rfl h)
  have one : ((unif β).map f).toOuterMeasure {a | a ∈ Set.range f} = 1 := by
    rw [← mean_ind, mean_map]
    exact (mean_congr _ fun b _ => ind_pos ⟨b, rfl⟩).trans (mean_const _ _)
  have two : (unif α).toOuterMeasure {a | a ∈ Set.range f} ≤ Fintype.card β / Fintype.card α := by
    rw [← mean_ind]
    refine mean_unif_set _ _ ?_
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card])
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have three := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) two
  rw [one] at a
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one] at a three
  exact (le_div_iff₀ pos).1 (by linarith)
theorem card_le_of_unif {L : Type} {Y Y₀ : L → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Y₀ l)]
    [∀ l, Nonempty (Y₀ l)] {g : (l : L) → Y₀ l → Y l} {l : L} (h : expanded g l = unif _) :
    Fintype.card (Y l) ≤ Fintype.card (Y₀ l) := by
  have := share_le (f := g l) (δ := 0) (by rw [show (unif _).map (g l) = _ from h, statDist_self])
  exact_mod_cast (by simpa using this : (Fintype.card (Y l) : ℝ) ≤ Fintype.card (Y₀ l))
theorem card_counter {L Blk : Type} {Y : L → Type} [Fintype Blk] [Nonempty Blk] (C : Counter L Y Blk) (l : L) [Fintype (Y l)] {b : ℕ}
    (h : C.len l ≤ b) : Fintype.card (Y l) ≤ Fintype.card Blk ^ b := by
  rw [← Fintype.card_congr (C.join l), Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right Fintype.card_pos h
theorem card_parts {L : Type} {Y : L → Type} (π : Parts L Y) (l : L) [Fintype (Y l)] {N c b : ℕ} (pos : 0 < N)
    (hc : Fin (π.count l) → π.count l ≤ c) (h : ∀ i, Fintype.card (π.Z (π.part l i)) ≤ N ^ b) : Fintype.card (Y l) ≤ N ^ (c * b) := by
  have : π.count l ≤ c := (π.count l).eq_zero_or_pos.elim (fun e => e.trans_le c.zero_le) fun p => hc ⟨0, p⟩
  rw [← Fintype.card_congr (π.join l), Fintype.card_pi]
  refine (prod_le_pow_card _ _ _ fun i _ => h i).trans ?_
  rw [card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ this)
end Long

theorem cipherByUse : CipherByUse := by
  intro H Γ G S Y P T W C cap s₀ s₁ size c strong B L Blk κ _ _ _ _ enc z C₁ C₂ M h gap
  let A := Suite.whole Y W H C cap strong B
  let D (a) := setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A
  have split (a) (n₁ n₂) (d₁ : Distinct Y.OfBatch n₁ (D a) ∅) (d₂ : Distinct Y.OfRun n₂ (D a) ∅) :
      SeedEngine.Keyed.prf S.E.oracle (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2) (D a) =
      SeedEngine.Keyed.prf S.E.oracle L.F₀ ((L.inner T W A a).via (expanding L.first)) +
        (∑ m ∈ range (z.c₁ * n₁), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A a)) +
        ∑ m ∈ range (z.c₂ * n₂), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A a))) := by
    have parts {c n} (long' : L.π.B → Prop) := (SeedEngine.Keyed.partCalls _ _ _ _ L.π (D a) c n).2.2
      (fun l => ∃ i, long' (L.π.part l i)) long' fun _ i k => ⟨i, k⟩
    refine (SeedEngine.Keyed.inParts _ _ _ _ _ L.π S.E.oracle _ _).trans ?_
    refine (SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle (fun k b => L.first b (L.F₀ k b)) L.second L.run _ _
      (fun b => (L.plain b).2) (parts _ (fun l ⟨i, k⟩ => (M.parts l i).2 k)
        (distinct_less (fun l ⟨i, k⟩ => (L.parts l i).2 k) d₂))).trans ?_
    rw [← add_assoc]
    congr 1
    exact SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle L.F₀ L.first L.batch _ _ (fun b => (L.plain b).1)
      (distinct_expanding _ (parts _ (fun l ⟨i, k⟩ => (M.parts l i).1 k) (distinct_less (fun l ⟨i, k⟩ => (L.parts l i).1 k) d₁)))
  have long : setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A = L.terms T W A +
      ∑ m ∈ range (z.c₁ * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))) +
      ∑ m ∈ range (z.c₂ * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A (.inl S.E.plus))) := by
    rw [add_assoc, setTerms, Keyring.Long.terms, ← sum_singleton (fun U : S.E.Sets =>
      ∑ m ∈ range (z.c₁ * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl U))) +
        ∑ m ∈ range (z.c₂ * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A (.inl U)))) S.E.plus,
      ← sum_sets, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases a with U | p
    · have := longLabels H Γ G S Y P T L.F W C cap s₀ s₁ size strong B h (.inl U)
      exact split _ _ _ this.1 this.2
    · have kc := (SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2)
        (fun z => Y.keying.keyOf z.2) ∅ (hiddenSets {S.E.plus}) (.inr p) (revealed T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A) 0).1
      have zero {long : P.Dg × Y.keying.Label → Prop} (k : ∀ z, long z → Y.keying.keyOf z.2 ≠ .inr p) : Distinct long 0 (D (.inr p)) ∅ :=
        distinct_none (kc.of_le fun x => by
          rcases x with y | z
          · simp
          · simpa using k z)
      refine (split _ 0 0 (zero ?_) (zero ?_)).trans (by simp)
      · rintro ⟨n, l⟩ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact nofun
      · rintro ⟨n, l⟩ ⟨_, _, _, _, rfl⟩; exact nofun
  have main : gap ≤ z.c₁ * (s₀ + s₁) * (z.b₁ * (z.b₁ - 1) / 2 / Fintype.card Blk) +
      z.c₂ * (size * s₁) * (z.b₂ * (z.b₂ - 1) / 2 / Fintype.card Blk) := by
    have a₁ := range_near (n := z.c₁ * (s₀ + s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.batch C₁ L.Y₀ L.first _ M.blocks.1 M.first _ k.2.1 k.2.2.1).1
    have a₂ := range_near (n := z.c₂ * (size * s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.outer T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.run C₂ L.Y₁ L.second _ M.blocks.2 M.second _ k.2.1 k.2.2.1).1
    change |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - _| ≤ _
    rw [long]
    simp only [Keyring.Long.atBatch, Keyring.Long.atRun]
    push_cast at a₁ a₂
    rw [abs_le] at a₁ a₂ ⊢
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
  exact ⟨main, fun card hs => main.trans (squares_le _ _ _ _ _ card hs)⟩

theorem longEnough : LongEnough := by
  intro Γ G S Y P c apart δ L Blk κ _ _ _ _ enc z C₁ C₂ reads whole M kid
  let d : P.Dg := Classical.arbitrary _
  refine ⟨fun rid V ⟨x, hx⟩ => ?_, fun x V => ?_⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
    let l : P.Dg × Y.keying.Label := (d, .inr (.inl S.E.plus, ⟨kid, .inl (.seed rid V)⟩))
    have long (i) := (whole l i).1 (.inr ⟨_, _, _, _, rfl⟩)
    refine (share_le ((reads.batches _).near x y hy (.seed rid V))).trans ?_
    exact_mod_cast card_parts L.π l Fintype.card_pos (fun i => (M.parts l i).1 (long i)) fun i =>
      (card_le_of_unif ((L.plain _).2 fun k => by obtain ⟨_, _, _, _, e⟩ := (L.parts l i).2 k; cases e)).trans
        (card_counter C₁ ⟨_, long i⟩ (M.blocks.1 _))
  · let l : P.Dg × Y.keying.Label := (d, .inr (.inl S.E.plus, ⟨kid, .inr (.seed x V)⟩))
    have long (i) := (whole l i).2 ⟨_, _, _, _, rfl⟩
    refine (share_le (reads.runs (.seed x V))).trans ?_
    exact_mod_cast card_parts L.π l Fintype.card_pos (fun i => (M.parts l i).2 (long i)) fun i =>
      card_counter C₂ ⟨_, long i⟩ (M.blocks.2 _)

theorem cipherCalls : CipherCalls := by
  intro Γ G S Y P T W A c L Blk κ _ _ _ _ enc z C₁ C₂ M a m n D D₀
  have k₁ (n) := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T W A a) m n
  have k₂ (n) := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.outer T W A a) m n
  have b₁ := (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.batch C₁ L.Y₀ L.first _ M.blocks.1 M.first _ (k₁ 0).2.1
    (k₁ 0).2.2.1).2
  have b₂ := (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.run C₂ L.Y₁ L.second _ M.blocks.2 M.second _ (k₂ 0).2.1
    (k₂ 0).2.2.1).2
  refine ⟨fun c' hc h => (k₁ _).1 _ ((k₂ _).1 _ ((SeedEngine.Keyed.partCalls _ _ _ _ L.π D c' n).1 hc h)), b₁.1, b₂.1, fun h => ?_⟩
  have o := (SeedEngine.Keyed.partCalls _ _ _ _ L.π D 0 n).2.1 h
  exact ⟨(k₁ _).1 _ ((k₂ _).1 _ o), b₁.2 _ ((k₁ _).2.2.2.1 ((k₂ _).1 _ o)), b₂.2 _ ((k₂ _).2.2.2.1 o)⟩
end ExactSeeds.Joined.Proof
