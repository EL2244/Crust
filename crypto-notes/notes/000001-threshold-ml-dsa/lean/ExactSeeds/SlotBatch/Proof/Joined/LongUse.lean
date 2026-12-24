import ExactSeeds.SlotBatch.Statement.LongMet
import ExactSeeds.SlotBatch.Proof.Joined.Long
import ExactSeeds.Joined.Proof.LongUse
/-! # Long streams from a cipher on slots, with counts by use -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite Long
open SeedEngine.Keyed (Distinct toLabel prg prp expanding)
open SeedEngine.Setup.Setting (setSolver setTerms hiddenSets revealed wiredSimulator Wire)
open SeedEngine.Setup.Proof.Sets (sum_sets)
open ExactSeeds.Joined.Proof.Long (sum_near range_near squares_le share_le card_le_of_unif card_counter card_parts)
open scoped BigOperators

theorem cipherByUse : CipherByUse := by
  intro H Γ G S Y P T W C cap s₀ s₁ size c pairs strong B L k n Blk κ _ _ _ _ enc z c₃ b₃ C₁ C₂ C₃ M h K gap
  let A := Suite.whole Y W H C cap strong B
  let D (a) := setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A
  have split (a) (n₁ n₂ n₃) (d₁ : Distinct Y.OfBatch n₁ (D a) ∅) (d₂ : Distinct Y.OfRun n₂ (D a) ∅) (d₃ : Distinct Y.OfCover n₃ (D a) ∅) :
      SeedEngine.Keyed.prf S.E.oracle (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2) (D a) =
      SeedEngine.Keyed.prf S.E.oracle L.F₀ ((L.inner T W A a).via (expanding L.first)) +
        (∑ m ∈ range (z.c₁ * n₁), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A a)) +
        ∑ m ∈ range (z.c₂ * n₂), prg L.second S.E.oracle (toLabel L.second L.run m (L.middle T W A a)) +
        ∑ m ∈ range (c₃ * n₃), prg L.third S.E.oracle (toLabel L.third L.cover m (L.outer T W A a))) := by
    have parts {c n} (long' : L.π.B → Prop) := (SeedEngine.Keyed.partCalls _ _ _ _ L.π (D a) c n).2.2
      (fun l => ∃ i, long' (L.π.part l i)) long' fun _ i k => ⟨i, k⟩
    refine (SeedEngine.Keyed.inParts _ _ _ _ _ L.π S.E.oracle _ _).trans ?_
    refine (SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle (fun k b => L.second b (L.first b (L.F₀ k b))) L.third L.cover _ _
      (fun b => (L.plain b).2.2) (parts _ (fun l ⟨i, k⟩ => (M.parts l i).2.2 k)
        (distinct_less (fun l ⟨i, k⟩ => (L.parts l i).2.2 k) d₃))).trans ?_
    rw [← add_assoc, ← add_assoc]
    congr 1
    refine (SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle (fun k b => L.first b (L.F₀ k b)) L.second L.run _ _
      (fun b => (L.plain b).2.1) (distinct_expanding _ (parts _ (fun l ⟨i, k⟩ => (M.parts l i).2.1 k)
        (distinct_less (fun l ⟨i, k⟩ => (L.parts l i).2.1 k) d₂)))).trans ?_
    congr 1
    exact SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle L.F₀ L.first L.batch _ _ (fun b => (L.plain b).1)
      (distinct_expanding _ (distinct_expanding _ (parts _ (fun l ⟨i, k⟩ => (M.parts l i).1 k)
        (distinct_less (fun l ⟨i, k⟩ => (L.parts l i).1 k) d₁))))
  have zero (a) {long : P.Dg × Y.keying.Label → Prop} (k : ∀ z, long z → Y.keying.keyOf z.2 ≠ a) : Distinct long 0 (D a) ∅ :=
    distinct_none ((SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2)
      (fun z => Y.keying.keyOf z.2) ∅ (hiddenSets {S.E.plus}) a (revealed T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A) 0).1.of_le
      fun x => by
        rcases x with y | z
        · simp
        · simpa using k z)
  have long : setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A = L.terms T W A +
      ∑ m ∈ range (z.c₁ * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))) +
      ∑ m ∈ range (z.c₂ * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.middle T W A (.inl S.E.plus))) +
      ∑ a ∈ coverKeys S, ∑ m ∈ range (c₃ * coverReads k n),
        prg L.third S.E.oracle (toLabel L.third L.cover m (L.outer T W A a)) := by
    rw [add_assoc, add_assoc, ← add_assoc (∑ m ∈ range (z.c₁ * (s₀ + s₁)), _), setTerms, Keyring.Long.terms,
      ← sum_singleton (fun U : S.E.Sets =>
      ∑ m ∈ range (z.c₁ * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl U))) +
        ∑ m ∈ range (z.c₂ * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.middle T W A (.inl U)))) S.E.plus,
      ← sum_sets, coverKeys, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rcases a with U | p
    · have := longLabels H Γ G S Y P T L.F W C cap s₀ s₁ size strong B h (.inl U)
      exact (split _ _ _ 0 this.1 this.2 (zero _ (by
        rintro ⟨n, l⟩ (⟨_, _, _, rfl⟩ | ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩) <;> exact nofun))).trans (by simp)
    · refine (split _ 0 0 (coverReads k n) (zero _ ?_) (zero _ ?_) (distinct_calls
        (coverLabels H Γ G S Y P T L.F W C cap pairs strong B k n K _ (mem_filter.2 ⟨ha, rfl⟩)) (by simp))).trans (by simp)
      · rintro ⟨n, l⟩ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact nofun
      · rintro ⟨n, l⟩ ⟨_, _, _, _, rfl⟩; exact nofun
  have main : gap ≤ z.c₁ * (s₀ + s₁) * (z.b₁ * (z.b₁ - 1) / 2 / Fintype.card Blk) +
      z.c₂ * (size * s₁) * (z.b₂ * (z.b₂ - 1) / 2 / Fintype.card Blk) +
      #(coverKeys S) * (c₃ * coverReads k n * (b₃ * (b₃ - 1) / 2 / Fintype.card Blk)) := by
    have a₁ := range_near (n := z.c₁ * (s₀ + s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.batch C₁ L.Y₀ L.first _ M.blocks.1 M.first _ k.2.1 k.2.2.1).1
    have a₂ := range_near (n := z.c₂ * (size * s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.middle T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.run C₂ L.Y₁ L.second _ M.blocks.2.1 M.second _ k.2.1 k.2.2.1).1
    have a₃ := sum_near (coverKeys S) fun a => range_near (n := c₃ * coverReads k n) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₂ L.third L.cover (L.outer T W A a) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.cover C₃ L.Y₂ L.third _ M.blocks.2.2 M.third _ k.2.1 k.2.2.1).1
    change |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - _| ≤ _
    rw [long]
    simp only [Keyring.Long.atBatch, Keyring.Long.atRun, Keyring.Long.atCover]
    push_cast at a₁ a₂ a₃
    rw [abs_le] at a₁ a₂ a₃ ⊢
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2]
  refine ⟨main, fun card hs none => main.trans ?_⟩
  rw [none, Nat.cast_zero, zero_mul, zero_mul, mul_zero, add_zero]
  exact squares_le _ _ _ _ _ card hs

theorem longEnough : LongEnough := by
  intro Γ G S Y P c apart δ L Blk κ _ _ _ _ enc z c₃ b₃ C₁ C₂ C₃ reads whole M kid
  let d : P.Dg := Classical.arbitrary _
  have third {U y} (i) := card_le_of_unif ((L.plain _).2.2 fun k => by
    obtain ⟨_, _, _, e⟩ | ⟨_, _, ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩⟩ := (L.parts (d, .inr (.inl U, y)) i).2.2 k <;> cases e)
  refine ⟨fun rid V ⟨x, hx⟩ => ?_, fun x V => ?_⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
    let l : P.Dg × Y.keying.Label := (d, .inr (.inl S.E.plus, ⟨kid, .inl (.seed rid V)⟩))
    have long (i) := (whole l i).1 (.inr ⟨_, _, _, _, rfl⟩)
    refine (share_le ((reads.batches _).near x y hy (.seed rid V))).trans ?_
    exact_mod_cast card_parts L.π l Fintype.card_pos (fun i => (M.parts l i).1 (long i)) fun i => (third i).trans
      ((card_le_of_unif ((L.plain _).2.1 fun k => by obtain ⟨_, _, _, _, e⟩ := (L.parts l i).2.1 k; cases e)).trans
        (card_counter C₁ ⟨_, long i⟩ (M.blocks.1 _)))
  · let l : P.Dg × Y.keying.Label := (d, .inr (.inl S.E.plus, ⟨kid, .inr (.seed x V)⟩))
    have long (i) := (whole l i).2 ⟨_, _, _, _, rfl⟩
    refine (share_le (reads.runs (.seed x V))).trans ?_
    exact_mod_cast card_parts L.π l Fintype.card_pos (fun i => (M.parts l i).2.1 (long i)) fun i => (third i).trans
      (card_counter C₂ ⟨_, long i⟩ (M.blocks.2.1 _))

theorem cipherCalls : CipherCalls := by
  intro Γ G S Y P T W A c L Blk κ _ _ _ _ enc z c₃ b₃ C₁ C₂ C₃ M a m n D D₀
  have k₁ (n) := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T W A a) m n
  have k₂ (n) := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.middle T W A a) m n
  have k₃ (n) := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₂ L.third L.cover (L.outer T W A a) m n
  have b₁ := (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.batch C₁ L.Y₀ L.first _ M.blocks.1 M.first _ (k₁ 0).2.1
    (k₁ 0).2.2.1).2
  have b₂ := (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.run C₂ L.Y₁ L.second _ M.blocks.2.1 M.second _ (k₂ 0).2.1
    (k₂ 0).2.2.1).2
  have b₃ := (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.cover C₃ L.Y₂ L.third _ M.blocks.2.2 M.third _ (k₃ 0).2.1
    (k₃ 0).2.2.1).2
  refine ⟨fun c' hc h => (k₁ _).1 _ ((k₂ _).1 _ ((k₃ _).1 _ ((SeedEngine.Keyed.partCalls _ _ _ _ L.π D c' n).1 hc h))), b₁.1, b₂.1, b₃.1,
    fun h => ?_⟩
  have o := (SeedEngine.Keyed.partCalls _ _ _ _ L.π D 0 n).2.1 h
  have o₂ := (k₃ _).1 _ o
  exact ⟨(k₁ _).1 _ ((k₂ _).1 _ o₂), b₁.2 _ ((k₁ _).2.2.2.1 ((k₂ _).1 _ o₂)), b₂.2 _ ((k₂ _).2.2.2.1 o₂), b₃.2 _ ((k₃ _).2.2.2.1 o)⟩
end ExactSeeds.SlotBatch.Joined.Proof
