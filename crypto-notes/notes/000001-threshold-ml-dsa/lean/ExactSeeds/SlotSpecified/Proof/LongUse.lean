import ExactSeeds.SlotSpecified.Statement.ByUse
import ExactSeeds.SlotSpecified.Proof.Long
import ExactSeeds.Joined.Proof.LongUse
/-! # Long streams from a cipher, with counts by use -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite Long
open SeedEngine.Keyed (Distinct toLabel prg prp expanding)
open SeedEngine.Specified (setSolver setTerms)
open SeedEngine.Setup.Proof.Sets (sum_sets)
open ExactSeeds.Joined.Specified.Proof.Labels (Other Own solver_none)
open ExactSeeds.Joined.Proof.Long (distinct_expanding distinct_less range_near squares_le)
open scoped BigOperators

theorem byUse : ByUse := by
  intro H Γ G S Z P T L B RB opens V C cap s₀ s₁ size strong A h₀ h₁ small gap
  let W := whole H C cap strong A
  let D (a) := setSolver T S.X (filling Z.fill₀) L.fn opens V {S.E.plus} a W
  have split (a) (n₁ n₂) (d₁ : Distinct (fun l => ∃ i, L.batch (L.π.part l i)) n₁ (D a) ∅)
      (d₂ : Distinct (fun l => ∃ i, L.run (L.π.part l i)) n₂ (D a) ∅) :
      SeedEngine.Keyed.prf Z.Y₀.oracle (fun k (z : P.Dg × Z.top.short.Label) => L.fn z.1 k z.2) (D a) =
      SeedEngine.Keyed.prf Z.Y₀.oracle L.F₀ ((L.inner T opens V W a).via (expanding L.first)) +
        (∑ m ∈ range (L.cut.c₁ * n₁), prg L.first Z.Y₀.oracle (toLabel L.first L.batch m (L.inner T opens V W a)) +
        ∑ m ∈ range (L.cut.c₂ * n₂), prg L.second Z.Y₀.oracle (toLabel L.second L.run m (L.outer T opens V W a))) := by
    have parts {c n} (long' : L.π.B → Prop) := (SeedEngine.Keyed.partCalls _ _ _ _ L.π (D a) c n).2.2
      (fun l => ∃ i, long' (L.π.part l i)) long' fun _ i k => ⟨i, k⟩
    refine (SeedEngine.Keyed.inParts _ _ _ _ _ L.π Z.Y₀.oracle _ _).trans ?_
    refine (SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ Z.Y₀.oracle (fun k b => L.first b (L.F₀ k b)) L.second L.run _ _
      (fun b => (L.plain b).2) (parts _ (fun l ⟨i, k⟩ => (L.runs l i k).2.2) d₂)).trans ?_
    rw [← add_assoc]
    congr 1
    exact SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ Z.Y₀.oracle L.F₀ L.first L.batch _ _ (fun b => (L.plain b).1)
      (distinct_expanding _ (parts _ (fun l ⟨i, k⟩ => (L.batches l i k).2.2) d₁))
  have long : setTerms T S.X (filling Z.fill₀) L.fn opens V {S.E.plus} W =
      ∑ a ∈ SeedEngine.Setup.Setting.hiddenSets {S.E.plus},
        SeedEngine.Keyed.prf Z.Y₀.oracle L.F₀ ((L.inner T opens V W a).via (expanding L.first)) +
      ∑ m ∈ range (L.cut.c₁ * (s₀ + s₁)), prg L.first Z.Y₀.oracle (toLabel L.first L.batch m (L.inner T opens V W (.inl S.E.plus))) +
      ∑ m ∈ range (L.cut.c₂ * (size * s₁)),
        prg L.second Z.Y₀.oracle (toLabel L.second L.run m (L.outer T opens V W (.inl S.E.plus))) := by
    rw [add_assoc, setTerms, ← sum_singleton (fun U : S.E.Sets =>
      ∑ m ∈ range (L.cut.c₁ * (s₀ + s₁)), prg L.first Z.Y₀.oracle (toLabel L.first L.batch m (L.inner T opens V W (.inl U))) +
        ∑ m ∈ range (L.cut.c₂ * (size * s₁)), prg L.second Z.Y₀.oracle (toLabel L.second L.run m (L.outer T opens V W (.inl U))))
      S.E.plus, ← sum_sets, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases a with U | p
    · have k := labels (H := H) (C := C) T L.fn opens V h₀ h₁ small cap strong U
      refine split _ _ _ (distinct_less (fun l ⟨i, e⟩ => (label_cases l).resolve_right fun ⟨a, _, d, kid, y, q⟩ => ?_) k.1)
        (distinct_less (fun l ⟨i, e⟩ => ?_) k.2)
      · exact (L.batches l i e).2.1 ⟨a, kid, y, q ▸ d⟩
      · obtain ⟨a, kid, y, d⟩ := (L.runs l i e).2.1
        exact ⟨a, _, d, kid, y, rfl⟩
    · exact (split _ 0 0 (solver_none _ _ T L.fn opens V _ W p fun l ⟨i, e⟩ => (L.batches l i e).1)
        (solver_none _ _ T L.fn opens V _ W p fun l ⟨i, e⟩ => (L.runs l i e).1)).trans (by simp)
  have main : gap ≤ L.cut.c₁ * (s₀ + s₁) * (L.cut.b₁ * (L.cut.b₁ - 1) / 2 / Fintype.card L.Blk) +
      L.cut.c₂ * (size * s₁) * (L.cut.b₂ * (L.cut.b₂ - 1) / 2 / Fintype.card L.Blk) := by
    have a₁ := range_near (n := L.cut.c₁ * (s₀ + s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T opens V W (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ Z.Y₀.oracle L.enc L.batch L.C₁ L.Y₀ L.first _ L.blocks.1 L.cipher.1 _ k.2.1 k.2.2.1).1
    have a₂ := range_near (n := L.cut.c₂ * (size * s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.outer T opens V W (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ Z.Y₀.oracle L.enc L.run L.C₂ L.Y₁ L.second _ L.blocks.2 L.cipher.2 _ k.2.1 k.2.2.1).1
    change |setTerms T S.X (filling Z.fill₀) L.fn opens V {S.E.plus} W - L.terms T opens V W _ _| ≤ _
    rw [long, Uses.terms]
    push_cast at a₁ a₂
    rw [abs_le] at a₁ a₂ ⊢
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
  exact ⟨main, fun card hs => main.trans (squares_le _ _ _ _ _ card hs)⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
