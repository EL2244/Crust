import ExactSeeds.SlotSpecified.Statement.ByUse
/-! # Long streams in equal parts -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Function Common
open SlotRuns (Engine)
open ExactSeeds.Joined (Cut Role)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting}
/-- A label is one of a seed in a run, of another seed, or of another key. -/
def role (l : P.Dg × Z.top.short.Label) : Role := if Z.top.OfSeed l.2 then if InRun l then .run else .batch else .other

/-- **The form by use exists** for each cut and cipher, if the answers under seeds are tables of blocks. All parts of all labels of seeds are long. -/
theorem rows_exist (z : Cut) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
    (ctr₁ : Fin z.b₁ ↪ Blk) (ctr₂ : Fin z.b₂ ↪ Blk)
    (tables : ∀ l : P.Dg × Z.top.short.Label, (role l).Table z Blk (Z.top.short.Ans l.2) ≃ Z.top.short.Ans l.2) :
    ∃ L : Uses Z P, L.cut = z ∧ Fintype.card L.Blk = Fintype.card Blk ∧
      ∀ l i, Z.top.OfSeed l.2 → L.batch (L.π.part l i) ∨ L.run (L.π.part l i) := by
  have batch {l : P.Dg × Z.top.short.Label} (e : role l = .batch) : Z.top.OfSeed l.2 ∧ ¬ InRun l := by
    unfold role at e; split_ifs at e; exact ⟨‹_›, ‹_›⟩
  have run {l : P.Dg × Z.top.short.Label} (e : role l = .run) : Z.top.OfSeed l.2 ∧ InRun l := by
    unfold role at e; split_ifs at e; exact ⟨‹_›, ‹_›⟩
  have first {α : Type} [Fintype α] [Nonempty α] {r : Role} (e : r = .batch) : (unif (r.Key κ α)).map (r.first enc ctr₁) =
      (unif κ).map fun k => Equiv.cast (show (Fin z.b₁ → Blk) = r.Half z Blk κ α by rw [e]) fun i => enc k (ctr₁ i) := by
    subst e; rfl
  have second {α : Type} [Fintype α] [Nonempty α] {r : Role} (e : r = .run) : (unif (r.Half z Blk κ α)).map (r.second enc ctr₂) =
      (unif κ).map fun k => Equiv.cast (show (Fin z.b₂ → Blk) = r.Row z Blk α by rw [e]) fun i => enc k (ctr₂ i) := by
    subst e; rfl
  refine ⟨{
    π := { B := (l : P.Dg × Z.top.short.Label) × Fin ((role l).count z), Z b := (role b.1).Row z Blk (Z.top.short.Ans b.1.2)
           count l := (role l).count z, part l i := ⟨l, i⟩, apart _ _ e := e
           join l := ((role l).join z Blk _).trans (tables l) }
    Y₀ b := (role b.1).Key κ (Z.top.short.Ans b.1.2)
    Y₁ b := (role b.1).Half z Blk κ (Z.top.short.Ans b.1.2)
    F₀ _ _ := Classical.arbitrary _
    first b := (role b.1).first enc ctr₁
    second b := (role b.1).second enc ctr₂
    batch b := role b.1 = .batch
    run b := role b.1 = .run
    Blk := Blk, κ := κ, enc := enc
    C₁ := ⟨fun _ => z.b₁, fun _ => ctr₁, fun b => .cast (by rw [b.2])⟩
    C₂ := ⟨fun _ => z.b₂, fun _ => ctr₂, fun b => .cast (congrArg (Role.Row z Blk (Z.top.short.Ans b.1.1.2)) b.2).symm⟩
    cut := z
    batches l _ e := ⟨(batch e).1, (batch e).2, (congrArg (Role.count z) e).le⟩
    runs l _ e := ⟨(run e).1, (run e).2, (congrArg (Role.count z) e).le⟩
    blocks := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    plain b := (role b.1).plain enc ctr₁ ctr₂
    cipher := ⟨fun b => first b.2, fun b => second b.2⟩ }, rfl, rfl, fun l _ h => ?_⟩
  by_cases c : InRun l
  exacts [.inr ((if_pos h).trans (if_pos c)), .inl ((if_pos h).trans (if_neg c))]
end ExactSeeds.SlotBatch.Joined.Specified.Witness
