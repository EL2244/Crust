import ExactSeeds.SlotBatch.Proof.Layout
import ExactSeeds.SlotBatch.Statement.Ideal
import ExactSeeds.Prep.Statement.KeyIdeal
/-! # A program computes a batch, or a run of key generation, under each layout -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep
open Classical Finset Function Common Batch
open SeedEngine (Setting)

variable {G : Setting} [G.Chosen]
theorem plain_loose {P : G.Program} (h : Plain P) (p) : ¬ P.Loose p := fun ⟨_, _, _, e⟩ => by
  have := h.roles p
  rwa [e] at this
theorem sum_laid {P : G.Program} {ℓ : Placing G} {p S term ws cut fixed} (h : (laid P ℓ).role p = .sum S term ws cut fixed) :
    ∃ ws', P.role p = .sum S term ws' cut fixed := by
  change roleIn _ (P.role p) = _ at h
  cases e : P.role p <;> rw [e] at h <;> cases h
  exact ⟨_, rfl⟩
/-- The rules on plain programs read no slot. -/
theorem plain_of {P : G.Program} (ℓ : Placing G) (h : Plain P) : Plain (laid P ℓ) := by
  have r := Proof.relays G P ℓ (plain_loose h)
  refine ⟨fun p => ?_, fun c => congrArg (Option.map _) (h.claims c), h.tests, r.knows ▸ h.carried, fun s o u e => ?_, h.reads,
    r.sealed ▸ h.bare⟩
  · have a := h.roles p
    have e : (laid P ℓ).role p = roleIn (ℓ.place p) (P.role p) := rfl
    rw [e]
    cases k : P.role p <;> rw [k] at a <;> exact a
  · obtain ⟨u', k, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.outputs s o u' k

section Batches
variable {N : ℕ} {B : Batch.Program N} {Δ : Dealing B}
/-- The link and the reading of the program `P`, for all programs. -/
def Link.at (K : Link G Δ) (P : G.Program) : Link G Δ :=
  ⟨K.Spare, fun _ => K.spare P, fun _ => K.pieces P, fun _ => K.build P, fun _ => K.enters P, fun _ => K.named P, fun _ => K.read P,
    fun _ => K.Exact P⟩
def Reading.at (L : Reading G N) (P : G.Program) : Reading G N :=
  ⟨fun _ => L.req P, fun _ => L.kept P, fun _ => L.fresh P, fun _ => L.wire P, fun _ => L.gives P⟩
theorem prepares_laid {K : Link G Δ} {L : Reading G N} {A : Mat} {P : G.Program} {ℓ : Placing G}
    (h : Prepares (K.at (laid P ℓ)) (L.at (laid P ℓ)) A P) : Prepares K L A (laid P ℓ) := by
  have r := Proof.relays G P ℓ (plain_loose h.plain)
  refine ⟨plain_of ℓ h.plain, h.streams, h.rounds, h.early, fun g x e n ε ξ κ o a b => ?_⟩
  intro z old run c
  obtain ⟨h₁, h₂, h₃⟩ := h.values g x e n ε ξ κ o (r.values ▸ a) b c
  simp only [run, r.run, r.opens, r.truth, r.privately, r.own, r.summed, r.gap, r.pub, r.wire]
  refine ⟨h₁, fun p S term ws cut fixed y k => ?_, fun d => ⟨(h₃ d).1, fun t₁ t₂ => ⟨((h₃ d).2 t₁ t₂).1, fun s o u k => ?_⟩⟩⟩
  · obtain ⟨ws', k⟩ := sum_laid k
    exact h₂ p S term ws' cut fixed y k
  · obtain ⟨u', k', rfl⟩ := Option.map_eq_some_iff.1 k
    exact ((h₃ d).2 t₁ t₂).2 s o u' k'
end Batches

section Keys
open ExactSeeds.Prep.Key (Generates)
variable {c g : ℕ}
def keyLink (K : ExactSeeds.Prep.Key.Link G c g) (P : G.Program) : ExactSeeds.Prep.Key.Link G c g :=
  ⟨K.Rest, fun _ => K.rest P, fun _ => K.build P, fun _ => K.seed P, fun _ => K.Ties P, fun _ => K.read P⟩
def keyReading (L : ExactSeeds.Prep.Key.Reading G) (P : G.Program) : ExactSeeds.Prep.Key.Reading G :=
  ⟨fun _ => L.wire P, fun _ => L.shows P⟩
theorem generates_laid {K : ExactSeeds.Prep.Key.Link G c g} {L : ExactSeeds.Prep.Key.Reading G} {E : Rho → Mat} {P : G.Program}
    {ℓ : Placing G} (h : Generates (keyLink K (laid P ℓ)) (keyReading L (laid P ℓ)) E P) : Generates K L E (laid P ℓ) := by
  have r := Proof.relays G P ℓ (plain_loose (P := { P with test := fun _ _ => True }) h.plain :)
  refine ⟨plain_of ℓ h.plain, ⟨fun p S term ws cut fixed k => ?_, fun s x => congrArg (Option.map _) (h.alone.2 s x)⟩, h.streams,
    h.first, h.stay, h.early, fun a x e n y κ v m t b => ?_⟩
  · obtain ⟨ws', k⟩ := sum_laid k
    exact h.alone.1 _ _ _ _ _ _ k
  intro run ties
  obtain ⟨h₁, h₂⟩ := h.values a x e n y κ (r.values ▸ v) m t b
  simp only [run, r.run, r.opens, r.truth, r.gap, r.pub, r.wire, r.before]
  refine ⟨h₁, fun d => ⟨(h₂ d).1, fun w => ⟨((h₂ d).2 w).1, fun k hk => ?_⟩⟩⟩
  obtain ⟨a₁, a₂, a₃⟩ := ((h₂ d).2 w).2 k hk
  refine ⟨a₁, a₂, fun s o u k => ?_⟩
  obtain ⟨u', k', rfl⟩ := Option.map_eq_some_iff.1 k
  exact a₃ s o u' k'
end Keys
end ExactSeeds.SlotBatch.Prep
