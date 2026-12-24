import LargeTables.Proof.Join.Blank.Defs
import LargeTables.Proof.Join.Blank.Family
import LargeTables.Proof.Join.Keeps.Keyed
import Common.KeyOnly.Proof.Fixed

/-! # True values against blank ones: the two hosts under fixed oracles, and the forms of a step -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares KeyTest)
open scoped ENNReal

/-- All that is fixed in the comparison for one key that passes its test. -/
structure Case where
  p : Profile
  F : Frame p
  (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key) (dealer : Bool) (g : (z : Z F) → ZV F z)
  (ok : Setup F X C C') (short : Short key) (test : KeyTest key.2)
namespace Case
variable (c : Case)
abbrev S : Mode c.F := star c.C' c.dealer c.key
abbrev B : Mode c.F := blank c.C' c.dealer (shownKey c.key)
/-- The weights under the fixed oracles. -/
def W (d : c.F.Dg) : Frame.Weights := c.g (.inl (.inl (.inr (.weights d))))
/-- A turn in a mode. -/
def turn (M : Mode c.F) (x : Move' c.F) (u : Right c.F) : PMF (x.Ans × Right c.F) := fixed c.g (right c.C c.C' c.N c.X c.ν c.key c.dealer M x u)
def Reached (M : Mode c.F) (u : Right c.F) : Prop := Reach c.C c.C' c.X M (shownKey c.key) u.1
def Live (u : Right c.F) : Prop := Sound c.key c.dealer u.1.2 u.1.1
/-- Two states that are alike, both reached, the first one sound. -/
structure Pair' (μ b : Sums) (u v : Right c.F) : Prop where
  (alike : Alike c.C' c.key.2 μ b u.1 v.1) (stock : u.2 = v.2) (left : c.Reached c.S u) (right : c.Reached c.B v) (live : c.Live u)
  keyed : Keyed c.B (shownKey c.key) v.1.1
/-- The ends of a turn: equal answers, alike states, and no holder falls back to idle. -/
structure Ends {β : Type} (μ b : Sums) (u : Right c.F) (r r' : β × Right c.F) : Prop where
  (answer : r.1 = r'.1) (alike : Alike c.C' c.key.2 μ b r.2.1 r'.2.1) (stock : r.2.2 = r'.2.2)
  idle : ∀ j, r.2.1.1.stage j = .idle → u.1.1.stage j = .idle
/-- The turn sends list 2. -/
def Opens (x : Move' c.F) (u : Right c.F) : Prop := ∃ j n g o l o₁ g₂, x = .collect j n ∧ u.1.1.runs j n = some (.second g o) ∧ u.1.1.stage j = .second l o₁ ∧
  u.1.2.passed j n = some g₂
/-- The turn is a start of the first batch that the functionality takes, whatever the masks are. -/
def Joins (x : Move' c.F) (u : Right c.F) : Prop := ∃ j y, x = .start j (.first, y) ∧ c.dealer = false ∧ j ∉ c.C ∧ u.1.1.stage j = .idle ∧
  ∃ r ∈ (c.turn c.S (.start j (.first, y)) u).support, r.1 ≠ none
/-- A turn with no draw. -/
def Plain (x : Move' c.F) (μ b : Sums) (u v : Right c.F) : Prop := ∃ r r', c.turn c.S x u = .pure r ∧ c.turn c.B x v = .pure r' ∧ c.Ends μ b u r r' ∧
  (¬ c.Opens x u → Early u.1.1 → Early r.2.1.1)
/-- A turn whose draws are the same from all states that are alike to u₀ and v₀. -/
def Sourced (x : Move' c.F) (u₀ v₀ : Right c.F) : Prop := ∃ (Ω Ω' : Type) (ω : PMF Ω) (ω' : PMF Ω') (Rel : Ω → Ω' → Prop)
  (φ : Ω → Right c.F → x.Ans × Right c.F) (φ' : Ω' → Right c.F → x.Ans × Right c.F), Coupled Rel 1 0 ω ω' ∧
  ∀ μ b u v μ₁ b₁ μ₂ b₂, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → c.Pair' μ₂ b₂ u₀ v → (¬ Early u.1.1 → Tied c.key.2 c.W μ b u.1.2) →
    c.turn c.S x u = ω.map (φ · u) ∧ c.turn c.B x v = ω'.map (φ' · v) ∧
    ∀ w w', Rel w w' → w ∈ ω.support → w' ∈ ω'.support → c.Ends μ b u (φ w u) (φ' w' v) ∧ (Early u.1.1 → Early (φ w u).2.1.1)
/-- Plain turns are sourced. -/
theorem sourced_of_plain {x : Move' c.F} {u₀ v₀ : Right c.F} (h : ∀ μ b u v μ₁ b₁, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → (¬ Early u.1.1 → Tied c.key.2 c.W μ b u.1.2) →
    ¬ (c.Opens x u ∧ Early u.1.1) ∧ c.Plain x μ b u v) : c.Sourced x u₀ v₀ := by
  have ne (M) (u : Right c.F) : Nonempty (x.Ans × Right c.F) := ⟨(c.turn M x u).support_nonempty.some⟩
  refine ⟨Unit, Unit, .pure (), .pure (), fun _ _ => True, fun _ u => @epsilon _ (ne c.S u) fun r => c.turn c.S x u = .pure r,
    fun _ v => @epsilon _ (ne c.B v) fun r => c.turn c.B x v = .pure r, Coupled.pure trivial, fun μ b u v μ₁ b₁ μ₂ b₂ p p₁ _ t => ?_⟩
  obtain ⟨no, r, r', e, e', ends, early⟩ := h μ b u v μ₁ b₁ p p₁ t
  have inj {β : Type} {a a' : β} (e : PMF.pure a = PMF.pure a') : a = a' := by
    have : a ∈ (PMF.pure a').support := by rw [← e]; simp
    simpa using this
  have s₁ := @epsilon_spec _ (fun r => c.turn c.S x u = .pure r) ⟨r, e⟩
  have s₂ := @epsilon_spec _ (fun r => c.turn c.B x v = .pure r) ⟨r', e'⟩
  refine ⟨by rw [PMF.pure_map]; exact s₁, by rw [PMF.pure_map]; exact s₂, fun _ _ _ _ _ => ?_⟩
  beta_reduce
  rw [← inj (e.symm.trans s₁), ← inj (e'.symm.trans s₂)]
  exact ⟨ends, fun h => early (fun o => no ⟨o, h⟩) h⟩
/-- The masks r of j on their wider range, with the masks m as they are. -/
def wideR (j : c.p.Party) : PMF c.F.setting.Priv := do
  let a ← unif (c.F.Keys × c.F.σ × c.F.bits.Lane → Fin (2 ^ 33 + 8)); let x ← masks
  let r {V : Type} [NatCast V] (old : c.F.Masks V) : c.F.Masks V := (fun i => if Leads c.F c.C' (.inl i.1) j ∧ i ∈ Set.range c.F.keyAt then (a i).val else old.1 i, old.2)
  pure (r x.1, r x.2)
end Case

end LargeTables.Run.Blank
