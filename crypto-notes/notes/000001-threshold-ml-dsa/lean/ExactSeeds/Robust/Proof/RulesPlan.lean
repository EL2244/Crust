import ExactSeeds.Robust.Proof.RulesBase
/-! # What the bookkeeping of the parties guarantees at each read of the values -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

section Words
variable {Γ : Profile} (C : Finset (Fin Γ.N)) {τ : Type} (T : Name → τ → Tops)
/-- Party `j` has sent its step at the view `v` of the request `r`. -/
def HasSent (st : State Γ τ) (j : Fin Γ.N) (r : Request Γ) (v : List Reply) : Prop :=
  ∃ x ∈ (st.party j).runs, x.req = r ∧ v <+: x.view
/-- Some honest party has sent its step at this view. -/
def Holds (st : State Γ τ) (r : Request Γ) (v : List Reply) : Prop := ∃ j, j ∉ C ∧ HasSent st j r v
/-- The rows of Top and of the low part are true with no mark, and Mark has run on the nonce. -/
def LowRows (st : State Γ τ) (r : Request Γ) (v : List Reply) (a : ℕ) : Prop :=
  ∃ w s φ s' φ' rest x, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest ∧ 2 * Γ.f + 1 ≤ #r.O ∧
    r.attempts[a]? = some x ∧ Sent C st r (v.take 4) ∧ φ a = 0 ∧ w a = T x st.values ∧ st.errors x false = some 0 ∧
    (r, v.take 1, a, .shifts (s a)) ∈ st.seen ∧ (r, v.take 2, a, .marks (φ a)) ∈ st.seen ∧
    ∃ y, (r, v.take 4, a, .marks y) ∈ st.seen
/-- The rows of the nonce are true with no mark. -/
def NonceRows (st : State Γ τ) (r : Request Γ) (v : List Reply) (a : ℕ) : Prop :=
  ∃ w s φ s' φ' rest x, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest ∧
    r.attempts[a]? = some x ∧ φ' a = 0 ∧ st.errors x true = some 0 ∧
    (r, v.take 3, a, .shifts (s' a)) ∈ st.seen ∧ (r, v.take 4, a, .marks (φ' a)) ∈ st.seen
end Words

/-- The facts that hold in each state which the steps reach. -/
structure Facts {Γ : Profile} (C : Finset (Fin Γ.N)) (cap : ℕ) {τ : Type} (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st : State Γ τ) : Prop where
  /-- A batch that has passed went on and was not spoiled. -/
  passed : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b
  /-- A batch goes on only with parts that are new, or unread and from batches that passed. -/
  go : ∀ b B, MayGo C cap st b B → (∀ k, (partsOf B.req k).Nodup) ∧
    (∀ k, ∀ x ∈ partsOf B.req k, if x.1 = b then x.2 < newOf B.req k else Passed st x.1 ∧ Makes st k x) ∧
    (∀ x ∈ partsOf B.req .kept, ∀ a, st.owner x = some a → Γ.carry = true ∧ Passed st a.1 ∧ st.errors a true = none) ∧
    ∀ x ∈ partsOf B.req .fresh, ∀ b', Going st b' → ¬ Names st b' .fresh x
  /-- An attempt settles only if its batch has passed and it still owns its kept part. -/
  settle : ∀ i r, i ∉ C → MayStart st i r → ∀ a ∈ r.attempts, Passed st a.1 ∧ IsAttempt st a ∧ ∃ y, st.owner y = some a
  /-- All that runs on an attempt has one request and one chain of views. -/
  chain : ∀ r r' v v' a, 2 * Γ.f + 1 ≤ #r.O → 2 * Γ.f + 1 ≤ #r'.O → Sent C st r v → Sent C st r' v' → a ∈ r.attempts →
    a ∈ r'.attempts → r = r' ∧ (v <+: v' ∨ v' <+: v) ∧ r.attempts.Nodup
  /-- It runs on the message on which the attempt settled. -/
  settled : ∀ r v, 2 * Γ.f + 1 ≤ #r.O → Sent C st r v → ∀ a ∈ r.attempts, st.settled a = some r.msg
  low : ∀ r v a g, Holds C st r v → stepAt E r v = .low a g →
    LowRows C T st r v a ∧ ∃ y, r.gates[g]? = some y ∧ Passed st y.1 ∧ Makes st .gate y
  band : ∀ r v a g D, Holds C st r v → stepAt E r v = .band a g D → LowRows C T st r v a ∧ NonceRows st r v a ∧
    ∃ u V, v = u ++ [.low V, .tick, .pass] ∧ stepAt E r u = .low a g ∧ (r, u, a, .residues V) ∈ st.seen ∧
      D = doubt Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∧ Banded Γ.setting.B (topsIn v a) (E r v.head? a) (lift V)
  release : ∀ r v a, Holds C st r v → stepAt E r v = .release a → LowRows C T st r v a ∧ NonceRows st r v a ∧
    ∃ g u V, u ++ [.low V] <+: v ∧ stepAt E r u = .low a g ∧ (r, u, a, .residues V) ∈ st.seen ∧
      ¬ Shut Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∧ (Decided Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∨
        ∃ u' m D, u' <+: v ∧ stepAt E r u' = .band a g D ∧ (r, u', a, .residues m) ∈ st.seen ∧
          BandPasses Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) (lift m))
  /-- An attempt opens its low part under one gate. -/
  oneGate : ∀ r r' v v' a a' g g', Holds C st r v → Holds C st r' v' → stepAt E r v = .low a g →
    stepAt E r' v' = .low a' g' → r.attempts[a]? = r'.attempts[a']? → r = r' ∧ a = a' ∧ g = g'
  /-- A gate shows for one attempt. -/
  oneReader : ∀ r r' v v' a a' g g', Holds C st r v → Holds C st r' v' → stepAt E r v = .low a g →
    stepAt E r' v' = .low a' g' → r.gates[g]? = r'.gates[g']? → r.attempts[a]? = r'.attempts[a']?
  /-- An audit lists attempts of runs, on views that the party has held. -/
  audit : ∀ j, ∀ l ∈ (st.party j).audits, ∀ y ∈ l, HasSent st j y.req y.view ∧ y.a < y.req.attempts.length

/-- The facts hold under a valid profile with at most `f` corrupt parties. -/
def Rules : Prop := ∀ (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) (τ : Type) (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st : State Γ τ), Γ.Valid → #C ≤ Γ.f → Reach C cap E T st → Facts C cap E T st
/-- What a party has sent stays sent. -/
def Grows : Prop := ∀ (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) (τ : Type) (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st st' : State Γ τ), Next C cap E T st st' → ∀ j r v, HasSent st j r v → HasSent st' j r v
end ExactSeeds.Robust.Proof
