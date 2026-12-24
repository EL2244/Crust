import ExactSeeds.Proof.RulesBase
/-! # What the bookkeeping of the parties guarantees at each read of the values -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

section Words
variable (Γ : Profile) (C : Finset (Fin Γ.N)) {τ : Type} (T : Name → τ → Tops)
/-- Party `j` has sent its step at the view `v` of the request `r`. -/
def HasSent (st : State Γ.N τ) (j : Fin Γ.N) (r : RunReq Γ.N) (v : List Reply) : Prop :=
  ∃ x ∈ (st.party j).runs, x.req = r ∧ x.sent = true ∧ v <+: x.view
/-- Some honest party has sent its step at this view. -/
def Holds (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) : Prop := ∃ j, j ∉ C ∧ HasSent Γ st j r v
/-- Place `k` of Low may have shown at this view. -/
def Showed (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (k : Fin (6 * 256)) : Prop :=
  Holds Γ C st r v ∧ (Γ.late = true → ∃ P ⊆ r.O, Γ.Opens r.O k P ∧ ∀ j ∈ P, j ∉ C → HasSent Γ st j r v)
/-- The rows of Top and of the low part are true with no mark, and Mark has run on the nonce. -/
def LowRows (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (a : ℕ) : Prop :=
  ∃ w s φ s' φ' rest x, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest ∧ #r.O = Γ.T ∧
    r.attempts[a]? = some x ∧ Sent Γ C st r (v.take 4) ∧ φ a = 0 ∧ w a = T x st.values ∧ st.errors x false = some 0 ∧
    (r, v.take 1, a, .shifts (s a)) ∈ st.seen ∧ (r, v.take 2, a, .marks (φ a)) ∈ st.seen ∧
    ∃ y, (r, v.take 4, a, .marks y) ∈ st.seen
/-- The rows of the nonce are true with no mark. -/
def NonceRows (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (a : ℕ) : Prop :=
  ∃ w s φ s' φ' rest x, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest ∧
    r.attempts[a]? = some x ∧ φ' a = 0 ∧ st.errors x true = some 0 ∧
    (r, v.take 3, a, .shifts (s' a)) ∈ st.seen ∧ (r, v.take 4, a, .marks (φ' a)) ∈ st.seen
end Words

/-- The facts that hold in each state which the steps reach. -/
structure Facts (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) {τ : Type} (E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st : State Γ.N τ) : Prop where
  /-- A batch that has passed went on and was not spoiled. -/
  passed : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b
  /-- A batch goes on only with parts that are new, or unread and from batches that passed. -/
  go : ∀ b B, MayGo Γ C cap st b B → (∀ k, (partsOf B.req k).Nodup) ∧
    (∀ k, ∀ x ∈ partsOf B.req k, if x.1 = b then x.2 < newOf B.req k else Passed st x.1 ∧ Makes st k x) ∧
    (∀ x ∈ partsOf B.req .kept, ∀ a, st.owner x = some a → Γ.carry = true ∧ Passed st a.1 ∧ st.errors a true = none) ∧
    ∀ x ∈ partsOf B.req .fresh, ∀ b', Going st b' → ¬ Names st b' .fresh x
  /-- An attempt settles only if its batch has passed and it still owns its kept part. -/
  settle : ∀ i r, i ∉ C → (MayStart Γ st i r ∨ ∃ (n : ℕ) (v : List Reply), (st.party i).runs[n]? = some ⟨r, false, v, true⟩) →
    ∀ a ∈ r.attempts, Passed st a.1 ∧ IsAttempt st a ∧ ∃ y, st.owner y = some a
  /-- All that runs on an attempt has one request and one chain of views. -/
  chain : ∀ r r' v v' a, #r.O = Γ.T → #r'.O = Γ.T → Sent Γ C st r v → Sent Γ C st r' v' → a ∈ r.attempts → a ∈ r'.attempts →
    r = r' ∧ (v <+: v' ∨ v' <+: v) ∧ r.attempts.Nodup
  /-- It runs on the message on which the attempt settled. -/
  settled : ∀ r v, #r.O = Γ.T → Sent Γ C st r v → ∀ a ∈ r.attempts, st.settled a = some r.msg
  low : ∀ r v a g, Holds Γ C st r v → stepAt Γ E r v = .low a g →
    LowRows Γ C T st r v a ∧ ∃ y, r.gates[g]? = some y ∧ Passed st y.1 ∧ Makes st .gate y
  band : ∀ r v a g D, Holds Γ C st r v → stepAt Γ E r v = .band a g D → LowRows Γ C T st r v a ∧ NonceRows Γ st r v a ∧
    ∃ u V, v = u ++ [.low V, .pass] ∧ stepAt Γ E r u = .low a g ∧ (r, u, a, .residues V) ∈ st.seen ∧
      D = doubt Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∧ Banded Γ.setting.B (topsIn v a) (E r v.head? a) (lift V)
  release : ∀ r v a, Holds Γ C st r v → stepAt Γ E r v = .release a → LowRows Γ C T st r v a ∧ NonceRows Γ st r v a ∧
    ∃ g u V, u ++ [.low V] <+: v ∧ stepAt Γ E r u = .low a g ∧ (r, u, a, .residues V) ∈ st.seen ∧
      ¬ Shut Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∧ (Decided Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) ∨
        ∃ u' m D, u' <+: v ∧ stepAt Γ E r u' = .band a g D ∧ (r, u', a, .residues m) ∈ st.seen ∧
          BandPasses Γ.setting.B (topsIn v a) (E r v.head? a) (lift V) (lift m))
  /-- An attempt opens its low part under one gate. -/
  oneGate : ∀ r r' v v' a a' g g', Holds Γ C st r v → Holds Γ C st r' v' → stepAt Γ E r v = .low a g →
    stepAt Γ E r' v' = .low a' g' → r.attempts[a]? = r'.attempts[a']? → r = r' ∧ a = a' ∧ g = g'
  /-- A place of a gate shows for one attempt. -/
  onePlace : ∀ r r' v v' a a' g g' k, Showed Γ C st r v k → Showed Γ C st r' v' k → stepAt Γ E r v = .low a g →
    stepAt Γ E r' v' = .low a' g' → r.gates[g]? = r'.gates[g']? → r.attempts[a]? = r'.attempts[a']?

/-- The facts hold under a valid profile with at most `f` corrupt parties. -/
def Rules : Prop := ∀ (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) (τ : Type) (E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st : State Γ.N τ), Γ.Valid → #C ≤ Γ.f → Reach Γ C cap E T st → Facts Γ C cap E T st
/-- What a party has sent stays sent. -/
def Grows : Prop := ∀ (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) (τ : Type) (E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ)
    (T : Name → τ → Tops) (st st' : State Γ.N τ), Next Γ C cap E T st st' → ∀ j r v, HasSent Γ st j r v → HasSent Γ st' j r v
end ExactSeeds.Proof
