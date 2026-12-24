import GyreHelped.Engine.Statement.Lazy
/-! # Agreement at near places, and the states on which it is enough -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField}

/-- Two tables agree at the near places of one dealing. -/
def NearDeal (r : Run p) (d : Dealing p) (ω ω' : Table p L) : Prop :=
  ∀ k a b x, Near p x → ω.streams r d k a b x = ω'.streams r d k a b x
/-- Two tables agree at the low places of one dealing, between helpers. -/
def LowDeal (r : Run p) (d : Dealing p) (ω ω' : Table p L) : Prop :=
  ∀ k a b x, Low x → ω.streams r d k (.inl a) (.inl b) x = ω'.streams r d k (.inl a) (.inl b) x
theorem NearDeal.low {r : Run p} {d : Dealing p} {ω ω' : Table p L} (h : NearDeal r d ω ω') : LowDeal r d ω ω' :=
  fun k a b x hx => h k _ _ x ⟨hx.1.trans (by omega), hx.2.trans (by norm_num)⟩
/-- Two tables agree on the cell of a signing batch. -/
def NearBatch (rid : Rid p) (ω ω' : Table p L) : Prop := LowDeal rid.run (.inl (rid.task, rid.nonces)) ω ω'
/-- Two tables agree on the cell of a run. -/
structure NearKey (r : Run p) (ω ω' : Table p L) : Prop where
  (streams : NearDeal r (.inr ()) ω ω') (key : ω.key r = ω'.key r) (blind : ω.blind r = ω'.blind r)
/-- The counts that a process has dealt are small. -/
def Few {κ : ℕ} (x : Proc p κ) : Prop := ∀ c ∈ x.counts, c.random ≤ 2 ^ 24 ∧ c.cover ≤ 2 ^ 24
/-- A state whose processes dealt small counts and whose takes name a level of at most `M` lanes. -/
structure Tidy (s : State p L) : Prop where
  (batches : ∀ x ∈ s.batches, Few x) (keys : ∀ x ∈ s.keys, Few x) (takes : ∀ y ∈ s.takes, y.2.1.req.level ≤ p.M)

/-- **The simulator's answer reads the two cells alone.** -/
def Local : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (g n : ℕ) pk
    (ω ω' : Table p L) (mv : Move p L) (z : SimState p L), p.Ok → L.ℓ * sl.d ≤ 3124 → Tidy z.s →
  (∀ rid, batchOf z.s mv = some rid → NearBatch rid ω ω') → (∀ r, runOf z.s mv = some r → NearKey r ω ω') →
  simAnswer H expandA sl g n pk ω mv z = simAnswer H expandA sl g n pk ω' mv z
/-- **The simulator's answer keeps the state tidy.** -/
def Keeps : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (g n : ℕ) pk
    (ω : Table p L) (mv : Move p L) (z : SimState p L), p.Ok → L.ℓ * sl.d ≤ 3124 → Tidy z.s →
  Leaves (fun r => Tidy r.2.s) (simAnswer H expandA sl g n pk ω mv z)
end GyreHelped.Engine.Lazy
