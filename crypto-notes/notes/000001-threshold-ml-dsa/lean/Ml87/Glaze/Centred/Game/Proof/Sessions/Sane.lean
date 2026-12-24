import Ml87.Glaze.Centred.Game.Proof.Sessions.Cells
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Sane` at the constants of ML-DSA-87.
/-! # Sessions: what holds of the simulator's state while no hash value has collided -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (k : Public)

/-- The point at which the content of a view is hashed. -/
def ctPoint (id : B32) (p : Pool Γ) (b : ℕ) (v : View Γ) : Ora Γ :=
  .content id (p.tag.getD 0) b (muOf g k.pk v.msg) (fun l => if l ∈ p.set then some (v.cms l) else none) v.sums
/-- The view of `i` on a block, with its content. -/
def Bound (s : Sim Γ) (id : B32) (p : Pool Γ) (b : ℕ) (i : Party Γ.ρ) (v : View Γ) (ct : Dig) : Prop :=
  s.view (id, b, i) = some v ∧ s.table (ctPoint g k id p b v) = some ct
variable {U Z} in
/-- The attempt `n` of a pool in the core. -/
def slotAt (s : Sim Γ) (c : Core U Z) (id : B32) (n : ℕ) : Option (Γ.test U Z).Slot := c.1.1 (s.place id n)
variable {U Z} in
/-- Party `i` scored at `ch` and sent `o`. -/
def Sent (s : Sim Γ) (c : Core U Z) (id : B32) (n : ℕ) (i : Party Γ.ρ) (ch : Chal) (o : Score) : Prop :=
  s.sent (id, n) i = some o ∧ ∃ z ∈ slotAt s c id n, z.scored i = some ch
/-- A message that some run approved for the key. -/
def Approved (w : Log (scheme Γ)) (m : Bytes) : Prop :=
  ∃ i run r, w.Started i run (.sign r) ∧ r.share = holding k ∧ m = r.msg
def stageOf (t : Top Γ) (id : B32) (b : ℕ) (i : Party Γ.ρ) : Option (Stage Γ) := ((t.2 i).pools id).map (·.stage b)
variable {U Z} in
def StageOk (s : Sim Γ) (c : Core U Z) (id : B32) (p : Pool Γ) (b : ℕ) (i : Party Γ.ρ) : Stage Γ → Prop
  | .fresh => s.made (id, b, i) = none
  | .committed cm => (∃ x, s.made (id, b, i) = some (cm, x)) ∧ s.view (id, b, i) = none
  | .bound v ct => Bound g k s id p b i v ct ∧ ∀ n < p.order.K, s.sent (id, p.order.number b n) i = none
  | .scored ct picks o => (∃ v, Bound g k s id p b i v ct) ∧ (∀ n < p.order.K, (picks n).elim (s.sent (id, p.order.number b n) i = none)
      fun ch => Sent s c id (p.order.number b n) i ch (o n)) ∧
      (∀ n < p.order.K, ∀ ct' ch x, p.proved (p.order.number b n, i, ct', ch, x) = none) ∧ ∀ n, picks n ≠ none → n < p.order.K
  | .proved ct n ch os => (∃ v, Bound g k s id p b i v ct) ∧ Sent s c id (p.order.number b n) i ch (os i) ∧
      (Γ.row p.order.row).InWindow (∑ l ∈ p.set, os l) ∧ p.proved (p.order.number b n, i, ct, ch, os i) ≠ none ∧ n < p.order.K
  | .used => s.view (id, b, i) ≠ none
variable {U Z} in
/-- One attempt in the core, beside its pool. -/
structure SlotOk (t : Top Γ) (s : Sim Γ) (id : B32) (p : Pool Γ) (b : ℕ) (n : ℕ) (ω : Party Γ.ρ → Twist Γ.R)
    (z : (Γ.test U Z).Slot) : Prop where
  team : z.team.set = p.set ∧ z.team.named = j ∧ z.team.order = p.order
  tossed : z.tossed = some (fun l => if l ∈ U.1 then (p.entries l).bind (· (p.order.number b n)) else none, ω)
  opened : ∀ i, z.images i ≠ none ↔ s.view (id, b, i) ≠ none
  drawn : ∀ i, z.images i = (z.drawn i).map (fun y => image k.1.2 y.2.2) ∧ ∀ y ∈ z.drawn i, y.1 = ω i
  scored : ∀ i, (z.scored i ≠ none ↔ s.sent (id, p.order.number b n) i ≠ none) ∧ (z.scored i ≠ none ↔ z.scores i ≠ none) ∧
    (z.scored i ≠ none → z.images i ≠ none ∧ p.shares (p.order.number b n) ≠ none)
  bit : ∀ i ch x y, z.scored i = some ch → z.scores i = some x → z.drawn i = some y →
    x.2 = decide (¬ y.2.1.1.Proves (Γ.row p.order.row) y.2.1.2.1 ch y.2.1.2.2.1 x.1)
  shown : (z.shown ≠ none ↔ ∀ i ∈ p.set \ U.1, z.scored i ≠ none) ∧ ∀ v ∈ z.shown, ∀ E ∈ p.shares (p.order.number b n),
    (v : Score) = ∑ l ∈ p.set \ U.1, (s.sent (id, p.order.number b n) l).getD 0 + ∑ l ∈ p.set ∩ U.1, E l
  closed : z.closed ≠ none ↔ (id, b) ∈ s.closed
  lead : ∀ ch, z.scored (lead U p.set j) = some ch → ∃ f, z.closed = some (some ch, f)
  released : z.released → ∀ i ∈ p.set \ U.1, stageOf t id b i = some .used
/-- One pool in the simulator. -/
structure PoolOk (t : Top Γ) (s : Sim Γ) (c : Core U Z) (id : B32) (p : Pool Γ) : Prop where
  size : #p.set = (Γ.row p.order.row).T' ∧ p.order.size < 2 ^ 16 ∧ p.joined ⊆ p.set
  entries : (∀ l, p.entries l ≠ none → l ∈ p.joined) ∧ (p.tag ≠ none → ∀ l ∈ p.set, p.entries l ≠ none)
  hidden : ∀ i ∉ U.1, (i ∈ p.joined ↔ p.entries i ≠ none) ∧ (i ∈ p.joined ↔ (t.2 i).pools id ≠ none)
  base : (s.base id ≠ none ↔ ∃ i ∈ p.joined, i ∉ U.1) ∧ ∀ β ∈ s.base id, β + p.order.size ≤ s.next
  range : ∀ n, (p.twists n ≠ none → p.tag ≠ none ∧ n < p.order.size) ∧ (p.shares n ≠ none → n < p.order.size)
  slots : ∀ b n ω, n < p.order.K → p.twists (p.order.number b n) = some ω →
    ∃ z ∈ slotAt s c id (p.order.number b n), SlotOk j k t s id p b n ω z
  provedHidden : ∀ n l ct ch o, l ∉ U.1 → p.proved (n, l, ct, ch, o) ≠ none →
    l ∈ p.set ∧ ∃ b m v, (n = p.order.number b m ∧ m < p.order.K) ∧ Bound g k s id p b l v ct ∧ Sent s c id n l ch o
  provedCorrupt : ∀ n l ct ch o r, l ∈ U.1 → p.proved (n, l, ct, ch, o) = some r → ∃ ω ∈ p.twists n, ∃ E ∈ p.shares n,
    ∃ e ∈ (p.entries l).bind (· n), e.Proves (Γ.row p.order.row) (ω l) ch r (o - E l)
  /-- A view of the lead whose commitments all have seeds in the table was steered. -/
  closes : ∀ b v, s.view (id, b, lead U p.set j) = some v →
    (∀ l ∈ p.set, ∃ sd, s.table (.padCommit id l b sd) = some (v.cms l)) → (id, b) ∈ s.closed
  closed : ∀ b, (id, b) ∈ s.closed → ∃ v, ∃ seeds : Party Γ.ρ → B32, s.view (id, b, lead U p.set j) = some v ∧
    (∀ l ∈ p.set, s.table (.padCommit id l b (seeds l)) = some (v.cms l)) ∧ ∀ n < p.order.K, ∃ pads : Party Γ.ρ → Pad 11,
      (∀ l ∈ p.set, s.table (.cellPad id l b (seeds l) n) = some (pads l)) ∧ ∃ z ∈ slotAt s c id (p.order.number b n), ∃ f,
        z.closed = some (pickAt g p.order.rules k (muOf g k.pk v.msg) (v.sums n - ∑ l ∈ p.set, trim p.order.rules.ten (pads l)), f) ∧
        (f ∨ ∃ l ∈ p.set \ U.1, ∀ x ∈ s.made (id, b, l), x.1 ≠ v.cms l)
  /-- A hidden party joins listed sets only. -/
  listed : s.base id ≠ none → Γ.Δ.listed p.set p.order.row
/-- The state of the simulator and of the core, beside the log and the ledgers. -/
structure Sane (t : Top Γ) (s : Sim Γ) (c : Core U Z) : Prop where
  pub : t.1.pub.1 = k
  pools : ∀ id, ∀ p ∈ s.pools id, PoolOk U Z j g k t s c id p
  ledgers : ∀ i id, ∀ h ∈ (t.2 i).pools id, i ∉ U.1 ∧ ∃ p ∈ s.pools id, h.set = p.set ∧ h.order = p.order ∧
    (h.tag ≠ none → h.tag = p.tag) ∧ ∀ b, StageOk g k s c id p b i (h.stage b) ∧ (h.stage b ≠ .fresh → h.tag ≠ none ∧ b < p.order.blocks)
  approved : ∀ i run M, (t.2 i).approved run = some M → Approved k t.1 M
  bases : (∀ id, s.base id ≠ none → s.pools id ≠ none) ∧ ∀ id id', id ≠ id' → ∀ β ∈ s.base id, ∀ β' ∈ s.base id',
    ∀ p ∈ s.pools id, ∀ p' ∈ s.pools id', β + p.order.size ≤ β' ∨ β' + p'.order.size ≤ β
  next : (∃ F ⊆ joins t.1, s.next = ∑ x ∈ F, x.2.size ∧ ∀ x ∈ F, s.base x.1 ≠ none) ∧ ∑ x ∈ joins t.1, x.2.size ≤ N.a
  places : ∀ a, c.1.1 a ≠ none → a < N.a ∧ ∃ id n, ∃ p ∈ s.pools id, s.base id ≠ none ∧ p.twists n ≠ none ∧ a = s.place id n
  count : ∃ F ⊆ answers t.1, c.1.2 = #F ∧ ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used
  msgs : (∀ m ∈ c.2, Approved k t.1 m) ∧ ∃ F : Finset ℕ, c.2.length = #F ∧ ∀ a ∈ F, ∃ z ∈ c.1.1 a, z.closed ≠ none
  made : ∀ id b i, s.made (id, b, i) ≠ none → (∃ x ∈ stageOf t id b i, x ≠ .fresh) ∧
    ∃ p ∈ s.pools id, ∀ n < p.order.K, p.twists (p.order.number b n) ≠ none
  view : ∀ id b i, ∀ v ∈ s.view (id, b, i), Approved k t.1 v.msg ∧ ∃ padded sd, s.made (id, b, i) = some (v.cms i, padded) ∧
    s.table (.padCommit id i b sd) = some (v.cms i)
  sent : ∀ id n i, s.sent (id, n) i ≠ none →
    ∃ p ∈ s.pools id, ∃ b m, (n = p.order.number b m ∧ m < p.order.K) ∧ s.view (id, b, i) ≠ none
  closedPool : ∀ id b, (id, b) ∈ s.closed → s.pools id ≠ none
  bare : ∀ ct n l, s.bare (ct, n) l ≠ none → l ∉ U.1 ∧ ∃ id b m ch o, ∃ p ∈ s.pools id, (n = p.order.number b m ∧ m < p.order.K) ∧
    p.proved (n, l, ct, ch, o) ≠ none ∧ stageOf t id b l = some .used
  contents : ∀ id tag b mu cms sums id' tag' b' mu' cms' sums' v, s.table (.content id tag b mu cms sums) = some v →
    s.table (.content id' tag' b' mu' cms' sums') = some v →
    (Ora.content id tag b mu cms sums : Ora Γ) = .content id' tag' b' mu' cms' sums'
  commits : ∀ id i b sd v, s.table (.padCommit id i b sd) = some v → (∀ sd', s.table (.padCommit id i b sd') = some v → sd' = sd) ∧
    (s.view (id, b, i) = none → ∀ x ∈ s.made (id, b, i), x.1 ≠ v)

end Glaze.Game.Sess
