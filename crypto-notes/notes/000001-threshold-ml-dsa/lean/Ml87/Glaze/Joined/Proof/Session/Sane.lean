import Ml87.Glaze.Joined.Proof.Session.Cells
-- A copy of `Glaze.Joined.Proof.Session.Sane` at the constants of ML-DSA-87.
/-! # Sessions: what holds of the simulator's state while no mark is set -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (k : Public)

/-! ## Walks in a table -/
/-- The digest `e` hashes the list `cms` and the root. -/
def Lists (t : Table Γ) (e : Dig) (cms : Party Γ.ρ → Option Dig) (root : Dig) : Prop := ∃ list, t (.bound list root) = some e ∧ t (.padsListed cms) = some list
/-- The table holds the way from `x` down to the leaf at place `p` of a tree of depth `d`. -/
def Way (t : Table Γ) : ℕ → ℕ → Dig → Dig → Prop
  | 0, _, x, leaf => x = leaf
  | d + 1, p, x, leaf => ∃ l r, t (.sumTree l r) = some x ∧ if p < 2 ^ d then Way t d p l leaf else Way t d (p - 2 ^ d) r leaf
def Summed (t : Table Γ) (id : Sid) (B : Order Γ) (b : ℕ) (root : Dig) (n : ℕ) (sum : Pad 11) : Prop :=
  ∃ leaf, Way t B.depth n root leaf ∧ t (.sumLeaf id b n sum) = some leaf
/-- Each commitment of the list opens to its seed. -/
def Opens (t : Table Γ) (id : Sid) (b : ℕ) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Option Dig) (seeds : Party Γ.ρ → B32) : Prop :=
  ∀ l ∈ S, cms l ≠ none ∧ t (.padCommit id l b (seeds l)) = cms l
def Pads (t : Table Γ) (id : Sid) (b : ℕ) (S : Finset (Party Γ.ρ)) (seeds : Party Γ.ρ → B32) (n : ℕ) (pads : Party Γ.ρ → Pad 11) : Prop :=
  ∀ l ∈ S, t (.cellPad id l b (seeds l) n) = some (pads l)

/-! ## Views, scores and stages -/
/-- The view of `i` on a block, with its content. -/
def Bound (s : Sim Γ) (id : Sid) (p : Pool Γ) (b : ℕ) (i : Party Γ.ρ) (v : Bytes × Dig) (ct : Dig) : Prop :=
  s.view (id, b, i) = some v ∧ s.table (.content id (p.tossed.elim 0 (·.tag)) b p.set (muOf g k.pk v.1) v.2) = some ct
variable {U Z} in
/-- Party `i` scored at `ch` and sent `o`. -/
def Sent (s : Sim Γ) (c : Core U Z) (id : Sid) (B : Order Γ) (n : ℕ) (i : Party Γ.ρ) (ch : Chal) (o : Score) : Prop :=
  s.sent (id, n) i = some o ∧ ∃ z ∈ slotAt c id B n, z.scored i = some ch
/-- The tests of Prove passed at `i`: the view opens to a list with the own commitment, and steering on the opened sum gives `x`. -/
def Picked (s : Sim Γ) (id : Sid) (p : Pool Γ) (b n : ℕ) (i : Party Γ.ρ) (v : Bytes × Dig) (x : Dig × Chal) : Prop :=
  x.2 = ballOf g x.1 ∧ ∃ cms root seeds sum pads, Lists s.table v.2 cms root ∧ Opens s.table id b p.set cms seeds ∧ Pads s.table id b p.set seeds n pads ∧
    Summed s.table id p.order b root n sum ∧ pickAt g p.order.rules k (muOf g k.pk v.1) (sum - ∑ l ∈ p.set, pads l) = some x.1 ∧ cms i = commits s (id, b, i)
/-- A message that some run approved for the key. -/
def Approved (w : Log (scheme Γ)) (m : Bytes) : Prop := ∃ i run r, w.Started i run (.sign r) ∧ r.share = holding k ∧ m = r.msg
def stageOf (t : Top Γ) (id : Sid) (b : ℕ) (i : Party Γ.ρ) : Option (Stage Γ) := ((t.2 i).pools id).map (·.stage b)
/-- The view in the ledger of `i` is the one that the simulator noted. -/
def Viewed (s : Sim Γ) (id : Sid) (p : Pool Γ) (b : ℕ) (i : Party Γ.ρ) (v : View) : Prop :=
  Bound g k s id p b i (v.msg, v.e) v.ct ∧ v.mu = muOf g k.pk v.msg ∧ s.table (.padCommit id i b v.seed) = commits s (id, b, i)
variable {U Z} in
def StageOk (s : Sim Γ) (c : Core U Z) (id : Sid) (p : Pool Γ) (b : ℕ) (i : Party Γ.ρ) : Stage Γ → Prop
  | .fresh => s.made (id, b, i) = none
  | .committed => s.made (id, b, i) ≠ none ∧ s.view (id, b, i) = none
  | .bound v => Viewed g k s id p b i v ∧ ∀ n < p.order.K, s.sent (id, p.order.number b n) i = none
  | .scored v kept o => Viewed g k s id p b i v ∧ (∀ n < p.order.K, (kept n).elim (s.sent (id, p.order.number b n) i = none)
      fun x => Sent s c id p.order (p.order.number b n) i x.2 (o n) ∧ x.2 = ballOf g x.1) ∧
      ∀ x : Claimed Γ, x.who = i → x.n / p.order.K = b → p.proved x = none
  | .proved ct n x os ℓ => p.order.line.InWindow (∑ l ∈ p.set, os l) ∧ p.proved ⟨p.order.number b n, i, ct, x, os i, ℓ⟩ ≠ none ∧ n < p.order.K
  | .used => s.view (id, b, i) ≠ none
variable {U Z} in
/-- One attempt in the core, beside its pool. -/
structure SlotOk (s : Sim Γ) (id : Sid) (p : Pool Γ) (b n : ℕ) (ω : Party Γ.ρ → Spin Γ.R) (z : (Γ.test U Z).Slot) : Prop where
  opened : ∀ i, z.images i ≠ none ↔ s.view (id, b, i) ≠ none
  drawn : ∀ i, z.images i = (z.drawn i).map (fun y => image k.1.2 y.2.2) ∧ ∀ y ∈ z.drawn i, y.1 = (ω i).at n
  scored : ∀ i, (z.scored i ≠ none ↔ s.sent (id, p.order.number b n) i ≠ none) ∧ (z.scored i ≠ none ↔ z.scores i ≠ none) ∧
    (z.scored i ≠ none → z.images i ≠ none ∧ p.shares (p.order.number b n) ≠ none)
  bit : ∀ i ch x y, z.scored i = some ch → z.scores i = some x → z.drawn i = some y →
    x.2 = decide (¬ y.2.1.1.Proves p.order.line y.2.1.2.1 ch y.2.1.2.2.1 x.1)
  shown : (z.shown ≠ none ↔ ∀ i ∈ p.set \ U.1, z.scored i ≠ none) ∧ ∀ v ∈ z.shown,
    (v : Score) = ∑ l ∈ p.set \ U.1, (s.sent (id, p.order.number b n) l).getD 0 + knownPart U p (p.order.number b n)
  closed : z.closed ≠ none → (id, b) ∈ s.closed
variable {U Z} in
/-- One block in the core, beside its pool. -/
structure BlockOk (t : Top Γ) (s : Sim Γ) (id : Sid) (p : Pool Γ) (b : ℕ) (ω : Party Γ.ρ → Spin Γ.R) (y : (Γ.test U Z).Head × (ℕ → (Γ.test U Z).Slot)) : Prop where
  team : y.1.team.set = p.set ∧ y.1.team.named = j ∧ y.1.team.order = p.order
  tossed : y.1.entries = p.cheating U b ∧ y.1.tossed = ω
  slots : ∀ n < p.order.K, SlotOk k s id p b n ω (y.2 n)
  released : y.1.released → ∀ i ∈ p.set \ U.1, stageOf t id b i = some .used
/-- One pool in the simulator. -/
structure PoolOk (t : Top Γ) (s : Sim Γ) (c : Core U Z) (id : Sid) (p : Pool Γ) : Prop where
  size : #p.set = p.order.line.T' ∧ p.order.size < 2 ^ 17 ∧ p.joined ⊆ p.set
  entries : (∀ l, p.entries l ≠ none → l ∈ p.set) ∧ (p.tossed ≠ none → ∀ l ∈ p.set, p.entries l ≠ none)
  hidden : ∀ i ∉ U.1, (i ∈ p.joined ↔ p.entries i ≠ none) ∧ (i ∈ p.joined ↔ (t.2 i).pools id ≠ none) ∧
    (i ∈ p.joined → (id, p.order) ∈ joins t.1 ∧ Γ.Δ.listed p.set p.order.row)
  range : (∀ b, p.spins b ≠ none → p.tossed ≠ none ∧ b < p.order.blocks) ∧ ∀ n, p.shares n ≠ none → p.tossed ≠ none ∧ n < p.order.size
  even : ¬ Off p
  blocks : ∀ b ω, p.spins b = some ω → ∃ y ∈ blockAt c id b, BlockOk j k t s id p b ω y
  provedHidden : ∀ x : Claimed Γ, x.who ∉ U.1 → p.proved x ≠ none → x.who ∈ p.set ∧ ∃ b m v, (x.n = p.order.number b m ∧ m < p.order.K) ∧
    Bound g k s id p b x.who v x.ct ∧ Sent s c id p.order x.n x.who x.pick.2 x.o ∧ Picked g k s id p b m x.who v x.pick ∧ ∃ u ∈ p.links, x.link = u (x.n / 4) x.who
  provedCorrupt : ∀ (x : Claimed Γ) r, x.who ∈ U.1 → p.proved x = some r → ∃ τ ∈ p.tossed, ∃ ω ∈ p.spins (x.n / p.order.K), p.shares x.n ≠ none ∧
    ∃ u ∈ p.links, ∃ e ∈ (p.entries x.who).bind (· x.n),
      e.entry.Proves p.order.line ((ω x.who).at (x.n % p.order.K)) x.pick.2 r (x.o - p.part x.n x.who) ∧
      x.link = if x.who ∈ p.joined then u (x.n / 4) x.who else linkOf τ.lam e.E e.μ
  /-- A view of the lead whose list holds its own commitment, and whose commitments all have seeds in the table, was steered. -/
  closes : ∀ b v cms root seeds, s.view (id, b, lead U p.set j) = some v → Lists s.table v.2 cms root → Opens s.table id b p.set cms seeds →
    cms (lead U p.set j) = commits s (id, b, lead U p.set j) → (id, b) ∈ s.closed
  closed : ∀ b, (id, b) ∈ s.closed → ∃ v cms root seeds, s.view (id, b, lead U p.set j) = some v ∧ Lists s.table v.2 cms root ∧
    Opens s.table id b p.set cms seeds ∧ ∀ n < p.order.K, ∀ sum, Summed s.table id p.order b root n sum → ∃ pads, Pads s.table id b p.set seeds n pads ∧
      ∃ z ∈ slotAt c id p.order (p.order.number b n), ∃ f,
        z.closed = some ((pickAt g p.order.rules k (muOf g k.pk v.1) (sum - ∑ l ∈ p.set, pads l)).map (ballOf g), f) ∧
        (f ∨ ∃ l ∈ p.set \ U.1, cms l ≠ commits s (id, b, l))
/-- The state of the simulator and of the core, beside the log and the ledgers. -/
structure Sane (t : Top Γ) (s : Sim Γ) (c : Core U Z) : Prop where
  pub : t.1.pub.1 = k
  pools : ∀ id, ∀ p ∈ s.pools id, PoolOk U Z j g k t s c id p
  ledgers : ∀ i id, ∀ h ∈ (t.2 i).pools id, i ∉ U.1 ∧ ∃ p ∈ s.pools id, h.set = p.set ∧ h.order = p.order ∧
    (h.tag ≠ none → h.tag = p.tossed.map (·.tag)) ∧ ∀ b, StageOk g k s c id p b i (h.stage b) ∧ (h.stage b ≠ .fresh → h.tag ≠ none ∧ b < p.order.blocks)
  approved : ∀ i run M, (t.2 i).approved run = some M → Approved k t.1 M
  cap : ∑ x ∈ joins t.1, x.2.size ≤ N.a
  /-- The blocks of the core are the blocks of pools whose toss was read. -/
  places : ∃ F : Finset (Sid × ℕ), c.1.attempts = ∑ x ∈ F, (s.pools x.1).elim 0 (·.order.K) ∧ (∀ x, x ∈ F ↔ ∃ p ∈ s.pools x.1, p.spins x.2 ≠ none) ∧
    ∀ a, c.1.blocks a ≠ none → ∃ x ∈ F, a = place x.1 x.2
  count : ∃ F ⊆ answers t.1, c.1.releases = #F ∧ ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used
  msgs : (∀ m ∈ c.2, Approved k t.1 m) ∧ ∃ F : Finset (ℕ × ℕ), c.2.length = #F ∧
    ∀ x ∈ F, ∃ y ∈ c.1.blocks x.1, x.2 < y.1.team.order.K ∧ (y.2 x.2).closed ≠ none
  made : ∀ id b i, s.made (id, b, i) ≠ none → (∃ x ∈ stageOf t id b i, x ≠ .fresh) ∧ ∃ p ∈ s.pools id, p.spins b ≠ none
  view : ∀ id b i, ∀ v ∈ s.view (id, b, i), Approved k t.1 v.1 ∧ s.made (id, b, i) ≠ none ∧ (∃ sd, s.table (.padCommit id i b sd) = commits s (id, b, i)) ∧
    ∃ p ∈ s.pools id, ∃ ct, Bound g k s id p b i v ct
  sent : ∀ id n i, s.sent (id, n) i ≠ none → ∃ p ∈ s.pools id, ∃ b m, (n = p.order.number b m ∧ m < p.order.K) ∧ s.view (id, b, i) ≠ none
  closedPool : ∀ id b, (id, b) ∈ s.closed → s.pools id ≠ none
  /-- A hidden party that answered under a label had proved, and had checked the members before it. -/
  bare : ∀ lab l, s.bare lab l ≠ none → l ∉ U.1 ∧ ∃ id b m ct x os ls, ∃ p ∈ s.pools id, m < p.order.K ∧
    s.table (.label ct m (onSet p.set os) (onSet p.set ls)) = some lab ∧
    (∀ l' ∈ insert l (before p.set l), p.proved ⟨p.order.number b m, l', ct, x, os l', ls l'⟩ ≠ none) ∧ stageOf t id b l = some .used
  /-- A digest has one preimage. -/
  unique : ∀ z w z' w' v, s.table z = some w → s.table z' = some w' → out z w = some v → out z' w' = some v → z = z'
  /-- A commitment of a hidden party is that of one place, and it has no preimage until it opens. -/
  fresh : ∀ x v, commits s x = some v → (∀ x', commits s x' = some v → x' = x) ∧
    ∀ z w, s.table z = some w → out z w = some v → s.view x ≠ none ∧ ∃ sd, z = .padCommit x.1 x.2.2 x.2.1 sd

end Glaze.Game.Joined.Sess
