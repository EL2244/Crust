import Ml87.Glaze.Centred.Game.Proof.Plan
import Ml87.Glaze.Centred.Game.Proof.Sessions.Orders
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Left` at the constants of ML-DSA-87.
/-! # Sessions: the control layer, and the real game with its ghosts -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-- What the control layer asks of the layer below. -/
inductive Inner (Γ : Setting)
  | hash (x : Bytes) | ora (z : Ora Γ) | ask (c : Option (Party Γ.ρ)) (x : Ask Γ) | act (i : Party Γ.ρ) (x : Op Γ)
abbrev Inner.Ans : Inner Γ → Type | hash _ => Out | ora z => z.Ans | ask _ x => x.Ans | act _ x => x.Ans
abbrev OnInner (Γ : Setting) := Prog (Inner Γ) Inner.Ans
/-- The log and the public states. -/
abbrev Top (Γ : Setting) := Log (scheme Γ) × (Party Γ.ρ → Ledger Γ)
variable (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public)
def ruling : (x : Move (scheme Γ)) → Top Γ → OnInner Γ (x.Reply × Top Γ)
  | .oracle (.inl x), g => (·, g) <$> call (R := Inner.Ans) (.hash x)
  | .oracle (.inr z), g => (·, g) <$> call (R := Inner.Ans) (.ora z)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ U.1 then (fun r => (some r, g)) <$> call (R := Inner.Ans) (.ask c x) else pure (none, g)
  | .step i run x, g => if i ∉ U.1 ∧ (model Γ Qa Qs).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun r => (some (r.1, []), g.1.add (.step i run x r.1 []), update g.2 i r.2)) <$>
        (control k i run x (g.2 i)).via fun y => call (R := Inner.Ans) (.act i y)
    else pure (none, g)
/-- The first log and ledgers. -/
def top₀ (u : Pair) : Top Γ := (⟨(k, u), U.1.toList.map .corrupt⟩, fun _ => {})
/-- What the adversary is given, from a deal and keys for pairs. -/
def given₀ (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : (Public × Pair) × (Party Γ.ρ → Option (scheme Γ).State) :=
  ((k, d.estimate ∅), fun i => if i ∈ U.1 then some (dealt k d K i) else none)
/-- The adversary under the control layer. -/
def outer {α : Type} (B : Adversary (scheme Γ) α) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : OnInner Γ (α × Top Γ) :=
  (B (given₀ U k d K)).serve (ruling U Qa Qs k) (top₀ U k (d.estimate ∅))

/-! ## The real layer -/
abbrev OnHashes (Γ : Setting) := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)
abbrev Pools (Γ : Setting) := B32 → Option (Pool Γ)
structure Real (Γ : Setting) where (vault : Party Γ.ρ → Vault Γ) (pools : Pools Γ)
def link (i : Party Γ.ρ) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Pools Γ → OnHashes Γ (Two (Hashes Γ) Ask.Ans x × Pools Γ)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => check (some i) x z
def real : (y : Inner Γ) → Real Γ → OnHashes Γ (y.Ans × Real Γ)
  | .hash x, s => (·, s) <$> call (R := Hashes Γ) (.inl x)
  | .ora z, s => (·, s) <$> call (R := Hashes Γ) (.inr z)
  | .ask c x, s => (fun r => (r.1, { s with pools := r.2 })) <$> check c x s.pools
  | .act i x, s => (fun r => (r.1.1, ⟨update s.vault i r.1.2, r.2⟩)) <$> ((operate k i x (s.vault i)).serve (link i) s.pools)
def real₀ (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : Real Γ := ⟨fun i => (dealt k d K i).2.2, fun _ => none⟩

/-! ## The watch: the first event that ends the simulation -/
inductive Cause (Γ : Setting) | coll | long | hit | fail (i : Party Γ.ρ)
abbrev Table (Γ : Setting) := (z : Ora Γ) → Option z.Ans
abbrev Place (Γ : Setting) := B32 × ℕ × Party Γ.ρ
/-- `seen` holds the answers to calls that no vault made for itself, and the commitments that were opened. -/
structure Watch (Γ : Setting) where
  (stop : Option (Cause Γ)) (seen : Table Γ) (cm : Place Γ → Option Dig) (view : Place Γ → Option (View Γ))
/-- The table holds a commitment or a pad under this seed. -/
def Touched (t : Table Γ) (id : B32) (i : Party Γ.ρ) (b : ℕ) (sd : B32) : Prop :=
  t (.padCommit id i b sd) ≠ none ∨ ∃ n, t (.cellPad id i b sd n) ≠ none
/-- The value meets a commitment under the same name: in the table, made by a hidden party, or listed in a view. -/
def Meets (t : Table Γ) (cm : Place Γ → Option Dig) (view : Place Γ → Option (View Γ)) (id : B32) (i : Party Γ.ρ) (b : ℕ) (v : Dig) :
    Prop := (∃ sd, t (.padCommit id i b sd) = some v) ∨ cm (id, b, i) = some v ∨ ∃ l w, view (id, b, l) = some w ∧ w.cms i = v
/-- A new answer collides. -/
def Clash (t : Table Γ) (cm : Place Γ → Option Dig) (view : Place Γ → Option (View Γ)) : (z : Ora Γ) → z.Ans → Prop
  | .padCommit id i b _, v => Meets t cm view id i b v
  | .content .., v => ∃ id tag b mu cms sums, t (.content id tag b mu cms sums) = some v
  | _, _ => False
/-- The point lies under a seed that is not yet opened, or under the key of two hidden parties. -/
def Secret (s : Real Γ) (cm : Place Γ → Option Dig) (view : Place Γ → Option (View Γ)) : Ora Γ → Prop
  | .padCommit id i b sd | .cellPad id i b sd _ => i ∉ U.1 ∧ cm (id, b, i) ≠ none ∧ view (id, b, i) = none ∧ (s.vault i).seed (id, b) = sd
  | .mask key .. => ∃ i l, i ∉ U.1 ∧ l ∉ U.1 ∧ i ≠ l ∧ (s.vault i).pair l = key
  | .content .. => False
def Watch.halt (w : Watch Γ) (c : Option (Cause Γ)) : Watch Γ := { w with stop := w.stop.or c }
def Watch.asked (w : Watch Γ) (s : Real Γ) (z : Ora Γ) (v : z.Ans) : Watch Γ :=
  { w.halt (if Secret U s w.cm w.view z then some .hit else if w.seen z = none ∧ Clash w.seen w.cm w.view z v then some .coll else none)
    with seen := update w.seen z (some v) }
def joinedIn (z : Pools Γ) (id : B32) (i : Party Γ.ρ) : Prop := ∃ p ∈ z id, i ∈ p.joined
/-- The watch after a call with the states `s` before and `s'` after it. -/
def Watch.note (w : Watch Γ) (s s' : Real Γ) : (y : Inner Γ) → y.Ans → Watch Γ
  | .ora z, v | .act _ (.ora z), v => w.asked U s z v
  | .act i (.join id ..), r => w.halt (if ¬ joinedIn s.pools id i ∧ joinedIn s'.pools id i ∧ r = false then some .long else none)
  | .act i (.commit id _ _ b), r =>
    { w.halt (if Touched w.seen id i b ((s'.vault i).seed (id, b)) then some .hit
        else if Meets w.seen w.cm w.view id i b r.1 then some .coll else none) with cm := update w.cm (id, b, i) (some r.1) }
  | .act i (.open id b v), sd =>
    { w with view := update w.view (id, b, i) (some v), seen := update w.seen (.padCommit id i b sd) (w.cm (id, b, i)) }
  | .act i (.prove ..), r => w.halt (if r = false then some (.fail i) else none)
  | _, _ => w
def watched (y : Inner Γ) (s : Real Γ × Watch Γ) : OnHashes Γ (y.Ans × Real Γ × Watch Γ) :=
  (fun r => (r.1, r.2, s.2.note U s.1 r.2 y r.1)) <$> real k y s.1
/-- The key of two hidden parties is the key of no other pair. -/
def Lone (K : Party Γ.ρ → Party Γ.ρ → B32) : Prop :=
  ∀ i l i' l', i < l → i' ≤ l' → i ∉ U.1 → l ∉ U.1 → K i l = K i' l' → i = i' ∧ l = l'
def watch₀ (K : Party Γ.ρ → Party Γ.ρ → B32) : Watch Γ :=
  ⟨if Lone U K then none else some .hit, fun _ => none, fun _ => none, fun _ => none⟩

/-! ## Early reads, where the simulator that follows `j` reads the pads of others -/
variable (j : Party Γ.ρ)
/-- The view and seeds on which an opening steers, as in `pretend`. -/
def closing (t : Table Γ) (view : Place Γ → Option (View Γ)) (closed : Set (B32 × ℕ)) (id : B32) (b : ℕ) (S : Finset (Party Γ.ρ))
    (i : Party Γ.ρ) (cm : Dig) : Option (View Γ × (Party Γ.ρ → B32)) :=
  (view (id, b, lead U S j)).bind fun v =>
    if (id, b) ∉ closed ∧ v.cms i = cm then (Sim.seeds { table := t } id b S i v).map (v, ·) else none
def early (id : B32) (b : ℕ) (p : Pool Γ) (i : Party Γ.ρ) (seeds : Party Γ.ρ → B32) : OnHashes Γ Unit :=
  (List.finRange p.order.K).forM fun n => if p.twists (p.order.number b n) = none then pure () else
    (fun _ => ()) <$> forMembers (p.set.erase i) 0 fun l => call (R := Hashes Γ) (.inr (.cellPad id l b (seeds l) n))
abbrev Left (Γ : Setting) := (Real Γ × Watch Γ) × Set (B32 × ℕ)
def reading (y : Inner Γ) (s : Left Γ) : OnHashes Γ (y.Ans × Left Γ) := do
  let r ← watched U k y s.1
  match y with
  | .act i (.open id b _) => match s.1.1.pools id, s.1.2.cm (id, b, i) with
    | some p, some cm => match closing U j s.1.2.seen r.2.2.view s.2 id b p.set i cm with
      | some x => do early id b p i x.2; pure (r.1, r.2, insert (id, b) s.2)
      | none => pure (r.1, r.2, s.2)
    | _, _ => pure (r.1, r.2, s.2)
  | _ => pure (r.1, r.2, s.2)
/-- The hash as the function `g`, and the typed oracles on a table. -/
def tabled (g : Bytes → Out) : (x : Bytes ⊕ Ora Γ) → Table Γ → PMF (Hashes Γ x × Table Γ)
  | .inl x, t => pure (g x, t)
  | .inr z, t => (t z).elim (z.law.map fun v => (v, update t z (some v))) fun v => pure (v, t)

end Glaze.Game.Sess
