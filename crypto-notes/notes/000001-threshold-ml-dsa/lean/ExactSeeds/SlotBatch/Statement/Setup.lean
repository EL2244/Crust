import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.SlotRuns.Statement.Simulator
/-! # Batches and runs on slots: the common set-up

This file and those that follow it carry the games of `ExactSeeds/Joined` to slots. Batches run on the packed engine, on the programs of
`Statement.Program`, and the steps after the message run by the code of `SlotRuns`. Beside holders, points and digests, the two now share their
slots, and a wire of a run is read from the sharing of its output in the slot that the run names. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Rg Wire Engine)
open Prep (Design)

/-- A design of batches with the public rules of its key, the way to read the *order* of a program (its request, dealers, panels and slots)
and the online set of a request, the maps that identify holders, slots, points of bits and digests with those of runs, and the
slots in which the holders keep each wire of the key. An *input* is
the string of a request, and its hash is the *name* of the batch. The setting also holds `C` and `C⁺`, which the engine reads only to
pick streams and to say who draws salts. -/
structure Setup (Γ : Profile) (G : Engine Γ) where
  D : Design Γ.N
  X : D.setting.Profile
  π : D.Picker
  online : D.setting.Name → Option (Finset G.H)
  holder : G.H ≃ D.base.H
  slot : G.Sl ≃ D.base.σ
  bits : D.base.E ≃+* G.E
  digest : D.base.Dg ≃ G.Dg
  keyed : (c : Rg) → Wire c → G.Sl → Prop

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The setting of the engine. -/
abbrev E := J.D.setting

/-- The design is valid for the matrix `A`, which includes the premise that its circuits compute the values of a batch. Batches and runs agree on
test slots, on `f`, `C` and `C⁺`, on points and on slots. Each input holds a program that has an order, the sizes, slots and bundles that the
engine asks for, joined products, if any, that keep the weighted sum of the rows, rows that separate, a link, and no target beside its preparers. No residue field of a tested ring
has fewer than `k` elements. -/
structure Fits (A : Mat) (C : Finset G.H) (k : ℕ) : Prop where
  design : J.D.Ok
  matrix : J.D.A = A
  slots : J.D.batch.slots = Γ.σ
  sets : J.E.f = Γ.f ∧ J.E.corrupt = C.map J.holder.toEmbedding ∧ J.E.plus.1 = G.plus.1.map J.holder.toEmbedding
  points : ∀ j, J.bits (J.E.ptsE.x (J.holder j)) = G.ptsE.x j ∧ (J.E.ptsQ J.D.small).x (J.holder j) = J.D.toP (G.ptsP.x j) ∧
    (J.E.ptsQ J.D.large).x (J.holder j) = J.D.toQ (G.ptsQ.x j)
  stands : ∀ s, J.bits (J.E.slotE (J.slot s)) = G.slotsE.a s ∧ J.E.slotQ J.D.small (J.slot s) = J.D.toP (G.slotsP.a s) ∧
    J.E.slotQ J.D.large (J.slot s) = J.D.toQ (G.slotsQ.a s)
  rings : 2 ≤ J.X.width ∧ J.X.used.Nonempty ∧ J.X.rowed ⊆ J.X.used ∧ 1 ≤ k ∧
    ∀ c ∈ J.X.used, k ≤ SeedEngine.residues (J.E.ring c).Λ
  programs : ∀ x z, J.X.parse x = some z → #z.fields ≤ J.X.width ∧ J.π.get z.prog ≠ none ∧ z.prog.Shape J.X ∧
    z.prog.Separates ∧ z.prog.Linked ∧ z.prog.targets = z.prog.preparers

/-! ## Requests of batches -/

/-- The order of the batch that an input names. -/
def order (x : J.E.Name) : Option J.D.Order := (J.X.parse x).bind (J.π.get ·.prog)
def preparers (y : J.D.Order) : Finset G.H := {j | J.holder j ∈ y.frame.preparers}
/-- The request as the rules on items read it. The new batch gets the number `b`, and `number` gives the number of each batch that
made a carried part, from its name. -/
def request (x : J.E.Name) (b : ℕ) (number : J.E.Dg → Option ℕ) : Option (BatchReq Γ.N) := do
  let y ← J.order x
  let name (p : Name) : Option Name := if p.1 = 0 then some (b, p.2) else (·, p.2) <$> number (y.source p.1)
  let attempts ← y.r.attempts.mapM fun p => do pure (← name p.1, ← name p.2)
  pure ⟨J.preparers y, J.online x, y.r.kept, y.r.fresh, y.r.gates, attempts⟩
/-- The parts and attempts that give output, by the public values of a pass. -/
def gives (x : J.E.Name) (shown : J.E.Replies) : Part → ℕ → Prop :=
  (J.X.parse x).elim (fun _ _ => False) (J.π.reading.gives ·.prog shown)
/-- What party `i` does, as it passes batch `b`, with what gives no output: it closes these attempts, and then drops these new parts. -/
def unused {ρ : Rule} (i : G.H) (b : ℕ) (r : BatchReq Γ.N) (gives : Part → ℕ → Prop) : List (Protocol.Ask Γ.N ρ) :=
  let without (P : Part) (n : ℕ) := (List.range n).filter (¬ gives P ·)
  (without .low r.attempts.length).map (fun a => .closeAttempt i (b, a)) ++
    (without .kept r.kept).map (fun a => .drop i .kept (b, a)) ++ (without .fresh r.fresh).map fun a => .drop i .fresh (b, a)

/-! ## Wires -/

/-- A number as an index below `n`. -/
def below (n l : ℕ) : Option (Fin n) := if h : l < n then some ⟨l, h⟩ else none
/-- The output of its batch that holds a wire. -/
def address : (c : Rg) → Wire c → Option (Prep.Out J.D.n) :=
  let seat (x : Name) (P : Part) (j : ℕ) := below J.D.n ((J.D.lay P).slots * x.2 + j)
  fun
  | .two, .top x k i => (.w1 · i) <$> below _ (1536 * x.2 + k)
  | .two, .rows x P j h => do pure (.table P (← seat x P j) true (← below _ h))
  | .two, .columns x P j l => do pure (.table P (← seat x P j) false (← below _ l))
  | .two, .lam x P j => .lam P <$> seat x P j
  | .short, .a x P j h => do pure (.vector (P, true) (← seat x P j) (← below _ h))
  | .short, .b x P j i => do pure (.vector (P, false) (← seat x P j) (← below _ i))
  | .short, .zeta x P j => .zeta P <$> seat x P j
  | .long, .kept x i => (.part false · i) <$> below _ x.2
  | .long, .fresh x i => do pure (.part true (← below _ x.2) (← below _ i))
  | .long, .gate x k => .gate <$> below _ (1536 * x.2 + k)
  | .long, .scaled x k => .scaled <$> below _ (1536 * x.2 + k)
  | _, _ => none
@[reducible] def ring : Rg → Prep.Ring | .two => .bit | .short => .small | .long => .large
/-- A point of the engine as a point of runs. -/
def into : (c : Rg) → (J.E.kind (ring c)).P → G.P c
  | .two => J.bits | .short => J.D.toP.symm | .long => J.D.toQ.symm
/-- An element for each sharing of an output of a batch, read as an element for each sharing of its wires. -/
def spread (y : (s : Prep.Ring) → J.E.Out s → (J.E.kind s).P) : G.Wires :=
  fun c w t => (J.address c w).elim 0 fun o => J.into c (y (ring c) (o, J.slot t))
end Setup
end ExactSeeds.SlotBatch.Joined
