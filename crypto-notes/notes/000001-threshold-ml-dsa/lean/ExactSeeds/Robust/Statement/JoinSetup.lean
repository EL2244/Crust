import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.Robust.Statement.Standard
import RobustTools.Statement.BatchSimulator
/-! # The robust form with batches in rounds: the common set-up, descriptions and summaries

This file and those that follow it join the batches of `RobustTools/Statement/Batches`, on the programs of `SlotBatch/Statement/Program`, to the
runs of `Robust/Statement/Parties`. Batches and runs share holders, points, slots and digests. A wire of a run is read from the sharing of
its output in the slot that the run names.

A *description* says how a holder computes a point from its seeds: a slot, or any other element of the ring of points, and for each set
of `f` holders any rule on all streams of this set but its veils. A summary is a form of degree one in described points, in points of the
key and in masks of accounts. So a prover may read the typed values of the streams of batches and runs by any rule, and each holder can
answer. Pads and covers of batches are streams of the keys `k_B`, and no description reads them or a piece of these keys. An element that is no
slot is safe here only because the inverse of a non-unit is read as zero, so that the sets that hold this point drop out. Code must refuse
slots outside the profile (step 4 and Table 3 of `proofs/exact-robust.md`). Rules are whole functions here, where that file lists them in the profile and
compares bytes, so a rule may hold a search that holders and reductions must run. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common
open SeedEngine (Sets)
open RobustTools (Extra Accounting Quad Claim Checks Affine wordPiece)
open Shares (Rg Place Wire)
open SlotBatch (Prep.Design Prep.Out)
open SlotBatch.Prep (Design)

/-- A design of batches with the public rules of its key, the way to read the *order* of a program, salts and locks, and the maps that identify
holders, sets, slots, points of bits and digests with those of runs. An *input* is the string of a request, and its hash is the *name*. -/
structure Setup (Γ : Profile) (G : Engine Γ) where
  D : Design Γ.N
  X : D.setting.Profile
  π : D.Picker
  extra : Extra D.setting
  holder : G.H ≃ D.base.H
  sets : Sets G.H Γ.f ≃ D.setting.Sets
  slot : G.Sl ≃ D.base.σ
  bits : D.base.E ≃+* G.E
  digest : D.base.Dg ≃ G.Dg

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The setting of the engine. -/
abbrev E := J.D.setting
/-- The design is valid for the matrix `A`, which includes the premise that its circuits compute the values of a batch. Batches and runs agree on
test slots, on `f`, `C` and `C⁺`, on points and on slots. Each input holds a program that has an order, the sizes, slots and bundles that the
engine asks for, a link, rows that separate, no target beside its preparers and no loose place. The number `least` bounds the residues of all check rings. -/
structure Fits (A : Mat) : Prop where
  design : J.D.Ok
  matrix : J.D.A = A
  slots : J.D.batch.slots = Γ.σ
  sets : J.E.f = Γ.f ∧ J.E.corrupt = G.corrupt.map J.holder.toEmbedding ∧ J.E.plus = J.sets G.plus ∧
    ∀ U, (J.sets U).1 = U.1.map J.holder.toEmbedding
  points : ∀ j, J.bits (J.E.ptsE.x (J.holder j)) = G.ptsE.x j ∧ (J.E.ptsQ J.D.small).x (J.holder j) = J.D.toP (G.ptsP.x j) ∧
    (J.E.ptsQ J.D.large).x (J.holder j) = J.D.toQ (G.ptsQ.x j)
  stands : ∀ s, J.bits (J.E.slotE (J.slot s)) = G.slotsE.a s ∧ J.E.slotQ J.D.small (J.slot s) = J.D.toP (G.slotsP.a s) ∧
    J.E.slotQ J.D.large (J.slot s) = J.D.toQ (G.slotsQ.a s)
  rings : 2 ≤ J.X.width ∧ J.X.used.Nonempty ∧ J.X.rowed ⊆ J.X.used ∧ 1 ≤ J.extra.least ∧
    ∀ c, J.extra.least ≤ SeedEngine.residues (J.E.ring c).Λ
  programs : ∀ x z, J.X.parse x = some z → #z.fields ≤ J.X.width ∧ J.π.get z.prog ≠ none ∧ z.prog.Shape J.X ∧
    z.prog.Separates ∧ z.prog.Linked ∧ Extra.Robust z.prog

/-! ## Requests of batches -/

/-- The order of the batch that an input names. -/
def order (x : J.E.Name) : Option J.D.Order := (J.X.parse x).bind (J.π.get ·.prog)
def preparers (y : J.D.Order) : Finset G.H := {j | J.holder j ∈ y.frame.preparers}
/-- The request as the rules on items read it. The new batch gets the number `b`, and `number` gives the number of each batch that made a
carried part, from its name. -/
def request (x : J.E.Name) (b : ℕ) (number : J.E.Dg → Option ℕ) : Option (BatchReq Γ.N) := do
  let y ← J.order x
  let name (p : Name) : Option Name := if p.1 = 0 then some (b, p.2) else (·, p.2) <$> number (y.source p.1)
  let attempts ← y.r.attempts.mapM fun p => do pure (← name p.1, ← name p.2)
  pure ⟨J.preparers y, none, y.r.kept, y.r.fresh, y.r.gates, attempts⟩
/-- The parts and attempts that give output, by the public values of a batch. -/
def gives (x : J.E.Name) (shown : J.E.Replies) : Part → ℕ → Prop :=
  (J.X.parse x).elim (fun _ _ => False) (J.π.reading.gives ·.prog shown)
/-- What party `i` does, as it becomes ready on batch `b`, with what gives no output: it closes these attempts, and then drops these new parts. -/
def unused {ρ : Rule} (i : G.H) (b : ℕ) (r : BatchReq Γ.N) (gives : Part → ℕ → Prop) : List (Robust.Ask Γ ρ) :=
  let without (P : Part) (n : ℕ) := (List.range n).filter (¬ gives P ·)
  (without .low r.attempts.length).map (fun a => .closeAttempt i (b, a)) ++
    (without .kept r.kept).map (fun a => .drop i .kept (b, a)) ++ (without .fresh r.fresh).map fun a => .drop i .fresh (b, a)

/-! ## Wires -/

/-- A number as an index below `n`. -/
def below (n l : ℕ) : Option (Fin n) := if h : l < n then some ⟨l, h⟩ else none
/-- The output of its batch that holds a wire. -/
def address : (c : Rg) → Wire c → Option (SlotBatch.Prep.Out J.D.n) :=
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
  | _, _ => none
@[reducible] def ring : Rg → SlotBatch.Prep.Ring | .two => .bit | .short => .small | .long => .large
/-- A point of the engine as a point of runs. -/
def into : (c : Rg) → (J.E.kind (ring c)).P → G.P c
  | .two => J.bits | .short => J.D.toP.symm | .long => J.D.toQ.symm
/-- An element for each sharing of an output of a batch, read as an element for each sharing of its wires. -/
def spread (y : (s : SlotBatch.Prep.Ring) → J.E.Out s → (J.E.kind s).P) : G.Wires :=
  fun c w t => (J.address c w).elim 0 fun o => J.into c (y (ring c) (o, J.slot t))
end Setup

/-- The wires in the form or the row of a place of the attempt `s`, beside the key. -/
def Touches {Γ : Profile} {G : Engine Γ} (s : G.Seen) : (c : Rg) → Place Γ.σ c → Wire c → Prop
  | .two, .top k i, w => w = .top s.name k i
  | .two, .mark x, w => w = .lam (s.owner x.1) x.1 x.2 ∨ (∃ h < 34, w = .rows (s.owner x.1) x.1 x.2 h) ∨
      ∃ l < 32, w = .columns (s.owner x.1) x.1 x.2 l
  | .short, .fetch x _, w => ∃ i < x.1.width, w = .b (s.owner x.1) x.1 x.2 i
  | .short, .shift x, w => w = .zeta (s.owner x.1) x.1 x.2 ∨ (∃ h < x.1.height, w = .a (s.owner x.1) x.1 x.2 h) ∨
      ∃ i < x.1.width, w = .b (s.owner x.1) x.1 x.2 i
  | .long, .low k, w => (∃ i, w = .kept s.kept i) ∨ (∃ i, w = .fresh s.fresh i) ∨ w = .gate s.gate k
  | .long, .band k, w => w = .gate s.gate k
  | .long, .release _, w => (∃ i, w = .kept s.kept i) ∨ ∃ i, w = .fresh s.fresh i
/-- The sharings of outputs of batches that a run on the request `r`, or an audit after it, may read from the first view `u`: a wire of a place of
one of its attempts, under a gate of the same slot, in the slot in which this place reads it. -/
def Needs {Γ : Profile} {G : Engine Γ} (r : Request Γ) (u : G.Sight) (c : Rg) (w : Wire c) (t : G.Sl) : Prop :=
  ∃ a < r.attempts.length, ∃ x, (u.seen a).apart c w = some t ∧ Touches (u.seen a) c x w ∨
    ∃ g < r.gates.length, let y : G.Seen := { u.seen a with gate := r.gates.getD g default }
      y.apart c w = none ∧ y.home c x = t ∧ Touches y c x w ∧
        ((∃ k, (⟨c, w⟩ : Σ c, Wire c) = ⟨.long, .gate y.gate k⟩) → r.gateSlot g = r.slot a)

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)

/-! ## Descriptions -/

/-- All streams: of batches, as each program reads them, with the words and blinds of their tallies, and of runs and accounts. -/
abbrev Seeds := (J.E.Program → J.E.Table) × J.extra.Marks × G.Streams
variable {J} in
/-- The streams of the set `U` alone, without veils. They stand at all sets. -/
def Seeds.at (z : J.Seeds) (U : Sets G.H Γ.f) : J.Seeds :=
  let V := J.sets U
  (fun P => ⟨fun n _ => (z.1 P).src n V, fun n _ => (z.1 P).side n V, 0, 0, 0, 0, 0⟩, (fun κ c _ => z.2.1.1 κ c V, fun n _ => z.2.1.2 n V),
    { mask x _ := z.2.2.mask x U, blind x c i _ := z.2.2.blind x c i U, word r g c e _ := z.2.2.word r g c e U
      tally g c _ := z.2.2.tally g c U, acct j g c := (fun i _ => (z.2.2.acct j g c).1 i U, fun i _ => (z.2.2.acct j g c).2 i U), veil := 0 })
/-- A description in the ring `R`: where its value stands, and the piece of each set as a function of the streams of this set. -/
abbrev Description (R : Type) := R × (Sets G.H Γ.f → J.Seeds → R)
/-- The points of one holder that a summary reads: on the key, and on each description in a ring of points or in a check field. -/
structure Hold where
  key : G.Wires
  small : (c : Rg) → J.Description (G.P c) → G.P c
  whole : (c : Rg) → J.Description (G.K c) → G.K c
variable {J} in
/-- These points for holder `l`, from its points on the key and the streams of the sets without it. -/
def hold (key : G.Wires) (z : J.Seeds) (l : G.H) : J.Hold where
  key := key
  small c d := (G.pts c).point d.1 (fun U => d.2 U (z.at U)) l
  whole c d := (G.ptsK c).point d.1 (fun U => d.2 U (z.at U)) l
/-- The constant 1 and the points of one ring, read in its check field. -/
inductive Reads (c : Rg) : (J.Hold → G.K c) → Prop
  | one : Reads c 1
  | key w s : Shares.Wire.batch c w = none → Reads c fun h => G.emb c (h.key c w s)
  | small d : Reads c fun h => G.emb c (h.small c d)
  | whole d : Reads c fun h => h.whole c d
def forms (c : Rg) : Submodule (G.K c) (J.Hold → G.K c) := .span _ {F | J.Reads c F}
/-- Accounts, on these points. -/
abbrev accounts : Accounting G.H Γ.f := { G.accounts with η := fun _ => J.Hold, forms := J.forms }
/-- A summary: the prover, `st`, and for each ring the form `Δ`. -/
structure Summary where (j : G.H) (st : G.Dg) (Δ : (c : Rg) → J.Hold × (G.Cell → G.K c) → G.K c)
variable {J} in
/-- The form is of degree one in points of its ring. -/
def Summary.Admitted (x : J.Summary) : Prop := ∀ c, Affine (J.forms c) (x.Δ c)
/-- The calls of the oracle of accounts: `st`, a step, and `sm`. -/
inductive Hash
  | claim (j : G.H) (x : G.Items G.Dg) (S : J.accounts.Statement) | fold (r : ℕ) (g : G.Dg) (e : G.accounts.Part) | summary (x : J.Summary)
variable {J} in
@[reducible] def Hash.Ans : J.Hash → Type | .fold .. => G.Dg × G.accounts.Coins | _ => G.Dg
def uniform : (z : J.Hash) → PMF z.Ans
  | .fold .. => (unif (G.Dg × G.accounts.Coins) : PMF (G.Dg × G.accounts.Coins))
  | .claim .. | .summary _ => (unif G.Dg : PMF G.Dg)
end Setup

/-- A form, and a statement in one ring, read through a map of hands. -/
def pull {η η' K : Type} (φ : η' → η) (q : Quad η K) : Quad η' K := ⟨q.prods.map fun y => (y.1 ∘ φ, y.2 ∘ φ), q.rest ∘ φ⟩
def pullClaim {η η' K : Type} (φ : η' → η) (x : Claim η K) : Claim η' K :=
  ⟨x.inner.map (pull φ), x.small, x.rows.map (pull (Prod.map φ id)), x.blocks⟩
end ExactSeeds.Robust.Join
