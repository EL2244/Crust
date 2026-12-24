import Graupel.Moves.Witness.Spec
/-! # Graupel under adaptive corruption across resharing: the bound for named adversaries

The claims show that the bound has content for a thief that moves the key and then takes t shares of the last committee.
It keeps a copy of the log and gives up if this log is fit. Whenever the keys pass, it forges on a message for which no party
was given a request, which the bound covers by Weaker in Spec if the log is fit. Its limit lies near the floor of the bound
after one move, and with no move all its advantages are 0. Its terms on the lattice problems are 0 since the layer front
passes no forgery on a log that is not fit.

The figures for the evaluator's error and for the rates of the KEM are those of SizeSpec. In the claims on collisions and on
IND-CCA the one move has no fall inside, and no machine falls before the change. The hash of Apart names inputs by their kind
alone, so it is no secure hash. No claim bounds these two terms after two or more moves. -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After (Drift Caller)
open Graupel.Adaptive.After.Control (passes)
open Graupel.Reshare.Control (Opened)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source}

/-! ## The adversary -/
variable {F} in
/-- The log after a move with its reply. -/
def noted (w : Log (scheme F)) : (x : Move (scheme F)) → x.Reply → Log (scheme F)
  | .step i run x, some (o, n) => w.add (.step i run x o n)
  | .corrupt i, some _ => w.add (.corrupt i)
  | _, _ => w
/-- Runs p, keeps the log from the replies, and gives a void signature if this log is fit. -/
def wary (y : Given L kem) (p : Player F (Bytes × Sig)) : Player F (Bytes × Sig) :=
  (fun r => if Fit r.2 then (r.1.1, Reuse.void) else r.1) <$> p.serve (fun x w => (fun r => (r, noted w x r)) <$> call x) ⟨y, []⟩
variable (S) in
/-- The thief of Spec in this form, with no fall before the change. -/
def raider (c : S.Choice) (d : Change) (l : List (Leg L)) (P : Finset Party) (msg : Bytes) : Adversary F S :=
  around F S ∅ c d fun y => wary F y do
    let z ← toured F d l y >>= takes F (P.toList.map (stop l, ·))
    signWith F y msg (∑ i ∈ P, lagrange P i • (z (stop l, i)).elim 0 (shareOf ·.1))
/-- The move from the signers P to committee r with no fall inside, and the requests that name each committee in it. -/
abbrev calm (P : Finset Party) (r : L.Place) : List (Leg L) := [⟨P, r, fun _ => ∅⟩]
def twice (r c : L.Place) : ℕ := if c = 0 ∨ c = r then 256 else 0
/-- One statement for both sources, each with its terms on the table. -/
def Sources (p : ∀ S : Source, Drift S → (Bool → Caller S → ℝ) → Prop) : Prop :=
  p dealer Adaptive.After.dealt Adaptive.After.Dealt.table ∧ p ideal Adaptive.After.drawn Adaptive.After.Ideal.table
/-- The bound when the terms on the lattice problems are 0, and those on the hash and on the KEM sum to r. -/
def least (qH M : ℕ) (ε r : ℝ) : ℝ := bound (Adaptive.calls qH M) ε (r + 3 * Adaptive.calls qH M / 2 ^ 257) 0 0
/-- The terms on the lattice problems are 0 at all counts. -/
def Reads (A : Adversary F S) (D : Drift S) (table : Bool → Caller S → ℝ) : Prop := ∀ rel ε δ γ qH M n,
  limit F A D table rel ε δ γ qH M n = least qH M ε (advCollision F A + advKem F A δ γ n)

/-! ## Claims -/
/-- It steals as the thief does. -/
def Raids : Prop := Toured fun _ L _ F S C c d l => C = ∅ → Misses F d → ∀ P msg, L.t (stop l) ≤ #P → (∀ i ∈ P, i.val < L.n (stop l)) →
  varied F S (fun _ => True) Unasked (raider F S c d l P msg) = passes S c d ∧ Always F S (raider F S c d l P msg) 0
/-- The terms on the lattice problems are 0 for each adversary whose signature has a long response, and for the raider after
any moves. -/
def Mute : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT),
  (∀ A : Adversary F S, (∀ y, Leaves (fun f => ¬ Common.size (centred f.2.z) < 524288 - 196) (A y)) → Reads F A D table) ∧
  ∀ c d l P msg, Reads F (raider F S c d l P msg) D table
/-- The raider makes four oracle calls, with no move and after a move with no fall inside. -/
def Counted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c d P₀ r P msg,
  Bounded F (raider F S c d [] P msg) 4 (2 + #P) 0 ∧ Bounded F (raider F S c d (calm P₀ r) P msg) 4 (1794 + #P) (twice r)
/-- With no move all advantages are 0. -/
def Small : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) c d P msg rel ε δ γ qH M,
  limit F (raider F S c d [] P msg) D table rel ε δ γ qH M 0 = least qH M ε 0
/-- After the move, each term on IND-CCA is at most 2 ^ 27 γ. This holds for each KEM, since the raider does not call the PRF. -/
def Sealed : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c d P₀ r P msg γ, 0 ≤ γ → kem.Spread γ → ∀ s j,
  |kem.cca ((toCca F s j).run (caller F S (raider F S c d (calm P₀ r) P msg)))| ≤ 2 ^ 27 * γ
/-- A hash that names each input by its kind, and a record by the places of its keys that are 0. -/
def kinds : Hashed E L → Digest := fun x _ => .ofNat 256 <| match x with
  | .inl _ => 0 | .inr (.committee _ _ r _) => if r = 0 then 1 else 2 | .inr (.task ..) => 3 | .inr (.run ..) => 4
  | .inr (.view ..) => 5 | .inr (.handle ..) => 6 | .inr (.group ..) => 7 | .inr (.record _ keys) => ∑ j with keys j = some 0, j.val
/-- Under this hash, and with no picked handle, the chance of a collision is small. The figure pays for a stored key that is 0. -/
def Apart : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) P₀ r P msg, F.hash = kinds → d.handle = none →
  0 < r → advCollision F (raider F S c d (calm P₀ r) P msg) ≤ 2 ^ 15 / 2 ^ 256
/-- So its limit at one ε is at most 2 ^ (-130.8), with the numbers of calls of Counted. -/
def Below : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) c (d : Change) P₀ r P msg rel,
  F.hash = kinds → d.handle = none → 0 < r → kem.Spread (1 / 2 ^ 256) → limit F (raider F S c d (calm P₀ r) P msg) D table rel
    (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) 4 (1794 + #P) (twice r) ≤ 2 ^ (-130.8 : ℝ)
/-- The premises can be met together. The proof takes a toy KEM, whose capsule is its key. -/
def Rates : Prop := ∃ kem : Kem, Opened kem ∧ kem.Fails 0 ∧ kem.Spread (1 / 2 ^ 256) ∧ ∀ E L, ∃ F : Prims E L kem.CT, F.hash = kinds
def Limits : Prop := Raids ∧ Mute ∧ Counted ∧ Small ∧ Sealed ∧ Apart ∧ Below ∧ Rates
end Graupel.Reshare.Moves.Control
