import Graupel.Keygen.Whole.Statement.Rows
import Graupel.Statement.Resharing.Steps
import Graupel.Statement.Smudging
import Common.Lattice
/-! # Graupel's key generation: what a party draws, sees, sends and tests in rounds 23 to 31

Sections 3 and 5 to 7 of specs/graupel-keygen.md. A view holds all that the common parts of the replies have given, so two
parties have one digest exactly if they have one view. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Moulin (Fp F)
open Checks (prime primeQ count P' Bits Weights Shown joined lenSq OnPoly Small)

/-! ## What an uploader draws -/
/-- Draws of the signing sampler under the first i weights of its chain and then the named weights. -/
def chain (i : ℕ) (named : List ℕ) : PMF ℤ := weightedSum (tableDraw 13.2 155 16) ((List.range' 1 i).map chainWeight ++ named)
/-- The masks of projections: 512 for each group, and then the two limbs of the tie. -/
def maskChain (i : Fin 28672) : PMF ℤ := let b := i.val / 512
  if b < 51 then chain 3 [60, 6] else if b < 54 then chain 5 [4218] else if b = 54 then chain 6 [6962] else chain 5 [6747]
def errorDraw (g : Group) : PMF ℤ := if g.Seed then chain 2 [22, 8] else tableDraw (√25.92) 60 16
/-- The lines of Table 3. -/
structure Draw where
  (mask : Place → ℤ) (noise : Fin 128 → ℤ) (m : Fin 28672 → ℤ) (second third : Fin 512 → ℤ) (n : Digit → ℤ) (e : Errors)
def Draw.law : PMF Draw := do
  pure ⟨← indep fun _ => chain 12 [5018819977], ← indep fun _ => chain 19 [650 * 2 ^ 43], ← indep maskChain,
    ← indep fun _ => chain 9 [5764803], ← indep fun _ => chain 10 [49407927], ← indep fun _ => chain 12 [5018819977],
    ← indep fun g => partsOf (errorDraw g)⟩
/-- The values n of a claim, joined. -/
def join {R : Type} [Semiring R] (n : Digit → R) (t : Target) : R := ∑ k : Fin (Nat.clog 3 t.p), 3 ^ k.val * n ⟨t, k⟩
/-- Step 23.2: on rows and on t, the values n less the digits of the value x modulo the claim's prime. -/
def lowered (n : Digit → ℤ) (x : (t : Target) → ZMod t.p) (d : Digit) : ℤ :=
  n d - match d.1 with | .shares .. => 0 | t => Checks.digit (x t).valMinAbs d.2
/-- A dealt point: a share of the mask on ok, and of the joined values n of the 60 claims on shares. -/
abbrev Point := (Fin 15360 → ZQ) × (Fin 6 → Fin 10 → ZQ)
namespace Draw
variable (f : Draw)
/-- Step 23.1. -/
def gamma : Gamma := fun k => (2 ^ 30 * weight k * f.mask (.auto k) + f.noise k + 2 ^ 53) / 2 ^ 54
/-- The integer that the uploader takes from a value of the long row. -/
def own : Cell → ℤ
  | .secret p => f.mask p | .bit _ => 0 | .bare (.mask i) => f.m i | .bare (.second r) => f.second r
  | .bare (.third r) => f.third r | .bare (.digit d) => lowered f.n (fun t => (join f.n t : ℤ)) d | .bare (.gamma k) => f.gamma k
/-- Round 24: the rows, the part of t, and the values that it deals. -/
def rows (T : Table) : Halves × Vec 6 Fq := (phi f.mask T f.gamma f.e.seeds + f.e.rows, image T.A (pairOf f.mask))
def dealt : Point := (fun k => f.mask (.ok k), fun l c => (join f.n (.shares l c) : ℤ))
/-- Round 26: the projections under their masks. -/
def projected (bits : Bits) : Shown layout := fun b =>
  Projection.image bits ((group b).elim (tie f.gamma (autoOf f.mask)) fun g => flat (f.e g)) fun r => ∑ i, layout.pick b r i * f.m i
end Draw

/-! ## Streams of the coins -/
/-- Each of the last three coins names one answer of a random oracle: the matrix Π, the weights of all claims, and the
weights of the forms. -/
inductive Stream | projection (ω : Coin) | claims (ω : Coin) | forms (ω : Coin)
abbrev Stream.Ans : Stream → Type | projection _ => Bits | claims _ => Weights layout | forms _ => Form → F
def Stream.dist : (z : Stream) → PMF z.Ans | projection _ | claims _ | forms _ => unif _
abbrev Code := Prog (Oracle ⊕ Stream) (Two Oracle.Ans Stream.Ans)
/-- The first n values of a coin as one number, cut to 32 bytes. -/
def Coin.bytes (ω : Coin) (n : ℕ) : Key :=
  fun i => .ofNat 256 ((∑ k : Fin 4, ∑ a : Fin 3, if 3 * k.val + a < n then (ω k a).val * P' ^ (3 * k.val + a) else 0) / 256 ^ i.val)

/-! ## Views and replies -/
abbrev Lists := (l : Fin 6) → Fin 10 → ZMod (primeQ l)
structure View where
  (came : Cell → Fp) (coin : Fin 4 → Coin) (table : Table) (bits : Bits) (shown : Shown layout) (forms : Form → Fp)
  (weights : Weights layout) (lists : Party → Lists) (factors : Form → F) (commits : Party → F)
def View.start : View := ⟨0, 0, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0⟩
/-- The command to begin, and the replies to rounds 23 to 31. The parts streams, extra, handle and keys are no part of a view. -/
inductive Reply
  | begin
  | opened (came : Cell → Fp) (ω : Coin) (streams : Party → Point)
  | sums (rows : Halves) (t : Vec 6 Fq) (extra : Point)
  | coin (ω : Coin)
  | lengths (shown : Shown layout) (second third : Fin 512 → Fp)
  | digits (J : Digit → Fp)
  | lists (ω : Coin) (y : Party → Lists)
  | commits (c : Party → F)
  | store (handle : Digest) (keys : Party × Party → Key)
namespace View
variable (v : View)
/-- The opened o, as centred integers, its part of Γ, and what a value of the long row adds after round 23. -/
def opened (p : Place) : ℤ := (v.came (.secret p)).valMinAbs
def gamma : Gamma := nearGamma (autoOf v.opened)
def shift : Cell → Fp
  | .bare (.gamma k) => v.gamma k - v.came (.bare (.gamma k)) | .bare x => -v.came (.bare x) | _ => 0
def form (f : Form) : (Cell → Fp) → Fp → Fp := f.on v.table v.bits v.weights
/-- The view after the reply to a round, if the reply has the form of this round. -/
def take : ℕ → Reply → Option (Code View)
  | 22, .begin => some (pure v)
  | 23, .opened came ω _ => some do
      let ρ := ω.bytes 10; let seed := ω.bytes 12
      let A ← call (.inl (.expandA ρ)); let a ← call (.inl (.halvesSk seed)); let a' ← call (.inl (.halvesOk seed))
      pure { v with
        came, coin := update v.coin 0 ω, table := ⟨⟨ρ, 0, seed, 0, 0⟩, A, a, a'⟩
        forms := fun | .bit b => came (.bit b) | _ => 0 }
  | 24, .sums y t _ => let z := phi v.opened v.table v.gamma 0 + y
      some (pure { v with table := { v.table with bodiesSk := z.1, bodiesOk := z.2, t := image v.table.A (pairOf v.opened) + t } })
  | 25, .coin ω => some do pure { v with coin := update v.coin 1 ω, bits := ← call (.inr (.projection ω)) }
  | 26, .lengths shown second third => some (pure { v with
      shown := fun b => shown b + if b = 54 then Projection.image v.bits (tie v.gamma (autoOf v.opened)) 0 else 0
      forms := fun | .second r => second r | .third r => third r | f => v.forms f })
  | 27, .coin ω => some do pure { v with coin := update v.coin 2 ω, weights := ← call (.inr (.claims ω)) }
  | 28, .digits J => some (pure { v with forms := fun | .digit d => J d | f => v.forms f })
  | 29, .lists ω y => some do pure { v with coin := update v.coin 3 ω, lists := y, factors := ← call (.inr (.forms ω)) }
  | 30, .commits c => some (pure { v with commits := c })
  | 31, .store .. => some (pure v)
  | _, _ => none

/-! ## The tests K1 to K5 of section 6, on public values -/
variable (T N : ℕ)
/-- The returned digit sums of a claim, centred and joined. -/
def joinedAt (t : Target) : ℤ := join (fun d => (v.forms (.digit d)).valMinAbs) t
def K1 : Prop := ∀ b, 128 * lenSq (v.shown b) ≤ 88 * T * layout.boundSq b
def K2 : Prop := 128 * lenSq (fun r => (v.forms (.second r)).valMinAbs) ≤ 88 * T * 2 ^ 63
def K3 : Prop := 128 * lenSq (fun r => (v.forms (.third r)).valMinAbs) ≤ 88 * T * 2 ^ 69
def K4 : Prop := (∀ d, (v.forms (.digit d)).valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * T) ∧
  ∀ t : Target, ∀ y ∈ t.total v.table v.bits v.weights v.shown, (v.joinedAt t : ZMod t.p) = y
def K5 : Prop := ∀ l c, OnPoly T (Icc 1 N)
  ((v.joinedAt (.shares l c) : ZMod (primeQ l)) - ∑ k, v.weights.2.2 l c k * v.opened (.ok k)) fun i => v.lists (.ofNat _ (i - 1)) l c

/-! ## What a party sends -/
/-- What a party lists on its point x. -/
def list (x : Point) : Lists := fun l c => ∑ k, v.weights.2.2 l c k * (x.1 k).val + (x.2 l c).val
/-- The share of the check value: the forms under their weights on the long row, and the coins on the small rows. -/
def check (h : Held) : F :=
  Moulin.Claim.check ⟨fun c => ∑ f, (f.factor v.table v.bits v.weights c : Fp) • v.factors f,
      ∑ f, (v.forms f - v.form f v.shift 1) • v.factors f⟩ h.2.1 +
    ∑ k, ∑ r, Moulin.Claim.check ⟨Moulin.basis, Moulin.coords.symm (v.coin k r)⟩ (h.2.2.2 k r)
/-- A padded message has four fields, and a round fills those that it uses. -/
abbrev _root_.Graupel.Keygen.Whole.Padded := (Cell → Fp) × Coin × (Form → Fp) × F
/-- The share that a party pads in a round. It holds h, it takes the integers own, and one is its share of 1. -/
def share (h : Held) (own : Cell → ℤ) (one : Fp) : ℕ → Padded :=
  let form (f : Form) := v.form f (h.1 + one • v.shift) one
  fun
  | 23 => (fun c => h.1 c - own c, h.2.2.1 0, 0, 0)
  | 25 => (0, h.2.2.1 1, 0, 0)
  | 26 => (0, 0, (fun | .second r => form (.second r) | .third r => form (.third r) | _ => 0), 0)
  | 27 => (0, h.2.2.1 2, 0, 0)
  | 28 => (0, 0, (fun | .digit d => form (.digit d) | _ => 0), 0)
  | 29 => (0, h.2.2.1 3, 0, 0)
  | 31 => (0, 0, 0, v.check h)
  | _ => 0
/-- The view that names the pads of a round. The check share takes the pads of the round of its commitment. -/
def padName (ι : ℕ) : View := if ι = 31 then { v with commits := 0 } else v
end View
end Graupel.Keygen.Whole
