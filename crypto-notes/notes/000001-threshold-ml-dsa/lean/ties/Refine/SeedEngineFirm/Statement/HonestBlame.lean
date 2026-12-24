import Refine.SeedEngineFirm.Statement.Account
import Refine.SeedEngineFirm.Statement.HonestFit
/-! # Decisions, key disputes and certificates on an account or a key name no honest holder

These claims read no code. At most f of all holders lie outside A. A premise on what a holder in A has signed speaks of the entries at hand
alone. That nobody else can sign in its name is the security of ML-DSA-87, and no claim here. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)

/-- All holders. -/
def everyone (t : keys.Terms) : ℕ := 2 ^ t.n.val - 1
/-- Terms with at most 3f + 1 holders, of which at most f lie outside A. -/
def Among (t : keys.Terms) (A : ℕ) : Prop := Valid t ∧ t.n.val ≤ 3 * t.f.val + 1 ∧ A < 2 ^ t.n.val ∧ Most t (everyone t) A
/-- In each ring the values y of the holders in S fit, where that of the prover j counts as zero. -/
def FitWith (t : keys.Terms) (j : ℕ) (rings : List Ring) (S : ℕ) (y : ℕ → List Vec) : Prop := ∀ i < rings.length,
  Lie t rings[i]! 1 S fun l => if l = j then .zero rings[i]! 1 else (y l)[i]!

/-- **The decision names no honest holder.** Let the first answer of each member of A but j, if any, hold its values y, and let these fit, with zero at j if j lies in A.
Then no member of A is named. A decision clears j exactly if zero at j fits these values, and else names it. It is reached if 2f + 1
members of A have answered, where j counts. -/
def DecisionSpares : Prop := ∀ t A j (rings : List Ring) (answers : List (ℕ × Bytes)) y, Among t A → j < t.n.val → rings.Sublist accountRings →
  (∀ l ∈ members A, l ≠ j → ∀ a ∈ answers.find? (·.1 = l), a.2.length = eachBytes rings ∧ eachOf rings a.2 = some (y l)) →
  FitWith t j rings A y → let d := decided t j rings answers
  Disjoint (members d.2) (members A) ∧ (∀ c ∈ d.1, (c = true ↔ FitWith t j rings (A ||| 2 ^ j) y) ∧ d.2.testBit j = !c) ∧
  (2 * t.f.val < ((members A).filter fun l => l = j ∨ l ∈ answers.map (·.1)).card → d.1.isSome)

/-- The values that the key of the set of a spot gives. -/
def trueValue (t : keys.Terms) (setup kid : Bytes) (seed : ℕ → Bytes) (s : Site) : Bytes :=
  spotValue setup (kBytes (wholeKey t setup kid seed s.set)) s
/-- **A key dispute names no honest holder.** Let the members of A among H send their points. Then points that fit give the key, and the
named holders are signers of claims that the key does not give, and holders outside A. The points fit if 2f + 1 members of A send them and
all points have 32 bytes. -/
def KeySpares : Prop := ∀ t setup seed A k kid (s : Site) (claims : List Entry) H (points : List Bytes), Among t A → OneSetup t setup seed A k →
  s.set < 2 ^ t.n.val → H < 2 ^ t.n.val → (∀ e ∈ claims, e.by' < t.n.val) →
  (∀ l ∈ members H ∩ members A, points[(listed H).idxOf l]! = kBytes (keyPoint (k l) kid s.set)) →
  let False' (l : ℕ) := ∃ e ∈ claims, e.by' = l ∧ e.values ≠ trueValue t setup kid seed s
  (∀ o ∈ openedKey t H points, Holds o.1 H A ∧ o.2 = kBytes (wholeKey t setup kid seed s.set)) ∧
  (∀ U ∈ namedBy t setup s claims H points, ∀ l < t.n.val, (False' l → U.testBit l) ∧ (l ∈ members A → U.testBit l → False' l)) ∧
  ((∀ p ∈ points, p.length = 32) → 2 * t.f.val < (members H ∩ members A).card → (openedKey t H points).isSome)

/-- **On a spot a point of a key leaves only after a false claim.** A request that a holder answers holds a signed claim of a member that the key
does not give. -/
def PointGuarded : Prop := ∀ setup seed k b request y, bytes k.«name».val = setup → pointFor k b request = .ok y →
  ∃ s ∈ spotOf k.terms (request.take 147), ∃ e, e.bytes <:+: request ∧ Claimed b setup s e ∧ e.values ≠ trueValue k.terms setup b.kid seed s

/-- x is a certificate on an account of j with these signed values, and all its signatures hold. -/
def OnAccount (b : Board) (x : Bytes) (j : ℕ) (sm : Bytes) (mark : ℕ) (l : List Entry) : Prop := ∃ sig,
  x = le 1 0 ++ le 1 j ++ sm ++ sig ++ le 1 mark ++ l.flatMap Entry.bytes ∧ Signs b .Summary j sm [] sig ∧
  ∀ e ∈ l, e.by' ≠ j ∧ Signs b .Value e.by' sm (le 1 mark ++ e.values) e.sig
/-- x is a certificate on a key with this claim and these signed points, and all its signatures hold. -/
def OnKey (t : keys.Terms) (setup : Bytes) (b : Board) (x : Bytes) (s : Site) (c : Entry) (l : List Entry) : Prop :=
  x = le 1 1 ++ spotBytes s ++ c.bytes ++ l.flatMap Entry.bytes ∧ spotOf t (spotBytes s) = some s ∧ Claimed b setup s c ∧
  ∀ e ∈ l, Signs b .Point e.by' (spotDigest setup s) e.values e.sig
/-- **A judge names no honest holder.** A certificate that names U has one of the two forms. On an account, let the signed values of the
members of A be values y that fit, with zero at j if j lies in A. Then U misses A, and holds j exactly if zero at j does not fit these values. On a key, let the members of
A have signed their points. Then U holds the claimant if the key does not give its claim, and no other member of A. -/
def JudgeSpares : Prop := ∀ t setup b x U, Valid t → t.n.val ≤ 3 * t.f.val + 1 → b.keys.length = t.n.val → judged t setup b x = .ok U →
  (∃ j sm mark l, OnAccount b x j sm mark l ∧ ∀ A y, Among t A → (∀ e ∈ l, e.by' ∈ members A → eachOf (markedBy mark) e.values = some (y e.by')) →
    FitWith t j (markedBy mark) A y → Disjoint (members U) (members A) ∧ (U.testBit j ↔ ¬ FitWith t j (markedBy mark) (A ||| 2 ^ j) y)) ∨
  ∃ s c l, OnKey t setup b x s c l ∧ ∀ seed A k, Among t A → OneSetup t setup seed A k →
    (∀ e ∈ l, e.by' ∈ members A → e.values = kBytes (keyPoint (k e.by') b.kid s.set)) →
    let False' := c.values ≠ trueValue t setup b.kid seed s
    (False' → U.testBit c.by') ∧ ∀ l ∈ members A, U.testBit l → l = c.by' ∧ False'

/-- **An opened sketch names no honest holder.** Let each member of A among H answer with its point of the key and a point y of the mask,
and let these fit. Then none of them is off, and the key and the mask are those that their points give. -/
def SketchSpares : Prop := ∀ t setup seed A k kid ring pair H (answers : List Bytes) y, Among t A → OneSetup t setup seed A k →
  RingOk ring → ring ≠ .Six → pair < 2 ^ t.n.val → H < 2 ^ t.n.val → Lie t ring 1 A y →
  (∀ l ∈ members H ∩ members A, let a := answers[(listed H).idxOf l]!
    a.take 32 = kBytes (keyPoint (k l) kid pair) ∧ maskIn ring a = some (y l)) →
  ∀ o ∈ openedBy t ring H answers, Disjoint (members o.1) (members A) ∧ o.2.1 = kBytes (wholeKey t setup kid seed pair) ∧
    o.2.2 = through t ring 1 A y (slotAt t 0)

/-- **A signature of a holder holds** under a board that lists the public key of its seed and its context. -/
def SignsHold : Prop := ∀ seed pk (p : Pen) (b : Board) tag on values n sig, Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used seed = some (pk, p.key) →
  b.keys[p.me]? = some pk → b.context = p.context → p.Gives (claimText b.kid tag p.me on values) n sig →
  Signs b tag p.me on values sig ∧ sig.length = 4627

end Refine.SeedEngineFirm.Honest
