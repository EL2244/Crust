import Seed.Statement.Kem
/-! # The own-key timelock: sealing, opening and verdicts

Each party announces, for one view, the digest of a secret release and the KEM key that the release gives. A sender
shares a secret σ over the keys of a table, at threshold t, and masks the message by a hash of σ. A reader opens the
slots whose releases it holds, interpolates σ and seals again. In the protocol F is Z_3329, V is F^21, W holds strings of
32 bytes, L strings of 64 bytes, the KEM is ML-KEM-1024, and a label l names the table's digest, sender and purpose. -/
noncomputable section
namespace Seed.OwnKeys
open Classical Finset

/-- The five hash functions. seed reads the salt, and wrap reads the head (l, w, v) of a sealed message. -/
structure Hashes (N : ℕ) (V W L Lb Sd C : Type) where
  announce : Fin N × W → W
  seed : W × Fin N × W → Sd
  expand : V → (Fin N → V) × (Fin N → W)
  mask : Lb × V → W × L
  wrap : (Lb × W × L) × Fin N × C × W → V × W
/-- The table of a view: the salt, a key and a digest for each party that has a slot, and the threshold. -/
structure Table (N : ℕ) (W EK : Type) where
  (salt : W) (entry : Fin N → Option (EK × W)) (t : ℕ)
/-- A sealed message: the slots (c, e, h), the masked message w and the hash v of σ. -/
abbrev Sealed (N : ℕ) (V W L C : Type) := (Fin N → Option (C × V × W)) × W × L
inductive Verdict (W : Type) | accept (M : W) | refuse | wait

variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W) (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb)

/-- The polynomial of degree below t with constant σ and further coefficients a, at the point z. -/
def poly (t : ℕ) (σ : V) (a : Fin N → V) (z : F) : V := σ + ∑ i : Fin N with i.val + 1 < t, z ^ (i.val + 1) • a i
/-- E(σ, M): the sealed message is a function of the secret σ. -/
def sealWith (σ : V) (M : W) : Sealed N V W L C :=
  let a := H.expand σ; let p := H.mask (l, σ)
  (fun j => (tb.entry j).map fun e =>
      let c := k.encaps e.1 (a.2 j); let y := H.wrap ((l, M + p.1, p.2), j, c)
      (c.1, poly tb.t σ a.1 (x j) + y.1, y.2),
    M + p.1, p.2)

/-- The check of a vote's field: r meets party j's digest and gives its key. -/
def Passes (j : Fin N) (r : W) : Prop := tb.entry j = some ((k.keygen (H.seed (tb.salt, j, r))).1, H.announce (j, r))
/-- The key that a reader gets from slot j of b, if it was given a release g j that passes. -/
def keyFrom (b : Sealed N V W L C) (g : Fin N → Option W) (j : Fin N) : Option W :=
  (g j).bind fun r => if Passes k H tb j r then (b.1 j).map fun s => k.decaps (k.keygen (H.seed (tb.salt, j, r))).2 s.1
    else none
/-- The share in slot j under the key κ, if the tag fits. -/
def shareFrom (b : Sealed N V W L C) (j : Fin N) (κ : W) : Option V := (b.1 j).bind fun s =>
  let y := H.wrap ((l, b.2), j, s.1, κ)
  if y.2 = s.2.2 then some (s.2.1 - y.1) else none
/-- The t lowest members of A. -/
def lowest (t : ℕ) (A : Finset (Fin N)) : Finset (Fin N) := A.filter fun j => #{i ∈ A | i < j} < t
/-- The value at 0 of the polynomial through the points (x j, y j), j in J. -/
def atZero (J : Finset (Fin N)) (y : Fin N → V) : V := ∑ j ∈ J, (∏ i ∈ J.erase j, x i / (x i - x j)) • y j
/-- A reader's verdict from the keys κ of its kept slots. With t good slots it finds σ and M and accepts on the test.
With fewer, it refuses if so many kept slots failed that t good ones cannot be had. Else a plain reader waits, and a
deciding reader refuses if any kept slot failed. -/
def judge (b : Sealed N V W L C) (κ : Fin N → Option W) (deciding : Bool) (test : V → W → Prop) : Verdict W :=
  let y j := (κ j).bind (shareFrom H l b j)
  let good := univ.filter fun j => (y j).isSome
  let failed := univ.filter fun j => (κ j).isSome ∧ y j = none
  if ∃ j, (b.1 j).isSome ≠ (tb.entry j).isSome then .refuse
  else if tb.t ≤ #good then
    let σ := atZero x (lowest tb.t good) fun j => (y j).getD 0
    let M := b.2.1 - (H.mask (l, σ)).1
    if test σ M then .accept M else .refuse
  else if #{j | (tb.entry j).isSome} < #failed + tb.t ∨ deciding ∧ failed.Nonempty then .refuse else .wait
/-- Open: the test is that sealing again gives b. -/
def read (b : Sealed N V W L C) (g : Fin N → Option W) (deciding : Bool) : Verdict W :=
  judge x H tb l b (keyFrom k H tb b g) deciding fun σ M => sealWith x k H tb l σ M = b

/-! ## Claims that hold for all hash functions and every KEM -/
/-- b is E(σ, M), and at slot j the reader with releases g gets a key κ other than the sender's. -/
def Misses (b : Sealed N V W L C) (g : Fin N → Option W) (j : Fin N) (κ κ' : W) : Prop := ∃ σ M e,
  sealWith x k H tb l σ M = b ∧ tb.entry j = some e ∧ κ' = (k.encaps e.1 ((H.expand σ).2 j)).2 ∧
    keyFrom k H tb b g j = some κ ∧ κ ≠ κ'
/-- Such a key κ has the tag of the sender's key: a collision of the tag. -/
def TagMet (b : Sealed N V W L C) (g : Fin N → Option W) : Prop := ∃ j κ κ' s, Misses x k H tb l b g j κ κ' ∧
  b.1 j = some s ∧ (H.wrap ((l, b.2), j, s.1, κ)).2 = (H.wrap ((l, b.2), j, s.1, κ')).2
/-- Two releases of one party have one digest: a collision of announce. -/
def DigestMet (g g' : Fin N → Option W) : Prop :=
  ∃ j, ∃ r ∈ g j, ∃ r' ∈ g' j, r ≠ r' ∧ H.announce (j, r) = H.announce (j, r')
/-- The points are distinct and nonzero, and the threshold is positive. -/
def Fit : Prop := Function.Injective x ∧ (∀ j, x j ≠ 0) ∧ 0 < tb.t

/-- One verdict. Two plain readers that decide agree, whatever releases they hold, unless their runs show a collision
of the tag or of the digest. Nothing is assumed of decapsulation, and the chance of a
collision is left to proofs/own-key-timelock.md (after Theorem 1). -/
def OneVerdict : Prop := Fit x tb → ∀ b g g', read x k H tb l b g false ≠ .wait → read x k H tb l b g' false ≠ .wait →
  read x k H tb l b g false = read x k H tb l b g' false ∨
    TagMet x k H tb l b g ∨ TagMet x k H tb l b g' ∨ DigestMet H g g'
/-- A deciding reader with t releases that pass never waits. Two readers of any kind that decide agree, unless b is
sealed honestly and decapsulation misses the sender's key at a kept slot. -/
def Decides : Prop := Fit x tb → ∀ b g,
  (tb.t ≤ #{j | ∃ r ∈ g j, Passes k H tb j r} → read x k H tb l b g true ≠ .wait) ∧
  ∀ g' d d', read x k H tb l b g d ≠ .wait → read x k H tb l b g' d' ≠ .wait →
    read x k H tb l b g d = read x k H tb l b g' d' ∨ ∃ j κ κ', Misses x k H tb l b g j κ κ' ∨ Misses x k H tb l b g' j κ κ'
/-- Opening. An honestly sealed message opens from any t releases that pass, unless decapsulation misses. -/
def Opens : Prop := Fit x tb → ∀ σ M g d, tb.t ≤ #{j | ∃ r ∈ g j, Passes k H tb j r} →
  read x k H tb l (sealWith x k H tb l σ M) g d = .accept M ∨
    ∃ j κ κ', Misses x k H tb l (sealWith x k H tb l σ M) g j κ κ'
/-- A miss is a failure of decapsulation under the key of a release that meets its digest, on coins that expand gave.
Seed.OwnKeys.Search bounds the search for one. -/
def MissFails : Prop := ∀ b g j κ κ', Misses x k H tb l b g j κ κ' → ∃ r σ, ∃ e ∈ tb.entry j, H.announce (j, r) = e.2 ∧
  let key := k.keygen (H.seed (tb.salt, j, r)); let c := k.encaps key.1 ((H.expand σ).2 j)
  k.decaps key.2 c.1 ≠ c.2
end Seed.OwnKeys
