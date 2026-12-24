import Digest.Family.Statement

/-!
# Formats of the ring members

How a pair is drawn from a stream, how the digits of a signature become one polynomial, and which bits of a
coefficient a digest keeps.
-/

namespace Digest.Family

open Finset

variable {n m limit : ℕ}

/-! ## Streams -/

/-- A hash output, cut into n draws of 6 bytes. -/
abbrev Draws (n : ℕ) := Fin n → Fin (2 ^ 48)
/-- The draws modulo 2^46 that lie below P, in order. -/
def keptIn (x : Draws n) : List ℕ := (List.ofFn fun i => (x i).val % 2 ^ 46).filter (· < P)
/-- The first m kept draws, if there are as many. -/
def valuesOf (m : ℕ) (x : Draws n) : Option (Fin m → ZMod P) :=
  if (keptIn x).length < m then none else some fun i => ((keptIn x).getD i 0 : ℕ)
/-- The stream with the values v written over its first kept draws. A short stream stays. -/
def plantIn (x : Draws n) (v : Fin m → ZMod P) : Draws n :=
  if (keptIn x).length < m then x else fun i =>
    .ofNat _ ((overwrite (List.ofFn fun i => (x i).val) (List.ofFn fun i => (v i).val)).getD i 0)
/-- The first 4,096 values give the upper element, and the next 4,096 the lower one. -/
def pair (v : Fin 8192 → ZMod P) : KeyMatrix (ring limit) := .of fun t _ => .of fun u =>
  v (.ofNat _ (t.elim (fun _ => 0) (fun _ => 4096) + u.val))

/-- **Planting** for any counts of draws and values. For the ring members, 8,192 values are one pair, and a uniform
stream of 8,600 draws gives none with a chance of at most 2^-240. -/
def Streams : Prop :=
  (∀ n m, (∀ (x : Draws n) (v : Fin m → ZMod P), valuesOf m (plantIn x v) = (valuesOf m x).map fun _ => v) ∧
    (PMF.uniformOfFintype (Draws n × (Fin m → ZMod P))).map (fun z => plantIn z.1 z.2) = PMF.uniformOfFintype _) ∧
  (∀ limit, Function.Bijective (pair (limit := limit))) ∧
  chance ((PMF.uniformOfFintype (Draws 8600)).map fun x => (valuesOf 8192 x).isNone) ≤ 2⁻¹ ^ 240

/-! ## Digits -/

/-- Coefficient 16 v + i holds coefficient v of digit i. -/
def interleave (X : Digest.Digits) : Digits (ring limit) := .of fun _ _ => .of fun u =>
  if u.val % 16 < 11 then digit X (u.val % 16) (.ofNat _ (u.val / 16)) else 0
@[inherit_doc interleave]
def spread (Y : Digits (ring limit)) : Digest.Digits := .of fun c g => .of fun v =>
  if 6 * c.val + g.val < 11 then Y 0 0 (.ofNat _ (16 * v.val + (6 * c.val + g.val))) else 0

/-- **Interleaving** keeps digits in range both ways, and spread undoes it. So pack and unpack of Digest.Statement
serve the ring members. -/
def Interleaving : Prop := ∀ limit,
  (∀ X, Digest.InRange X → InRange (ring limit) (interleave X) ∧ spread (limit := limit) (interleave X) = X) ∧
    ∀ Y, InRange (ring limit) Y → Digest.InRange (spread Y)

/-! ## Rounding -/

/-- The value of the code of z with its k low bits cleared. -/
def clear (k z : ℕ) : ℕ := uncode (code z / 2 ^ k * 2 ^ k)
/-- A residue is l + 64 y + Ω t with l < 64. An upper coefficient keeps t and all but k bits of y. A lower one keeps
all but k' bits of t. -/
def rounded (p : Params) (k k' : ℕ) (S : Value p) : Value p := .of fun t g => .of fun u =>
  let x := (S t g u).val
  (t.elim (fun _ => 64 * clear k (x % Ω / 64) + Ω * (x / Ω)) (fun _ => Ω * clear k' (x / Ω)) : ℕ)
/-- Digits in range open their rounded sum. -/
def Rounds (p : Params) (k k' : ℕ) : Prop :=
  ∀ {ι : Type} (M : ι → KeyMatrix p) (s : Finset ι) (X : ι → Digits p), (∀ j ∈ s, InRange p (X j)) →
    Opens p M s (rounded p k k' (∑ j ∈ s, M j * red p (X j))) X

/-- **Rounding.** The ring form keeps 32 bits of an upper coefficient and 20 of a lower one, and its shown part keeps
24 and 12. -/
def Rounding : Prop := ∀ limit, Rounds (ring limit) 8 0 ∧ Rounds (shown limit) 16 8

end Digest.Family
