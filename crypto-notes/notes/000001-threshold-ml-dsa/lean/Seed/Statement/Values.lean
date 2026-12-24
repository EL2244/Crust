import Seed.Statement.Mac
/-! # Varve: the values of a session

A session prepares the views of one epoch. Each counted party shares, at degree f, a pad and a mask for every view and
a part of the coin. The pads of T parties, the base, define for each view a polynomial of degree below T. A public
table lets anyone test a 32-byte key against a check value and turn it into one point of that polynomial. -/
noncomputable section
namespace Seed
open Classical Finset

/-- The value at x of the polynomial of degree below the size of J that takes the value y i at each i in J. -/
def through {F M : Type} [Field F] [AddCommGroup M] [Module F M] (J : Finset F) (y : F → M) (x : F) : M :=
  ∑ i ∈ J, (∏ l ∈ J.erase i, (x - l) / (i - l)) • y i

/-- S names the sessions that are run, U views, V rows of the table and P parties. View u reads row (row u). Rows past
the epoch's last planned view serve windows of views that grow, so several views may read one row. In a session a party
is named by its point, a nonzero element of F. A pad has a head of a values, which the seed hashes, and a tail of t v
values, which hides a Varve key. -/
structure Setup (F S U V P : Type) [Field F] where
  row : U → V
  committee : S → Finset F
  party : S → F → P
  (f T : S → ℕ)
  (a w c : ℕ)
  t : V → ℕ
  mac : (v : V) → (Fin c → F) → ((Fin a → F) × (Fin (t v) → F)) →ₗ[F] (Fin w → F)

/-- A secret is a party's long-term secret, or the shared key of the capsule from helper h to party j in session s. -/
inductive Name (F S P : Type) | own (a : P) | capsule (s : S) (j h : F)

namespace Setup
variable {F S U V P K Y : Type} [Field F] (p : Setup F S U V P)
abbrev Head := Fin p.a → F
abbrev Tail (v : V) := Fin (p.t v) → F
abbrev Pad (v : V) := p.Head × p.Tail v
abbrev Tag := Fin p.w → F
abbrev Coin := Fin p.c → F
/-- A pad with its mask, or two values that are read alike. -/
abbrev Pair (v : V) := p.Pad v × p.Tag
/-- All that one party deals: a pad and a mask for each view, and a part of the coin. -/
abbrev Row := ((v : V) → p.Pair v) × p.Coin

/-- The honest randomness and the three random oracles. An address (s, v, j, h), at row v, is party j's own for h = 0,
and else that of helper h for j. The last two fields stand in for seeds and tails in the secrecy game's second world. -/
structure Draws (K Y : Type) where
  secret : Name F S P → K
  part : S → F → p.Coin
  coef : (s : S) → F → Fin (p.f s) → p.Row
  key : S → V → F → F → K → K
  pad : S → (v : V) → F → F → K → p.Pair v
  seed : S → U → p.Head → Y
  freshSeed : S → U → Y
  freshTail : S → (v : V) → p.Tail v

/-- The record that ends the dealing: the counted dealers, the base, and the polynomials of the dealers in forged. -/
structure Deal where
  (dealers base forged : Finset F)
  poly : F → ℕ → p.Row

/-- The record that fixes the helpers' files: the listed helpers, and for those in forged the file itself and the shared
key of each capsule, or none for the helper's own honest capsule, which it may post again beside a new file. -/
structure Fix (K : Type) where
  (listed forged : Finset F)
  capsule : F → F → Option K
  file : (v : V) → F → F → p.Pair v

def name (s : S) (j h : F) : Name F S P := if h = 0 then .own (p.party s j) else .capsule s j h

variable {p} (ω : p.Draws K Y) (s : S) (D : p.Deal) (X : p.Fix K) (v : V)
def trueKey (j h : F) : K := ω.key s v j h (ω.secret (p.name s j h))
def truePad (j h : F) : p.Pair v := ω.pad s v j h (trueKey ω s v j h)
/-- The point at x of the polynomials of degree f that an honest party i deals. -/
def honest (i x : F) : p.Row :=
  (fun v => truePad ω s v i 0, ω.part s i) + ∑ k : Fin (p.f s), x ^ (k.val + 1) • ω.coef s i k
def dealt (i x : F) : p.Row :=
  if i ∈ D.forged then ∑ k ∈ range (p.f s + 1), x ^ k • D.poly i k else honest ω s i x
/-- The point at x of the sharing of the coin. The coin is its value at 0. -/
def coin (x : F) : p.Coin := ∑ i ∈ D.dealers, (dealt ω s D i x).2
/-- The check value of a pad and its mask. -/
def check (y : p.Pair v) : p.Tag := y.2 + p.mac v (coin ω s D 0) y.1
/-- The point at x of the sharing of P_v(j) and of its mask. -/
def column (j x : F) : p.Pair v := through D.base (fun i => (dealt ω s D i x).1 v) j
/-- P_v(j). The seed hashes the head of P_v(0). -/
def point (j : F) : p.Pad v := (column ω s D v j 0).1
/-- What an honest helper h posts for a missing party j: its points, less the pad and mask under the capsule's key. -/
def trueFile (j h : F) : p.Pair v := column ω s D v j h - truePad ω s v j h
def file (j h : F) : p.Pair v := if h ∈ X.forged then X.file v j h else trueFile ω s D v j h
/-- The table's entry at an address: an offset and a check value. On the base the offset is zero. -/
def entry (j h : F) : p.Pair v :=
  if h = 0 then (point ω s D v j - ((dealt ω s D j 0).1 v).1, check ω s D v ((dealt ω s D j 0).1 v))
  else ((file ω s D X v j h).1, check ω s D v (column ω s D v j h) - check ω s D v (file ω s D X v j h))
/-- The key k fits the entry at (s, v, j, h), -/
def Fits (j h : F) (k : K) : Prop := check ω s D v (ω.pad s v j h k) = (entry ω s D X v j h).2
/-- and then it gives this point. -/
def gives (j h : F) (k : K) : p.Pad v := (ω.pad s v j h k).1 + (entry ω s D X v j h).1
/-- The places at which the table has an entry for party j. -/
def places (j : F) : Finset F := if j ∈ D.dealers then {0} else X.listed
/-- The key that party j derives at the place h. -/
def derived (j h : F) : K := match (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
  | some κ => ω.key s v j h κ
  | none => trueKey ω s v j h
/-- A vote's field passes: one key for a counted party, f + 1 helpers' keys for a missing one, and each fits. -/
def Passes (j : F) (J : Finset F) (ks : F → K) : Prop :=
  J ⊆ places D X j ∧ #J = (if j ∈ D.dealers then 1 else p.f s + 1) ∧ ∀ h ∈ J, Fits ω s D X v j h (ks h)
/-- The point of P_v that a field gives. -/
def read (j : F) (J : Finset F) (ks : F → K) : p.Pad v := through J (fun h => gives ω s D X v j h (ks h)) 0
/-- The value that the fields of a set of signers open. -/
def opened (signers : Finset F) (J : F → Finset F) (ks : F → F → K) : p.Pad v :=
  through signers (fun j => read ω s D X v j (J j) (ks j)) 0
end Setup
end Seed
