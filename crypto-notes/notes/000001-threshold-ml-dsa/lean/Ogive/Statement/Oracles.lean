import Common.Hops.Game
import Ogive.Statement.Row
/-! # The oracles

Each name of the protocol's hash is a random oracle of its own on typed inputs, beside the hash of FIPS 204. An answer holds the values that a
party reads from the output. The game has one key, so its identifier gid is a constant and is left out of all inputs.

*Keyed cells* stand for F under the own key of a party or the key of a pair, and for the hash that gives the common key of a set. The key is
ideal, so these are random functions, and the adversary may call one only if the corrupt party holds its key. The last three kinds of cells are
the secrets of an ideal pool with kits, and nobody but the game reads them. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common

/-- A row with its samplers, N parties, the count T of approvers, the team of a key for two pairs, the corrupt party u, and the cap on
attempts. -/
structure Setting where (ρ : Row) (D : Draws) (N T : ℕ) (team : Finset (Fin N)) (u : Fin N) (Qa : ℕ)
variable (f : Form) (Γ : Setting)
abbrev Setting.Party := Fin Γ.N
/-- A set that takes part, listed by place. -/
abbrev Seats := Fin f.places → Γ.Party
variable {Γ}
/-- The list is in the order of the specification. -/
def Seated : (f : Form) → Seats f Γ → Prop
  | .three, S => StrictMono S
  | .pairs _, S => S 0 < S 1 ∧ S 2 < S 3 ∧ S 0 ∈ Γ.team ∧ S 1 ∈ Γ.team ∧ S 2 ∉ Γ.team ∧ S 3 ∉ Γ.team
variable {f}
/-- The parties of a group. -/
def Seats.group (S : Seats f Γ) (g : Fin f.groups) : Finset Γ.Party := (univ.filter (f.Holds · g)).image S

/-! ## Streams -/
/-- One value on the circle for each place of a stage. -/
abbrev Counts (Γ : Setting) := Fin 64 → Γ.ρ.Circle
/-- The four streams of a stage: hiding bits, the words for cancelling masks, the rows η with the spare row at none, and the rows ψ. -/
abbrev Masks (Γ : Setting) := (Fin 64 → Word) × (Fin 64 → Word) × (Fin 64 → Option Γ.ρ.Circle → Word) × (Fin 64 → Γ.ρ.Circle → Word)
/-- A slot, and what a party of a pair sends for a stage: flags, keys and slots. -/
abbrev Slot := Bits 12800
abbrev Bodies := Word × (Fin 64 → Key) × (Fin 8 → Slot)
/-- The names and further inputs of a stream. -/
inductive Use (Γ : Setting)
  | nonce (toss : Hash) (j : ℕ) | noise (toss : Hash) (j : ℕ) | accept (j : ℕ) | half (d₁ : Hash) (i : Γ.Party) | link (j : Γ.Party)
  | stage (d : Hash) | veil (d₂ : Hash) (place kit : ℕ) | cover (lb : Hash) | mate (d : Hash) (j : Γ.Party) | fill (d : Hash) (j : Γ.Party) (x : Key)
abbrev Use.Ans : Use Γ → Type
  | nonce .. => Γ.D.Coins | noise .. => Option Γ.D.Noise | accept _ => Fin 64 → Rime.B 8 | half .. | link _ | cover _ | mate .. => Key
  | stage _ => Masks Γ | veil .. => Γ.ρ.Circle | fill .. => Bodies
def Use.law : (x : Use Γ) → PMF x.Ans
  | nonce .. => Γ.D.coins | noise .. => Γ.D.noise
  | accept _ | half .. | link _ | cover _ | mate .. | stage _ | veil .. | fill .. => unif _

/-! ## The hash with names -/
/-- A request of three signers after List, without the name of its list. -/
inductive Request (Γ : Setting)
  | first (n kit : ℕ) (coin : Fin 3 → Key) | later (n kit : ℕ) (told : Counts Γ) | release (k : ℕ) (told : Counts Γ)
/-- The pads of a block, each unless its bytes run out. -/
abbrev Pads (Γ : Setting) := Fin 64 → Option Γ.ρ.Half
/-- The inputs. Both forms read the seven kinds after pool, three signers the next six, and two pairs pool and the last eight. -/
inductive Point (f : Form) (Γ : Setting)
  | pool (S : Seats f Γ) (J : ℕ) (r : Fin f.places → Salt)
  | token (pid : Hash) (a K : ℕ) (i : Γ.Party) | commit (pid : Hash) (a K : ℕ) (i : Γ.Party) (sd : Salt)
  | content (pid : Hash) (S : Seats f Γ) (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
  | list (pid : Hash) (S : Seats f Γ) (approvers : Finset Γ.Party) (w : ℕ) (mu : Bytes) (places : List (ℕ × Hash))
  | shift (coin : Fin f.groups → Key) (d₁ : Hash) (k : ℕ) | opened (d₁ : Hash) (coin : Fin f.groups → Key)
  | stream (key : Key) (pid : Hash) (G : Finset Γ.Party) (x : Use Γ)
  | asked (pb : Hash) (r : Request Γ) | stage (d : Hash) (n kit : ℕ) (cts : List Bytes)
  | claim (d : Hash) (o : Fin 3 → Counts Γ) (count : ℕ) (claimed : Word) (pc : Fin 3 → Word) | call (d : Hash) (k : ℕ)
  | blind (common : Key) (lb : Hash) | mask (pb : Hash) (i : Γ.Party) (sealed : Key)
  | across (lk : Key) (d₁ : Hash) | key (lk : Key) (d : Hash) (k : ℕ) (b : Bool) | start (lk : Key) (d : Hash)
  | begin (d : Hash) (G : Finset Γ.Party) (mates starts : Key × Key) | chain (ch : Hash) (flag : Bool) (keys : Key × Key)
  | shows (ch : Hash) (keys : Key × Key) | body (ch : Hash) (i : Γ.Party) (x : Key) | slot (ch : Hash) (shown : Key) (i : Γ.Party) (x : Key)
abbrev Point.Ans : Point f Γ → Type
  | pool .. | token .. | content .. | list .. | opened .. | asked .. | stage .. | claim .. | call .. | begin .. | chain .. => Hash
  | commit .. => Hash × Pads Γ | shift .. => Option (Vec 5 ℤ) | stream _ _ _ x => x.Ans | blind .. | mask .. => Resp
  | across .. | key .. | start .. | shows .. => Key | body .. => ZMod 2 × Key | slot .. => Slot
/-- A digest and 64 pads. A block of K attempts reads the first K. -/
def commitLaw (Γ : Setting) : PMF (Hash × Pads Γ) := do pure (← unif Hash, ← each 64 fun _ => unless' Γ.D.noPad (unif _))
def Point.law : (x : Point f Γ) → PMF x.Ans
  | commit .. => commitLaw Γ | shift .. => Γ.D.shift | stream _ _ _ x => x.law | blind .. | mask .. => maskLaw
  | pool .. | token .. | content .. | list .. | opened .. | asked .. | stage .. | claim .. | call .. | begin .. | chain ..
  | across .. | key .. | start .. | shows .. | body .. | slot .. => unif _

/-! ## Keyed cells -/
/-- F at the purposes TAG, POOL, GATE, SEAL and LINK, where l is the party that the counter names and m the other holder of the key. Then
the common key of a set, and for kit n of a pool the mask of a group, the number E and the pieces of the verdict bits. -/
inductive Keyed (Γ : Setting)
  | tag (i : Γ.Party) (label : Hash) | pool (G : Finset Γ.Party) (pid : Hash) | gate (l m : Γ.Party) (ct : Hash)
  | «seal» (l m : Γ.Party) (lb : Hash) | link (l m : Γ.Party) (pid : Hash) | common (S : Finset Γ.Party) (pid : Hash)
  | mask (pid : Hash) (n : ℕ) (g : Fin 3) | number (pid : Hash) (n : ℕ) | piece (pid : Hash) (n : ℕ) (g : Fin 3)
abbrev Keyed.Ans : Keyed Γ → Type
  | tag .. | gate .. => Salt | pool .. | «seal» .. | link .. | common .. => Key
  | mask .. => Γ.ρ.Circle | number .. => ℕ | piece .. => Γ.ρ.Circle → ZMod 2
def Keyed.law : (x : Keyed Γ) → PMF x.Ans
  | number .. => Γ.D.kit | tag .. | gate .. | pool .. | «seal» .. | link .. | common .. | mask .. | piece .. => unif _
/-- The corrupt party holds the key. It knows the common key of a set if it lies in the set, since it then holds all seeds outside. -/
def Keyed.Known : Keyed Γ → Prop
  | tag i _ => i = Γ.u | pool G _ | common G _ => Γ.u ∈ G | gate l m _ | «seal» l m _ | link l m _ => l = Γ.u ∨ m = Γ.u
  | mask .. | number .. | piece .. => False

/-! ## Code -/
abbrev Side (f : Form) (Γ : Setting) := Point f Γ ⊕ Keyed Γ
abbrev Side.Ans : Side f Γ → Type := Two Point.Ans Keyed.Ans
def Side.law : (z : Side f Γ) → PMF z.Ans | .inl x => x.law | .inr x => x.law
abbrev Ora (f : Form) (Γ : Setting) := Bytes ⊕ Side f Γ
abbrev Ora.Ans : Ora f Γ → Type := Two (fun _ => Out) Side.Ans
def Ora.law : (z : Ora f Γ) → PMF z.Ans | .inl _ => unif Out | .inr z => z.law
abbrev Code (f : Form) (Γ : Setting) := Prog (Ora f Γ) Ora.Ans
def fips (y : Bytes) : Code f Γ Out := call (R := Ora.Ans) (.inl y)
def H (x : Point f Γ) : Code f Γ x.Ans := call (R := Ora.Ans) (.inr (.inl x))
def F (x : Keyed Γ) : Code f Γ x.Ans := call (R := Ora.Ans) (.inr (.inr x))
/-- Stream, for the group g of a pool. -/
def stream (pid : Hash) (S : Seats f Γ) (g : Fin f.groups) (x : Use Γ) : Code f Γ x.Ans := do
  H (.stream (← F (.pool (S.group g) pid)) pid (S.group g) x)
/-- What the adversary may call: the hash of FIPS 204, the hash with names, and keyed cells. -/
abbrev Ora.Reply : Ora f Γ → Type | .inl _ => Out | .inr (.inl x) => x.Ans | .inr (.inr x) => Option x.Ans
def Ora.answer : (z : Ora f Γ) → Code f Γ z.Reply
  | .inl y => fips y | .inr (.inl x) => H x | .inr (.inr x) => if x.Known then some <$> F x else pure none
end Ogive
