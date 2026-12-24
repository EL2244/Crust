import LargeTables.Statement.Claims
import MoulinTables.Statement.Honest

/-! # Frazil for large groups with few signers: the profile and the ideal steps

The setting is that of proofs/tables-large-alone.md. N *holders*, at most f of them corrupt, hold the key and prepare as *helpers*. They hand their outputs to T named
*signers*, of which at most T - 1 are corrupt. Tables, nonces, kits, the number T'(c), the verdict and Pick are those of LargeTables.

The *vault* holds all secrets of the ideal steps, and the oracle H₊. It tests no rule. A *hand-off* gives signers a *pool*
of attempts and kits under a *name*, and a *position* of a list is an attempt with a kit. The model makes the following choices. The first two favour the
adversary, and the next two narrow the claims.

* One call of Commit draws the noise of all honest makers of an attempt under one name, and shows Ω whole.
* The adversary names the share of each maker as a function of all nonces, and may move the centre of its noise, as in LargeTables.
* One pair T₁, T₂ with one pair of widths serves all hand-offs, at all numbers M of helpers and κ of slots. So the rows of Witness/Rows at 25, 50 and 100
  holders admit only M ≥ T₂ = 19, 36 and 68.
* Digests are ideal. The name hid is the request itself, a root is the list of commitments that it hashes, and an input of H₊ holds the list in place of d₁. The list
  holds the message where d₁ holds μ, so two listed messages with one μ are not priced.
* A request names groups, wires and pairs as sets, so it names each once by its type. -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Plus Row KeyTest)
open LargeTables (Long Kit Split statistic index)
open Moulin (Digits)

/-- Strings of 32 and of 64 bytes, with XOR as their sum. -/
abbrev Word := Fin 256 → ZMod 2
abbrev Digest := Fin 512 → ZMod 2
/-- The name of the attempt or kit in slot s of the group or wire g of the batch b. -/
abbrev nameOf (b g s : ℕ) : Name := Nat.pair b (Nat.pair g s)

/-- The request of a hand-off, among N holders and N' signers, for batches of at most b groups or wires: S with its salts, L, κ, one batch of attempts and one of
kits, groups, wires of kits and pairs. -/
structure Request (N N' b : ℕ) where
  (signers : Finset (Fin N')) (salt : Fin N' → ℕ) (helpers : Finset (Fin N)) (slots : ℕ) (attempts kits : Name)
  (groups wires : Finset (Fin b)) (pairs : Finset (Fin b × Fin b))
namespace Request
variable {N N' b : ℕ} (x : Request N N' b)
/-- The attempts and the kits that are handed. -/
def allAttempts : Finset Name := (x.groups ×ˢ range x.slots).image fun z => nameOf x.attempts z.1 z.2
def allKits : Finset Name := (x.wires ×ˢ range x.slots).image fun z => nameOf x.kits z.1 z.2
def Has : Item → Prop | .attempt a => a ∈ x.allAttempts | .kit κ => κ ∈ x.allKits | .coin _ => False
/-- The attempt and the kit lie in one slot of a pair. -/
def Pairs (a κ : Name) : Prop := ∃ z ∈ x.pairs, ∃ s < x.slots, a = nameOf x.attempts z.1 s ∧ κ = nameOf x.kits z.2 s
/-- A set as a string of bits. -/
def bitsOf {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ i.val
/-- A number that names the request with the index of a coin: the binary digits of each field, with the digit 2 after each, read in base 3. -/
def code (i : ℕ) : Name := Nat.ofDigits 3 ((i :: x.slots :: x.attempts :: x.kits :: bitsOf x.signers :: bitsOf x.helpers :: bitsOf x.groups :: bitsOf x.wires ::
  bitsOf (x.pairs.map finProdFinEquiv.toEmbedding) :: List.ofFn x.salt).flatMap fun n => Nat.digits 2 n ++ [2])
end Request

/-- What is fixed outside the protocol. -/
structure Profile where
  (N f N' T T₁ T₂ : ℕ)
  /-- The cap on the groups or wires of a batch, and on the coins of a salt. -/
  most : ℕ
  /-- Lists are chains of up to 16 positions, or hold one position. -/
  chain : Bool
  /-- The numbers M of helpers and κ of slots that a batch may have. -/
  admits : ℕ → ℕ → Prop
  /-- The holder that a signer is. Inside this is the holder with its number, and outside there is none. No premise ties the two corrupt sets to it. -/
  self : Fin N' → Option (Fin N)
  /-- The makers R₂ of an attempt, in order, by a rule on the request. The first T₁ of them form R₁. -/
  maker : Request N N' most → Name → Fin T₂ → Fin N
  /-- The deviations of a maker's noise. -/
  dev : ℝ × ℝ
  /-- The 16 offsets that are hashed, in order. -/
  rank : Mat → Digits → Fin 16 → Fin 8192
  /-- What a request for steps 2 to 4 tells beside the numbers D*. The digest d hashes it. On messages it holds W*, e* and e'*. -/
  Said : Type
namespace Profile
variable (p : Profile)
abbrev Helper := Fin p.N
abbrev Signer := Fin p.N'
abbrev Req := Request p.N p.N' p.most
/-- The makers of an attempt, by their places, as the holders of LargeTables. R₁ and R₂ are the panels at all places. No signing step of that folder runs. -/
@[reducible] def makers : LargeTables.Profile :=
  { N := p.T₂, f := p.f, T := p.T₂, T₁ := p.T₁, T₂ := p.T₂, chain := p.chain, wide _ _ := {t | t.val < p.T₁}, narrow _ _ := univ
    dev := p.dev, rank := p.rank, Toss := Digest }
/-- The longest list. -/
def longest : ℕ := if p.chain then 16 else 1
/-- The bounds on a profile that the proof over the ideal steps reads. The first one asks f < T₁ ≤ T₂ ≤ 256, noise that is wide enough with T₁ - f and T₂ - f honest
makers, and a ranking. They ask no honest majority and let makers lie outside L, since the steps are ideal. The messages ask for senders and makers in L, with
2f + 2κ - 1 senders of a product, and for f + κ ≤ T₁ (Wire/Rings). The setting of proofs/tables-large-alone.md also has f < T inside. -/
structure Ok : Prop where
  base : p.makers.Ok
  holders : p.N ≤ 256
  /-- Each set L that is admitted has an honest member. -/
  helpers : ∀ M κ, p.admits M κ → p.f < M
  /-- This holds also for requests that nobody takes, where any distinct holders serve. -/
  distinct : ∀ x a, Injective (p.maker x a)
end Profile

variable (p : Profile)
/-- A coin: the request, and the index of the coin among those of the salts. It also names the list that spends it. -/
abbrev Coin := p.Req × ℕ
/-- One seed for each signer. True seeds are zero outside S. -/
abbrev Seeds := p.Signer → Word
/-- A list, as d₁ fixes it: the coin, the message, the root, and the positions, each with its w*. -/
structure Listing where (coin : Coin p) (msg : Bytes) (root : p.Signer → Digest) (positions : List Position)

/-- The calls of the ideal steps. -/
inductive Ask
  | key
  /-- A new nonce and a new kit. They show nothing. -/
  | nonce (a : Name) | kit (κ : Name)
  /-- Commit on the attempt a under the name x, by all makers whose places lie outside D. It shows Ω. -/
  | commit (x : p.Req) (a : Name) (D : Finset (Fin p.T₂)) (split : Split p.makers)
  /-- The oracle H₊. -/
  | plus (e : Seeds p) (l : Listing p) (i : ℕ)
  /-- The seed of an honest signer, at a call of List that is not the last one. -/
  | seed
  /-- The last honest call, by j. The seeds of all others are known, or ⊥ was named. It shows the seed of j. -/
  | complete (l : Listing p) (j : p.Signer) (known : Option (Seeds p))
  /-- The number D = T'(c) + ρ. -/
  | number (a κ : Name) (c : Chal)
  /-- The verdict at the number D, and Z if it is a pass. -/
  | verdict (x : p.Req) (a κ : Name) (c : Chal) (D : Long)
variable {p}
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | nonce _ | kit _ => Unit | commit .. => Vec 6 Fq | plus .. => Plus | seed | complete .. => Word
  | number .. => Long | verdict .. => Option (Vec 5 Fq)

variable (p) in
/-- All secrets beside the key, and the table of H₊. A name that was not drawn holds zeros. -/
structure Vault where
  nonces : Name → Pair := 0
  kits : Name → Kit := fun _ => ⟨0, 0, 0⟩
  /-- The noise (y_a, y'_a) of each maker, by name and attempt. -/
  noise : p.Req → Name → Fin p.T₂ → Pair := 0
  shifts : Seeds p × Listing p × ℕ → Option Plus := fun _ => none
/-- The true answers. -/
def Vault.answer (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if KeyTest key.2 then some key.pub else none, V)
  | .nonce a, V => (fun x => ((), { V with nonces := update V.nonces a x })) <$> Row.three.table
  | .kit κ, V => (fun k => ((), { V with kits := update V.kits κ k })) <$> Kit.law
  | .commit x a D split, V => do
    let y ← each p.T₂ fun t => if t ∈ D then pure 0 else split.noise a V.nonces t
    pure (image key.1.2 (∑ t, y t), { V with noise := update V.noise x (update (V.noise x) a y) })
  | .plus e l i, V => (fun r => (r.1, { V with shifts := r.2 })) <$> MoulinTables.lookUp V.shifts (e, l, i)
  | .seed, V | .complete .., V => (·, V) <$> unif Word
  | .number a κ c, V => pure (statistic key.2 (V.nonces a) c + (V.kits κ).mask, V)
  | .verdict x a κ c D, V =>
    pure (if (V.kits κ).Passes (index D) then some (modq (∑ t, V.noise x a t).1 + modq (scale c key.2.1)) else none, V)

end LargeFew
