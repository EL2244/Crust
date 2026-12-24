import Flurry.Model.BridgeList
import Flurry.Model.Pairing
import Flurry.Model.Verifier
import Flurry.Statement.Figures
/-! # A wrapper from the model's moves to the full game

Flurry.Model.Bridge has ideal pair keys and vouches. This file defines the moves of an attacker that also fixes the list, hands a party its column and asks for
other signatures. A wrapper, liftFull, turns this attacker into an adversary of Flurry.Statement.Setup, move by move. Two claims stand here: the signed strings
are apart (Apart), and the calls of the wrapper are counted (CountsFull). No game is played on these moves, so no claim carries the bound of the full game to
the model's steps.

- *The scene* is fixed before keys and ρ are seen: 2 ≤ T ≤ N ≤ 128, the last date, the cap U on opened offers (which no step enforces), and fewer than T corrupt
  places. Each honest party has one place.
- *The attacker* holds the corrupt parties, the network and every coordinator. The coordinator's steps hold no secret, so
  they are no moves: the attacker runs them or not, as it likes. Nothing is claimed here on liveness or blame.
- *The list.* The attacker names its hash and the keys of the corrupt places, after any hash calls, as in BridgeList. There
  is one list, so collisions of the list hash and a second list under one KEM key are left out, as in the Lean game. Game 3 of proofs/flurry.md covers a party
  on several lists.
- *Pair and Join* are steps of the full game. Both sides store G on the secret of the KEM, the list hash and both numbers, and the attacker may call G
  at such inputs. All honest parties run Pair when the list is fixed, which only shows their replies early. The game
  assumes duties that specs/flurry.md lays on the application. A party runs Pair once for a list, and at most one Join of
  a party ever passes for it. Stored keys, a stored waiting state and the KEM seed stay secret and safe from change. The
  KEM key decapsulates in Join alone, so the game has no other move for it.
- *The two schemes* are any programs on H that draw their own coins. The signer of FIPS 204 is none, since it reads 640 bytes in ExpandMask and H gives 256. No
  instance is stated for ML-DSA-65 or for ML-KEM. Under schemes that are not correct, or whose signer or Decaps often fails, the game
  may be empty. The own key, the coins of
  Encaps, the randomness of signatures and the draws of the plain steps are fresh here. In specs/flurry.md the coins of Pair
  are read off G (pair-coin, whose input holds the KEM's secret seed, while the term for IND-CCA assumes that seed
  serves Decaps alone), the draws of the plain steps are read off G, and a vouch is signed hedged. No claim states these steps for this game.
- *Left out:* ρ and A drawn uniform and independent here (the specification sets ρ = G(flurry/rho; domain) and A = ExpandA(ρ)),
  the gated form, adaptive corruption, copies of states, the byte forms of G and of signatures,
  two widths of nonces at one key id (Flurry.OneRow speaks of ideal pair keys), and tests that only refuse more (the form
  of the list's bytes, distinct identity and KEM keys, the dates of a key).
- *Names.* Full and Opponent are the moves and the attacker, and Site is a state for the parties, which no claim reads. Memo is the wrapper's
  state, and Orders counts moves as Setup.Moves does. Flurry.Model.BridgeCosts counts the signatures and decapsulations that the reductions ask for. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Finset Function
open Nilas (Committee formatted le)
variable {W : Scene} {w : ℕ} {α : Type}

/-! ## The lasting keys -/
/-- The identity signature and the KEM on bytes, as programs on H that draw their own coins. valid is the test of an
encapsulation key. -/
structure Lasting where
  (SK DK : Type) (idGen : P (Bytes × SK)) (sign : SK → Bytes → P (Option Bytes)) (verify : Bytes → Bytes → Bytes → P Bool)
  (kemGen : P (Bytes × DK)) (valid : Bytes → Prop) (encaps : Bytes → P (Bytes × Tag)) (decaps : DK → Bytes → P Tag)
variable (Λ : Lasting)
abbrev Lasting.I : SigScheme Bytes fun _ => Out :=
  ⟨Bytes, Λ.SK, Bytes, Λ.idGen, Λ.sign, fun pk m σ => (· = true) <$> Λ.verify pk m σ⟩
abbrev Lasting.K : Kem Bytes (fun _ => Out) PairKey := ⟨Bytes, Λ.DK, Bytes, Λ.kemGen, Λ.encaps, Λ.decaps⟩
instance : Inhabited Λ.I.Sig := ⟨[]⟩
/-- The model's calls: Encaps answers on a valid key alone, and Decaps on a ciphertext of 1,568 bytes alone. -/
def Lasting.encapsulate (ek : Bytes) (_ : Tag) : Code (Option (Bytes × Tag)) :=
  if Λ.valid ek then some <$> (Λ.encaps ek).via hashH else pure none
def Lasting.decapsulate (dk : Λ.DK) (c : Bytes) : Code (Option Tag) :=
  if c.length = 1568 then some <$> (Λ.decaps dk c).via hashH else pure none
def Lasting.signer (sk : Λ.SK) (m : Bytes) (_ : Tag) : Code (Option Bytes) := (Λ.sign sk m).via hashH
def Lasting.checker (pk m σ : Bytes) : Code Bool := (Λ.verify pk m σ).via hashH
/-- The strings that a party signs for a list with the hash h, apart from the claim of a place: the statement of a head under the context of vouches, and the
hash, both numbers and a ciphertext under pairContext. -/
def strings (W : Scene) : Setup.Strings W.G Λ.K where
  vouch h r := formatted vouchContext (h ++ setBytes (listed r.D) ++ List.ofFn r.kid ++ r.pk ++ r.terms)
  pair h x := formatted pairContext (h ++ le 1 (num x.1) ++ le 1 (num x.2.1) ++ x.2.2)

/-! ## The moves, a state for the parties and the attacker's output -/
/-- A list: its hash, and the identity key and the KEM key at each place. -/
structure Listing (W : Scene) where (h : Dig) (vk ek : Seat W → Bytes)
def Listing.group (l : Listing W) (a : Rho × Mat) : Group := ⟨{ W.L with keys := .ofFn l.vk }, l.h, a⟩
/-- The attacker sends a request of Bridge, fixes the list, hands a party its decoded column (none if it is malformed), or
asks an honest party to sign a string that is neither a vouch nor a message on a ciphertext of this list, such as the specification's claim of a place. -/
inductive Full (W : Scene)
  | core (x : Move W) | list (h : Dig) (vk ek : Seat W → Bytes)
  | join (i : Seat W) (column : Option (List (Bytes × Bytes))) | other (i : Seat W) (m : Bytes)
abbrev Full.Value : Full W → Type
  | core x => x.Value | list .. => Seat W → Option (Except Abort (List (Bytes × Bytes)))
  | join .. => Except Abort Unit | other .. => Option Bytes
abbrev Full.Reply (x : Full W) : Type := Option x.Value
/-- A mark on requests, with the value b on the moves of the set-up. -/
def Full.mark (o : Move W → Bool) (b : Bool) : Full W → Bool | core x => o x | _ => b
/-- A request may be sent if its party has joined. No request names pair keys, since Join alone gives them. -/
def Move.Open (joined : Finset (Seat W)) : Move W → Prop
  | .g _ | .h _ => True | .name .. => False
  | .offer i | .open i .. | .finish i .. | .enter i .. | .give i .. | .take i .. | .commit i _ | .reveal i .. | .answer i .. =>
    i ∈ joined
/-- A decoder gives ciphertexts of 1,568 bytes. It also fixes the length of signatures, which is left free here. -/
def decoded (column : Option (List (Bytes × Bytes))) : Option (List (Bytes × Bytes)) :=
  column.filter fun es => ∀ e ∈ es, e.1.length = 1568
/-- The list, the state of each party that waits for its column, the parties that joined, the other strings that honest
parties signed, and the table of values, whose named keys are the keys that Join gave. -/
structure Site (W : Scene) where
  (list : Option (Listing W)) (waiting : Seat W → Option Model.Pairing) (joined : Finset (Seat W)) (others : List Bytes)
  (table : Table W)
def Site.empty : Site W := ⟨none, fun _ => none, ∅, [], .empty⟩
section Play
variable (a : Rho × Mat) (id : Seat W → Bytes × Λ.SK) (kem : Seat W → Bytes × Λ.DK) (own : Seat W → Tag)
end Play
/-- The attacker's output: a head with signatures under its key, and the rest of a certificate as the decoder gives it. -/
structure Shown (w : ℕ) where (c : Claimed w) (rest : Option (List ℕ × List Bytes))
/-- The attacker starts from ρ, A and the public keys, of which those at corrupt places play no part. -/
abbrev Opponent (W : Scene) (w : ℕ) :=
  (Rho × Mat) × (Seat W → Bytes) × (Seat W → Bytes) → Prog (Full W) Full.Reply (Shown w)

/-! ## The wrapper -/
abbrev Upper (W : Scene) := Setup.Move W.G Λ.I Λ.K
/-- The hash of the list, the parties that wait for a column, those that joined, and the notes of sim. -/
structure Memo (W : Scene) where (h : Option Dig) (waiting joined : Finset (Seat W)) (notes : Notes)
/-- The calls of sim as moves of the full game. -/
def upMove : (x : Call W.G ⊕ ℕ) → Prog (Upper Λ W) Setup.Move.Reply (Up W x)
  | .inl x => call (Setup.Move.core x) | .inr κ => call (Setup.Move.vouch κ)
/-- The entries that party i made for the parties above it, if each signature was made. -/
def rowOut (i : Seat W) (out : Seat W → Option (Bytes × Option Bytes)) : Option (List (Bytes × Bytes)) :=
  ((List.ofFn out).drop (num i)).mapM fun e => e.bind fun e => e.2.map (e.1, ·)
/-- The wrapper's answer to each move. It makes the tests that read public values alone and sends the moves of the full
game. It holds no secret. -/
def relay (ek₀ : Seat W → Bytes) : (x : Full W) → Act (Memo W) (Setup.Move.Reply (G := W.G) (I := Λ.I) (K := Λ.K)) x.Value
  | .core x => do
    let s ← get
    let some lh := s.h | do need (← up ((earlyCall x).via fun y => call (Setup.Move.core y)))
    test (x.Open s.joined)
    let r ← up (((sim lh x).run s.notes).via (upMove Λ)); set { s with notes := r.2 }; need r.1
  | .list h vk ek => do
    test (∀ i, Λ.valid (if i ∈ W.C then ek i else ek₀ i))
    let out ← need (← up (call (Setup.Move.list (.ofFn h) vk ek)))
    modify fun s => { s with h := some h, waiting := {i | i ∉ W.C ∧ (rowOut i (out i)).isSome} }
    pure fun i => if i ∈ W.C then none else some ((rowOut i (out i)).elim (.error .identity) .ok)
  | .join i column => do
    test (i ∈ (← get).waiting)
    let some es := (decoded column).filter (·.length = i.val) | pure (.error .malformed)
    let some _ ← up (call (Setup.Move.join i fun j => es.getD j.val ([], []))) | pure (.error .pairing)
    modify fun s => { s with waiting := s.waiting.erase i, joined := insert i s.joined }; pure (.ok ())
  | .other i m => do need (← up (call (Setup.Move.other i m)))
/-- The output for the full game: the makers that vouch, each with the vouch at its place. -/
def handOver (o : Shown w) : Setup.Output W.G Λ.I w :=
  let (who, σs) := o.rest.getD ([], [])
  ⟨⟨toVouch W o.c.head, o.c.pk, o.c.msg, o.c.m, o.c.few, o.c.sig⟩, seats W who, fun j => σs.getD (who.idxOf (num j)) []⟩
/-- **The reduction.** It runs the attacker once under the wrapper, and hands in its output. -/
def liftFull (𝒪 : Opponent W w) : Setup.Adversary W.G Λ.I Λ.K w := fun i => do
  let (o, _) ← (𝒪 i).serve (fun x => (relay Λ i.2.2 x).run) ⟨none, ∅, ∅, ⟨0, fun _ => none⟩⟩
  pure (handOver Λ o)

/-! ## The claims -/
/-- At most qS moves that are no hash calls, of which at most qD draw and at most v ask for a Reveal. -/
def Orders (𝒪 : Opponent W w) (qS qD v : ℕ) : Prop := ∀ i, (𝒪 i).Calls (Full.mark (!·.isHash) true) qS ∧
  (𝒪 i).Calls (Full.mark Move.isDraw false) qD ∧ (𝒪 i).Calls (Full.mark Move.isReveal false) v
/-- The model's strings are apart, as the full game asks. -/
def Apart (W : Scene) : Prop := ∀ Λ, (strings Λ W).Apart
/-- The wrapper sends at most N + 1 moves for a move, makes no hash call of its own, and the rules pass through it. -/
def CountsFull (W : Scene) : Prop := ∀ (Λ : Lasting) w (𝒪 : Opponent W w),
  (∀ qS qD v, Orders 𝒪 qS qD v → Setup.Moves (liftFull Λ 𝒪) ((W.L.n + 1) * qS) qD v) ∧
  (∀ i q, (𝒪 i).Calls (Full.mark Move.isHash false) q → (liftFull Λ 𝒪 i).Calls Setup.Move.isHash q) ∧
  ∀ r : Rules, r.Bounds (Full.mark Move.isHash false) 𝒪 → (r.under id 0).Bounds Setup.Move.isHash (liftFull Λ 𝒪)
end Flurry.Model.Bridge
