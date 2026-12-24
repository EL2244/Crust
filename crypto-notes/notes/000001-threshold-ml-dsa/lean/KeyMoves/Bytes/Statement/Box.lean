import KeyMoves.Statement.Claims
import GyreHelped.Links.Statement.Kem

/-! # Moves of a key on bytes: strings, oracles, the KEM and signatures

The same protocol as in `KeyMoves.Statement`, on strings. The types are those of the table game, read in another way. A string is a number. A key is
`Key.own s` for the string `s`, a name is a digest, a line shows the strings of two public keys, and a ciphertext is `⟨0, own c⟩`. Where the table game has the
symbol of a key for its hash, here stands the digest. All hashes and the function `F` are random oracles with classical calls, on inputs whose bytes have one
reading. Numbers have no length, so no length of a string is tested. All keys, digests, tags and nonces have one size. The number `key` in a task, a sheet or
genesis still stands for `ρ` and `t`. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask)

/-- The sorts of the table game, with numbers for names. -/
abbrev On (T : Sorts) : Sorts := { T with Name := ℕ, eqName := inferInstance }
/-- A KEM such as ML-KEM-1024, with its coins, and a signature scheme such as ML-DSA-87, on fixed functions. -/
structure Suite where
  (DK Coins SK : Type) [fin : Fintype Coins] [has : Nonempty Coins]
  keygen : PMF (ℕ × DK)
  enc : ℕ → Coins → ℕ × GyreHelped.Links.Key
  dec : DK → ℕ → GyreHelped.Links.Key
  /-- Coins and secrets as strings. -/
  (coinsBits : Coins ↪ ℕ) (secretBits : GyreHelped.Links.Key ↪ ℕ)
  linkgen : PMF (ℕ × SK)
  sign : SK → Common.Bytes → PMF ℕ
  verify : ℕ → Common.Bytes → ℕ → Bool
  /-- A digest as a message. -/
  message : ℕ ↪ Common.Bytes
attribute [instance] Suite.fin Suite.has
def Suite.capsule (S : Suite) : Channels.Capsule GyreHelped.Links.Key := ⟨ℕ, S.DK, ℕ, S.keygen, fun e => (unif S.Coins).map (S.enc e), S.dec⟩
def Suite.scheme (S : Suite) : SigScheme Empty Nil :=
  ⟨ℕ, S.SK, ℕ, sample S.linkgen, fun k m => some <$> sample (S.sign k m), fun k m s => pure (S.verify k m s = true)⟩

variable (T : Sorts)
/-- What is fixed before the game: `n` honest places with their settings, a cap on the count of nonces at each, the bits of a string, and the rules of the table game. -/
structure Frame where
  (n cap bits : ℕ)
  suite : Suite
  rings : T.Prof → Rings (On T)
  large : T.Prof → Bool
  layout : T.Prof → Com (On T) → Kind → Finset ℕ → Layout
  home : Place → Setting (On T) × ℕ
/-- The calls of random oracles that give a string. All but `own` are open to the adversary. -/
inductive Ora
  | hash (w : Word (On T))
  /-- The hashes of a half (`false`) or a tag key (`true`), of a seed, of a cell under a salt, and the marks and prints of a set-up. -/
  | key (tagKey : Bool) (k : ℕ) (nc : Nonce) (i j : Role) | seed (k : ℕ) (nc : Nonce) (i : Role) | cell (salt : ℕ) (c : Cell (On T))
  | mark (rid : ℕ) (W : Finset ℕ) (k : ℕ) | print (rid : ℕ) (j l : ℕ) (k : ℕ)
  /-- `F` as a source of keys, of tags and of a stream of keys. -/
  | prf (k d : ℕ) | mac (k d : ℕ) | pad (k i : ℕ)
  /-- Fresh bytes of a place: nonce, seed and salt key. -/
  | own (use : Fin 3) (p : Place) (n : ℕ)
variable {T} (F : Frame T)
/-- An encapsulation toward an honest place: sender, count, whether the list is the sender's own, and receiver. -/
abbrev Frame.Slot := Fin F.n × Fin F.cap × Bool × Fin F.n
/-- The public keys of the honest places. -/
structure Public where (ek vk : Place → ℕ)
/-- The calls of honest code: the table of values, strings, coins of its own encapsulations, the KEM between honest places, and signatures. -/
inductive Call
  | val (z : Pos (On T)) | str (o : Ora T) | coins (p : Place) (K : Com (On T)) (j n : ℕ) | kem (a : Ask F.suite.capsule (Fin F.n) F.Slot)
  | opens (x : F.Slot) | sign (p : Place) (d : ℕ) | check (vk d σ : ℕ)
@[reducible] def Call.Ans {F : Frame T} : Call F → Type
  | .val _ => Val (On T) | .str _ => Fin (2 ^ F.bits) | .coins .. => F.suite.Coins | .kem a => a.Reply | .opens _ => Option F.suite.Coins
  | .sign .. => ℕ | .check .. => Bool
abbrev Code := OptionT (Prog (Call F) Call.Ans)
/-- A step shows values and strings, and gives a new state. -/
abbrev Step := Code F (List (Val (On T)) × List ℕ × State (On T))

variable {F} (P : Public)
def ask (c : Call F) : Code F c.Ans := OptionT.lift (call c)
def need {X : Type} (x : Option X) : Code F X := OptionT.mk (pure x)
def str (o : Ora T) : Code F ℕ := (·.val) <$> ask (.str o)
def hash (w : Word (On T)) : Code F ℕ := str (.hash w)
/-- The string of a key. -/
def bits : Key (On T) → ℕ | .own s => s | _ => 0
def prf (k : Key (On T)) (w : Word (On T)) : Code F (Key (On T)) := do .own <$> str (.prf (bits k) (← hash w))
def xor (a b : Key (On T)) : Key (On T) := .own (bits a ^^^ bits b)
def value (k : Key (On T)) (w : Word (On T)) : Code F (Val (On T)) := do ask (.val (some (.own (bits k)), ← hash w))
def mac (k : Key (On T)) (w : Word (On T)) : Code F ℕ := do str (.mac (bits k) (← hash w))
/-- Keys under a stream, in both directions. -/
def cover (stream : Key (On T)) (ks : List (Key (On T))) : Code F (List (Key (On T))) :=
  ks.zipIdx.mapM fun y => (xor y.1 <| .own ·) <$> str (.pad (bits stream) y.2)
def all {X : Type} (l : List X) (c : X → Code F Bool) : Code F Unit := l.forM fun x => do guard ((← c x) = true)
/-- With each message the adversary hands in signatures and tags, each under the digest of what it covers. -/
abbrev Proofs := ℕ → ℕ
def signed (ev : Proofs) (K : Com (On T)) (j : ℕ) (w : Word (On T)) : Code F Bool := do
  let x ← need (K.line j); let d ← hash w; ask (.check x.2 d (ev d))
def tagged (ev : Proofs) (k : Key (On T)) (w : Word (On T)) : Code F Bool := do pure (ev (← hash w) = (← mac k w))
def sign (p : Place) (w : Word (On T)) : Code F ℕ := do ask (.sign p (← hash w))

/-- The honest place whose two keys a line shows. -/
def owner (F : Frame T) (K : Com (On T)) (j : ℕ) : Option (Fin F.n) := (List.finRange F.n).find? fun p => K.line j = some (P.ek p, P.vk p)
/-- `C_K`, and premise (B). -/
def bad (F : Frame T) (K : Com (On T)) : Finset ℕ := K.all.filter fun j => (K.line j).isSome ∧ owner P F K j = none
/-- The rules of the table game. The map to names is 0, since the acts that fall to the table game do not read it. -/
def Frame.design (F : Frame T) : Design (On T) := ⟨fun _ => 0, F.rings, F.large, F.layout, fun p => F.n ≤ p, F.home⟩
abbrev Admissible (F : Frame T) (K : Com (On T)) : Prop := K.Ok F.design ∧ #(bad P F K) ≤ K.f
/-- The encapsulation number `n` of `p` toward line `j` of `K`, where `own` is the list of `p`. The service for the KEM serves those toward the line of an honest
place. -/
def slot (F : Frame T) (p : Place) (own K : Com (On T)) (j n : ℕ) : Option F.Slot :=
  if h : p < F.n ∧ n < F.cap then (owner P F K j).map fun q => (⟨p, h.1⟩, ⟨n, h.2⟩, K = own, q) else none
def encaps (p : Place) (own K : Com (On T)) (j n : ℕ) : Code F (Ct (On T) × Key (On T)) := do
  guard (n < F.cap)
  let y ← match slot P F p own K j n with
    | some x => ask (.kem (.link x))
    | none => F.suite.enc ((K.line j).getD (0, 0)).1 <$> ask (.coins p K j n)
  pure (⟨0, .own y.1⟩, .own (F.suite.secretBits y.2))
def decaps (p : Place) (c : Ct (On T)) : Code F (Key (On T)) :=
  if h : p < F.n then (fun s => .own (F.suite.secretBits s)) <$> ask (.kem (.open ⟨p, h⟩ (bits c.secret))) else failure
/-- The coins of this encapsulation. -/
def coins (p : Place) (own K : Com (On T)) (j n : ℕ) : Code F (Option F.suite.Coins) := match slot P F p own K j n with
  | some x => ask (.opens x)
  | none => some <$> ask (.coins p K j n)

end KeyMoves.Bytes
