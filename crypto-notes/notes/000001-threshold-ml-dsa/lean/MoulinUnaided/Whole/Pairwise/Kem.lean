import Common.Hops.Proof.Eval
import Common.Hops.Statement.ExpandA
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Shared.Gauss.Text
import MoulinUnaided.Whole.Pairwise.Layer
/-! # The encapsulation scheme on the game's random oracles: the layer of pairwise keys

This module takes the encapsulation scheme as any code that draws no randomness and calls only the points that ML-KEM
reads. These points are the inputs of PRF, of J and of XOF. The derivation of pairwise keys runs with that code. The
game has two ideal oracles. The first is the hash H at each byte sequence. The second is SHAKE128 at the inputs of
ExpandA. The game draws each answer uniformly and lazily. Other hashes stay fixed functions inside the code. Beyond
the protocol, the adversary calls these points directly. The claims are stated as propositions in `KemHosts.lean` and are not proved
here. They state that the game with real keys is bounded by the following terms: failure, collisions, chosen
ciphertexts, the PRF, a term nb / 2^256, and the game in which the layer runs the scheme by calls of the oracles
below. This bound holds for each net that is lawful once all streams are fixed. The claims also count the oracle calls
of the layer. -/
open _root_.Common Common.ExpandA Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset
open _root_.Common (ofCoins Two laws lazy NoDraw)
open _root_.Common (Layer Game onBelow)
variable {G : Setup} {α β ι I Q Q₀ Q' : Type} {R : Q → Type}

/-- A query to an oracle of the game: H at a string, or SHAKE128 at an input of ExpandA. -/
abbrev Hash := Bytes ⊕ ExpandA.Spot
/-- The answer to a query. H returns an output, and SHAKE128 returns a stream. -/
abbrev Ans : Hash → Type := Two (fun _ => Out) fun _ => ExpandA.Stream
/-- The distribution of the oracle answers. Each answer is uniform. -/
def law : (z : Hash) → PMF (Ans z) := laws (fun _ => unif _) fun _ => unif _
/-- The points that ML-KEM reads: the 33-byte inputs of PRF, the 1600-byte inputs of J, and the inputs of XOF in ExpandA. -/
abbrev Site := (Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600) ⊕ ExpandA.Spot
/-- The answer at a point of ML-KEM. An input of PRF or J gets an output of H, and an input of XOF gets a stream of
SHAKE128. -/
abbrev Val : Site → Type := Two (fun _ => Out) fun _ => ExpandA.Stream
/-- Code that calls only the points that ML-KEM reads. -/
abbrev Code := Prog Site Val
/-- Makes a call at a point of ML-KEM through `h`. An input of PRF or J becomes a call of H at its bytes, and an input of
XOF becomes a call of SHAKE128. -/
def read (h : (z : Hash) → Prog Q R (Ans z)) : (s : Site) → Prog Q R (Val s)
  | .inl x => h (.inl (x.elim List.ofFn List.ofFn)) | .inr p => h (.inr p)
/-- Runs the code `p` and answers each of its calls through `h`. -/
def run (h : (z : Hash) → Prog Q R (Ans z)) (p : Code β) : Prog Q R β := p.via (read h)
/-- A key-encapsulation scheme given as code on the oracle points. It has key generation from a seed, encapsulation under
a public key with a seed, decapsulation under a secret key, and the input checks `key` and `ct`. -/
structure Kem where
  (gen : Wide → Code (Bytes × Bytes)) (enc : Bytes → Block → Code (Bytes × Block)) (dec : Bytes → Bytes → Code Block)
  (key ct : Bytes → Prop)
variable (K : Kem)
/-- The property `P` holds for the code of key generation, encapsulation and decapsulation at all inputs. -/
def Kem.Each (P : ∀ {β : Type}, Code β → Prop) : Prop := (∀ w, P (K.gen w)) ∧ (∀ y m, P (K.enc y m)) ∧ ∀ y c, P (K.dec y c)
/-- The code of the scheme draws no randomness. -/
def Kem.Plain : Prop := K.Each NoDraw
/-- Each run of key generation, encapsulation or decapsulation makes at most `c` calls. -/
def Kem.Costs (c : ℕ) : Prop := K.Each fun p => Law.Calls (fun _ => true) p c
/-- Encapsulation under an empty key returns an empty ciphertext and the key 0 without a call. Decapsulation of an empty
ciphertext makes no call. -/
def Kem.Blank : Prop := (∀ m, K.enc [] m = pure ([], 0)) ∧ ∀ y, Law.Calls (fun _ => true) (K.dec y []) 0

/-- The chance that the program `p` returns true when the game answers its oracle calls lazily by the distribution of the
oracles. -/
def chance (p : Prog Hash Ans Bool) : ℝ := (lazy law p (fun _ => none) true).toReal
/-- The chance that a ciphertext decapsulates to a key other than the encapsulated key. It is taken over the seeds and
both oracles. -/
def Kem.fail : ℝ := chance do
  let w ← sample (unif (Wide × Block))
  run call do
    let k ← K.gen w.1; let c ← K.enc k.1 w.2; let y ← K.dec k.2 c.1
    pure (decide (y ≠ c.2))
/-- The chance that two encapsulations under one generated key, with independent seeds, give equal ciphertexts. It is
taken over the seeds and both oracles. -/
def Kem.clash : ℝ := chance do
  let w ← sample (unif (Wide × Block × Block))
  run call do
    let k ← K.gen w.1; let c ← K.enc k.1 w.2.1; let c' ← K.enc k.1 w.2.2
    pure (decide (c.1 = c'.1))
/-- A query in the chosen-ciphertext game: a ciphertext to decapsulate, or a call of an oracle. -/
abbrev Asked : Bytes ⊕ Hash → Type := Two (fun _ => Option Block) Ans
/-- The game under chosen ciphertexts. The adversary gets the public key, a challenge ciphertext and a key that is real
when `real` holds and uniform otherwise. The game decapsulates each other ciphertext without a cap, returns nothing
for the challenge, and answers calls of both oracles. -/
def Kem.game (real : Bool) : Game (Bytes × Bytes × Block) Asked Bool := .on law
  (do let w ← sample (unif (Wide × Block × Block))
      run call do
        let k ← K.gen w.1; let c ← K.enc k.1 w.2.1
        pure ((k.1, c.1, if real then c.2 else w.2.2), k.2, c.1))
  (fun | .inl y, s => (·, s) <$> if y = s.2 then pure none else some <$> run call (K.dec s.1 y)
       | .inr z, s => (·, s) <$> call z)
  fun b _ => pure b
/-- The advantage of the distinguisher `D` between the real and the uniform version of the chosen-ciphertext game. -/
def Kem.cca (D : Bytes × Bytes × Block → Prog _ Asked Bool) : ℝ := |(K.game true).chance D - (K.game false).chance D|

/-- Runs `p` at each index of a finite type in turn and returns the results as a function. -/
def all [Fintype ι] (p : ι → Prog Q R β) : Prog Q R (ι → β) :=
  (· ∘ Fintype.equivFin ι) <$> each _ (p ∘ (Fintype.equivFin ι).symm)
/-- A scheme of fixed functions that keeps the checks `key` and `ct` of `K`. It replaces key generation, encapsulation and
decapsulation by constant outputs. -/
def Kem.checks : Pairwise.Kem := ⟨fun _ => ([], []), fun _ _ => ([], 0), fun _ _ => 0, K.key, K.ct⟩
/-- The corrupt parties for which the message `e` names a nonempty public key. -/
abbrev listed (e : Given G) : Finset (Party G) := {i ∈ G.C | e.pk i ≠ []}

/-- Marks calls. A call of the left part is marked when o marks it. Each call of the right part is marked. In use, the
right part holds the calls at the points of the encapsulation scheme. -/
abbrev marks {Z : Type} (o : Q → Bool) : Q ⊕ Z → Bool := Sum.elim o fun _ => true
end MoulinUnaided.Whole.Pairwise.KemCode
