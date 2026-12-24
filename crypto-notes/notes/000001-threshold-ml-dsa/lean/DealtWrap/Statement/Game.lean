import Gyre.Online.Statement
/-! # A game with two queries: Sign and Spoil

The dealt wrap and the dealt band reduce to games of one shape. Each query draws a new attempt.

* *Sign* takes a formatted message, computes the challenge as FIPS 204 does, and shows all that the attempt opens.
* *Spoil* takes no message. It shows the part of the view that comes before the challenge. The adversary then names a
  challenge, at once or after other queries, and gets the rest of the view at this challenge, once.

A spoiled attempt is kept as the function that gives the rest of its view at each challenge. The adversary never sees this
function, and reads it at one point at most. This file holds the host alone, for any types of views. -/
noncomputable section
namespace DealtWrap
open Classical Common
open Gyre.Online (Key Log)

/-- The types of a form. -/
structure Form where
  /-- What the adversary names with each query. -/
  Kind : Type
  /-- How the adversary names a challenge for a spoiled attempt. -/
  Named : Type
  /-- All that Sign shows. -/
  Shown : Type
  /-- What Spoil shows at once, and what it shows at the named challenge. -/
  Early : Type
  Late : Type

namespace Form
variable (F : Form)
/-- The queries. `name i c` names the challenge of the spoiled attempt `i`, counted from 0 among the spoiled ones. -/
inductive Ask | sign (k : F.Kind) (msg : Bytes) | spoil (k : F.Kind) | name (i : ℕ) (c : F.Named)
abbrev Ask.Reply {F : Form} : F.Ask → Type | .sign .. => F.Shown | .spoil _ => F.Early | .name .. => Option F.Late
/-- Sign and Spoil draw an attempt. -/
def Ask.draws {F : Form} : F.Ask → Bool | .name .. => false | _ => true
/-- The queries of the sort Sign. -/
def Ask.signs {F : Form} : F.Ask → Bool | .sign .. => true | _ => false
/-- Each message given to Sign with the signature that was made for it, and each spoiled attempt until it is read. -/
structure State where (log : Log) (held : List (Option (F.Named → F.Late)))
/-- The number of attempts so far. -/
def State.count {F : Form} (st : F.State) : ℕ := st.log.length + st.held.length
/-- How attempts are answered, from the number of earlier attempts and the kind. Sign also reads the message and `μ`, and gives
the signature of an accepted attempt beside what it shows. -/
structure Answers (Q : Type) (R : Q → Type) where
  sign : ℕ → F.Kind → Bytes → Bytes → Prog Q R (F.Shown × Option Sig)
  spoil : ℕ → F.Kind → Prog Q R (F.Early × (F.Named → F.Late))

/-- The host: calls of the oracles pass on by `up`, and attempts are answered by `ans`. -/
def host {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out)
    (pk : PK) (ans : F.Answers Q R) : (x : Q₀ ⊕ F.Ask) → F.State → Prog Q R (Two R₀ Ask.Reply x × F.State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.sign k msg), st => do
    let r ← ans.sign st.count k msg (← digest hash pk msg)
    pure (r.1, { st with log := (msg, r.2) :: st.log })
  | .inr (.spoil k), st => do
    let r ← ans.spoil st.count k
    pure (r.1, { st with held := st.held ++ [some r.2] })
  | .inr (.name i c), st => pure ((st.held[i]?.join).map (· c), { st with held := st.held.set i none })

variable (W : World)
/-- A forger gets the seed, the matrix and all of `t`. It calls the oracles and makes queries. -/
abbrev Forger := Key → Prog (W.Q ⊕ F.Ask) (Two W.R Ask.Reply) (Bytes × Sig)
/-- The forger makes at most `N` queries of the sorts Sign and Spoil together. -/
def Starts (B : F.Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.draws) N
/-- Runs a forger under the key `s`. It wins with a signature that the stock verifier accepts. In the ordinary game its message
never went to Sign. In the strong game no accepted Sign gave that message and signature. -/
def play (strong : Bool) (B : F.Forger W) (a : Rho × Mat) (s : Pair) (ans : F.Answers W.Q W.R) : W.Prog Prop := do
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (F.host (fun y => call y) W.hash pk ans) ⟨[], []⟩
  pure ((← accepts W.hash 55 pk m σ) ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)
/-- A forger of the stock signer with `L` passes and `t` given. It runs `B` once, passes its oracle calls on unread, and answers
its queries by `ans`, which gets the hash, the public key and the signing oracle. -/
def toStock (L : ℕ) (B : F.Forger W) (ans : (Bytes → LowerBounds.Exact.Asker W Out) → Key →
    (Bytes → LowerBounds.Exact.Asker W (Option Sig)) → F.Answers (W.Q ⊕ Bytes) (Two W.R fun _ => Option Sig)) :
    (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  Prod.fst <$> (B pk).serve (F.host (fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) hash (.of pk.1 pk.2)
    (ans hash pk fun m => call (R := Two W.R fun _ => Option Sig) (Sum.inr m))) ⟨[], []⟩
end Form
end DealtWrap
