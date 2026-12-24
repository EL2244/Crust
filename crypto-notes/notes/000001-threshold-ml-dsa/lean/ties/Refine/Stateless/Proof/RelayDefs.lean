import Refine.Stateless.Statement.Game
import Refine.Stateless.Proof.Sem
/-!
# The terms of the relay's steps 6 to 9

The true values, the model's host of the book, and the setting of an honest evaluator in a session that passed. -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf)
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

variable (a : Rho × Mat) (s : Pair) (J : Party) (n : Named) (Z : Seals) (key : Party → KeyPiece) (F : Pieces)
  (κ : Party → Party → TagKey)

/-- The key, the pieces and the tag keys of the game, from what the adversary named. -/
structure Truth : Prop where
  keyNamed : ∀ j, j ≠ J → key j = n.key j
  keySum : ∑ j, key j = (modq s.1, modq s.2)
  piecesNamed : ∀ l ν j, j ≠ J → (F l ν).1 j = (n.pieces l ν).1 j ∧ ∀ i, (F l ν).2 i j = (n.pieces l ν).2 i j
  tagsNamed : ∀ P W, P ≠ J → κ P W = n.tagKey P W

/-- The true values, on each μ. -/
abbrev truthAt (mu : Bytes) : Values := trueValues H a.2 s key F κ mu
/-- The item tags that J holds for proving to W. -/
def heldAt (mu : Bytes) (W : Party) (i : Item) : Poly → Tag :=
  itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
/-- The model's parties on the true values, as a host of the book. -/
abbrev bookHost : (x : Ask) → Book → world.Prog (x.Reply × Book) :=
  pureHost fun x b => respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (truthAt a s key F κ) (heldAt a J F κ) x b
/-- A run of a move of the relay, from the notes N and the book b. -/
abbrev semB {α : Type} (prog : Run α) (N : Notes) (b : Book) : world.Prog ((Except (Option Abort) α × Notes) × Book) :=
  sem (bookHost a s J key F κ) prog N b

/-- The setting of the honest evaluator e in the session p, on the true g and w₁, with the dealer's tags and errors. -/
def settingAt (p : Passed) (e : Party) : Setting :=
  let mu := muAt a (image a.2 s) p.s
  let l := label mu
  let o := p.s.model.other e
  ⟨a, image a.2 s, key, p.s.msg, p.s.listed, e, o, fun ν j => (F l ν).1 j, fun i j => (F l i.1).2 i.2 j,
    (truthAt a s key F κ mu).g, (truthAt a s key F κ mu).w1, κ o e, keyTags (κ e o) (key o),
    fun i r => itemTags (κ e o) l i (itemPart a.2 ((F l i.1).1 o) ((F l i.1).2 i.2 o)) r +
      if p.s.model.D = J then p.err e (maskAt i r) r else 0⟩
/-- A session p that passed in the book, with the true w₁ and, in the notes, the true g of its nonces. -/
structure Good (p : Passed) (N : Notes) (b : Book) : Prop where
  valid : p.s.Valid ∧ p.s.attempts = true
  passed : p.s.model ∈ b.passed
  w1 : ∀ i ∈ p.s.listed, p.w1 i = (truthAt a s key F κ (muAt a (image a.2 s) p.s)).w1 i
  g : ∀ i ∈ p.s.listed, N.g (muAt a (image a.2 s) p.s, i.1) = (truthAt a s key F κ (muAt a (image a.2 s) p.s)).g i.1
/-- The fact of the model that a fact of the crate names. -/
def _root_.Refine.Stateless.Told.fact : Told → Fact
  | .rounding ν _ => .rounded (.ofNat _ ν)
  | .low ν a => .failedAttempt (.ofNat _ ν, .ofNat _ a)
  | .high ν => .failedNonce (.ofNat _ ν)
/-- The notes after reports of e on the facts fs. -/
def Notes.told (N : Notes) (mu : Bytes) (e : Party) (fs : List Told) : Notes :=
  { N with made := fs.map (e.val, mu, ·) ++ N.made }
/-- The book b' keeps the sessions, the approved messages and the cookies of b, and holds the cookies of e on the facts fs. -/
def Gains (b b' : Book) (e : Party) (l : Dig) (fs : List Told) : Prop :=
  b'.passed = b.passed ∧ b'.approved = b.approved ∧ b.cookies ⊆ b'.cookies ∧ ∀ f ∈ fs, (e, l, f.fact) ∈ b'.cookies

/-- The message of step 6 that the honest E₁ hears: the corrupt sender's, or the honest E₂'s. -/
def heard (p : Passed) (m6 : Bytes) : Bytes := if p.s.model.E₂ = J then m6 else (settingAt a s J key F κ p p.s.model.E₂).step6
/-- The message of step 7 that the honest E₂ hears, or none if the honest E₁ stops. -/
def heard7 (p : Passed) (m7 : Bytes) : Option Bytes := if p.s.model.E₁ = J then some m7 else
  match (settingAt a s J key F κ p p.s.model.E₁).step7 (heard a s J key F κ p []) with
  | .ok y => some y.1
  | .error _ => none


end Refine.Stateless.Code
