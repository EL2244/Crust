import Sylvanite.Spec.Final.Model
import Sylvanite.Spec.Math.Tokens.Machine
/-!
The MAC on the client's stored key, and the game in which the adversary owns the store.
-/
open ENNReal
namespace Sylvanite.Tok
open Final.Model Client
variable {Q : Type} {R : Q → Type} {M : Final.Model Q R} {α : Type}

/-! ### Unforgeability of the MAC -/

inductive MacQ
  | seal (m : Bytes)
  | check (m tag : Bytes)

abbrev MacQ.Ans : MacQ → Type
  | .seal _ => Bytes
  | .check .. => Bool

def MacQ.wCheck : MacQ → ℕ | .check .. => 1 | _ => 0

/-- The messages sealed, and whether a tag on another message was accepted. -/
structure Sealed where
  msgs : List Bytes := []
  forged : Bool := false

/-- The holder of the key `k`. `mac` may be a fixed function or ask the hash oracle. -/
def holder (mac : Bytes → Bytes → Comp Q R Bytes) (k : Bytes) : ∀ q : MacQ, Sealed → Comp Q R (q.Ans × Sealed)
  | .seal m, s => (·, { s with msgs := m :: s.msgs }) <$> mac k m
  | .check m tag, s => (fun t => (decide (t = tag), { s with forged := s.forged || (t = tag && m ∉ s.msgs) })) <$> mac k m

/-- The output of `A` against a uniform key of 32 bytes, and the holder's record. -/
noncomputable def withMac (mac : Bytes → Bytes → Comp Q R Bytes) (A : M.Adv MacQ MacQ.Ans α) : PMF (α × Sealed) :=
  (PMF.uniformOfFintype (Fin 32 → Byte)).bind fun k => M.run (serve (holder mac (List.ofFn k)) A {})

noncomputable def macAdv (mac : Bytes → Bytes → Comp Q R Bytes) (A : M.Adv MacQ MacQ.Ans α) : ℝ≥0∞ :=
  Pr (withMac mac A) fun o => o.2.forged = true

/-! ### Stored records -/

/-- What the game looks at in an action. `blind` lists the key ids in the inputs. -/
inductive Asked
  | seal (t : Bytes) | check (t tag : Bytes) | validate (k : Bytes) | load (k : Bytes)
  | blind (ids : List Bytes) | other

/-- What it looks at in a move. -/
inductive Said
  | bytes | flag (b : Bool) | other

/-- Client objects numbered by `ℕ`. `act i l` is the last action of object `i` after the moves `l`, newest
first. -/
structure Objects where
  (Mv Act : Type)
  act : ℕ → List Mv → Act
  asked : Act → Asked
  said : Mv → Said
  bytes : Bytes → Mv
  flag : Bool → Mv

namespace Objects
variable (O : Objects)

abbrev Log := List (ℕ × O.Mv)

def moves (l : O.Log) (i : ℕ) : List O.Mv := (l.filter (·.1 = i)).map Prod.snd
def last (l : O.Log) (i : ℕ) : O.Act := O.act i (O.moves l i)
def asks (l : O.Log) (i : ℕ) : Asked := O.asked (O.last l i)

variable {L : Lib} (c : ℕ → Config L)

/-- The adversary makes any move on any object and sees the action that follows; so it plays the store, the
network, the clock and the OPRF. Objects configured as `sealed` share the secret key: with `none` its holder answers
their Seal or Check, and only the holder can give these a value. For other objects the adversary does. -/
def play : (q : ℕ × Option O.Mv) → O.Log → M.Adv MacQ MacQ.Ans (O.Act × O.Log) := fun (i, mv) l =>
  let go (mv : O.Mv) : O.Act × O.Log := (O.last ((i, mv) :: l) i, (i, mv) :: l)
  match (c i).sealed, O.asks l i, mv with
  | true, .seal t, none => (fun tag => go (O.bytes tag)) <$> call (RG := MacQ.Ans) (.seal t)
  | true, .check t tag, none => (fun b => go (O.flag b)) <$> call (RG := MacQ.Ans) (.check t tag)
  | _, _, none => pure (O.last l i, l)
  | s, a, some mv =>
    match s, a, O.said mv with
    | true, .seal _, .bytes | true, .seal _, .flag _ | true, .check .., .bytes | true, .check .., .flag _ =>
      pure (O.last l i, l)
    | _, _, _ => pure (go mv)

/-- Some object was told that a public key is valid for the token key `k` (which determines the type). -/
def Validated (l : O.Log) (k : Bytes) : Prop :=
  ∃ j mv r, (j, mv) :: r <:+ l ∧ O.asks r j = .validate k ∧ (O.said mv = .bytes ∨ O.said mv = .flag true)

/-- At some point an object loads, or blinds under, a token key that nobody had validated. That a short form belongs
to its token key is checked by the OPRF's loader and is part of `Scheme.keyAdv`. -/
def Broken (L : Lib) (l : O.Log) : Prop :=
  ∃ r i, r <:+ l ∧ ((∃ k, O.asks r i = .load k ∧ ¬ O.Validated r k) ∨
    ∃ ids, O.asks r i = .blind ids ∧ ¬ ∃ k, O.Validated r k ∧ ∀ x ∈ ids, x = L.sha k)

abbrev Adv (M : Final.Model Q R) := M.Adv (ℕ × Option O.Mv) fun _ => O.Act

/-- The objects with their adversary, as an adversary against the MAC. -/
def forger (A : O.Adv M α) : M.Adv MacQ MacQ.Ans (α × O.Log) := wrap (O.play c) A []

noncomputable def recordsAdv (mac : Bytes → Bytes → Comp Q R Bytes) (A : O.Adv M α) : ℝ≥0∞ :=
  Pr (withMac mac (O.forger c A)) fun o => O.Broken L o.1.2

end Objects
end Sylvanite.Tok
