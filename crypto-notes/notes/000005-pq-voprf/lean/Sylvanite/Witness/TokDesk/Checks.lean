import Sylvanite.Witness.TokDesk.Play
/-! Tests on fixed runs that the kernel decides. Witness/TokDesk/Odds.lean says what they give. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Client Function

deriving instance DecidableEq for Out

/-- What an answer shows: a step (yes and no as counts), and the state for `look`. -/
abbrev View := Option Out × Option Mem

def yes (b : Bool) : View := (some (.count b.toNat), none)
def see : ∀ q : Query lists, q.Ans → View
  | .start .., a | .go .., a => (a, none)
  | .setup .., a | .make .., a => yes a
  | .look _, a => (none, a.map (·.2))
  | .ask _, _ => (none, none)
def seeSwap : ∀ q : Swap lists, q.Ans → View
  | .ask q, a => a.elim (none, none) (see q)
  | .visits .., a | .rest .., a => yes a
def seePick : ∀ q : Pick lists, q.Ans → View
  | .inl q, a => a.elim (none, none) (see q)
  | .inr _, a => yes a

noncomputable def script {G RG} (f : ∀ q : G, RG q → View) : List G → M₀.Adv G RG (List View)
  | [] => pure []
  | q :: l => do let a ← call (RG := RG) q; (f q a :: ·) <$> script f l

/-- The moves of Play.lean for the other two games. -/
def bare (l : List (Swap lists)) : List (Query lists) := l.filterMap fun | .ask q => some q | _ => none
def picks (l : List (Swap lists)) : List (Pick lists) := (bare l).map .inl

variable (μ : Kind')

noncomputable def sym (A : Game M₀ lists (List View)) : Option (List View) := (run (μ L') valid' A {}).map (·.1)
noncomputable def direct (l : List (Query lists)) := sym μ (script see l)
noncomputable def swapped (b : Bool) (l : List (Swap lists)) := sym μ (exchanged lists 600 day b (script seeSwap l))
noncomputable def singled (b : Bool) (l : List (Pick lists)) := sym μ (single lists 600 day b (script seePick l))

/-- The number of the nonce that a step shows. -/
def tag : Option Out → Option ℕ
  | some (.header v) => if 72 ≤ v.length then some (beVal (v.take 8)) else none
  | some (.post _ f ..) => if f < 8 then none else some (f / 8 - 1)
  | _ => none

/-- The steps differ whatever the nonces are. -/
def apart : Option Out → Option Out → Bool
  | some (.header v), some (.header v') => 72 ≤ v.length ∧ 72 ≤ v'.length ∧ v.drop 8 ≠ v'.drop 8
  | some (.post u f b n x), some (.post u' f' b' n' x') => (u, f % 8, n, x) ≠ (u', f' % 8, n', x') ∨
      (f < 8 ↔ f' < 8) ∧ b ≠ b' ∨ b.length + (if f < 8 then 0 else 32) ≠ b'.length + if f' < 8 then 0 else 32
  | o, o' => o ≠ o'

/-- The last answers differ. -/
def differ (t t' : Option (List View)) : Bool :=
  match t.bind (·.getLast?), t'.bind (·.getLast?) with
  | some x, some x' => apart x.1 x'.1 ∨ x.2 ≠ x'.2
  | _, _ => false

/-- Answer `i` and the last one show one nonce in the first run, and two in the second. -/
def linked (i : ℕ) (t t' : Option (List View)) : Bool :=
  let f (t : Option (List View)) := t.bind fun t => (t[i]?.bind (tag ·.1)).bind fun a => (t.getLast?.bind (tag ·.1)).map (a, ·)
  match f t, f t' with
  | some x, some x' => x.1 = x.2 ∧ x'.1 ≠ x'.2
  | _, _ => false

noncomputable def shapeCheck (l : List (Swap lists)) : Bool := differ (swapped μ false l) (swapped μ true l)
noncomputable def linkCheck (i : ℕ) (l : List (Swap lists)) : Bool := linked i (swapped μ false l) (swapped μ true l)
noncomputable def oneCheck (l : List (Pick lists)) : Bool := differ (singled μ false l) (singled μ true l)

/-- A step without the bytes of headers and requests. -/
def blank : View → View
  | (some (.header _), m) => (some (.header []), m)
  | (some (.post u f _ n x), m) => (some (.post u (f % 8) [] n x), m)
  | v => v

/-- A test of the blanked answers holds: for `direct`, `swapped` or `singled`. -/
def holds (T : List View → Bool) (t : Option (List View)) : Bool := t.any fun t => T (t.map blank)

end Sylvanite.Tok.Desk.Weak
