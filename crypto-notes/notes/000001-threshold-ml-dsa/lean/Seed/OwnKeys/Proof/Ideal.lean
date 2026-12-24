import Seed.OwnKeys.Statement.Game
import Seed.Proof.Tree
/-! The ideal game, its parts and the bad events. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Tree
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)

theorem Hashes.ext' {H H' : Hashes N V W L Lb Sd C} (h1 : ∀ p, H.announce p = H'.announce p) (h2 : ∀ p, H.seed p = H'.seed p)
    (h3 : ∀ p, H.expand p = H'.expand p) (h4 : ∀ p, H.mask p = H'.mask p) (h5 : ∀ p, H.wrap p = H'.wrap p) : H = H' := by
  cases H; cases H'; congr 1 <;> funext p <;> [exact h1 p; exact h2 p; exact h3 p; exact h4 p; exact h5 p]
abbrev Draw (N : ℕ) (V W L Lb Sd C : Type) := V × Fresh N V W L Lb Sd C
/-- The state that the calls xs leave. -/
def st (xs : List (Call N V W L Lb EK C)) : State N W Lb EK := after Call.step {} xs
theorem st_cons (u : Call N V W L Lb EK C) (xs) : st (u :: xs) = u.step (st xs) := rfl

section Parts
variable (y : Fresh N V W L Lb Sd C) (ek : Fin N → EK) (ct : Fin N → C × W) (dec : Fin N → C → W) (s : State N W Lb EK)
def simView := s.view fun j => (ek j, y.digest j)
def simSlot (j : Fin N) : Option (C × W) :=
  (simView y ek s).bind fun tb => (tb.entry j).map fun e => if s.Owns j then ct j else k.encaps e.1 (y.a.2 j)
def simHead : Option (Lb × W × L) := s.held.map fun h => (h.1, y.wv)
def simH : Hashes N V W L Lb Sd C := {y.H with
    announce := fun p => if p.1 ∈ s.opened ∧ p.2 = y.r p.1 then y.digest p.1 else y.H.announce p
    seed := fun p => if p.2.1 ∈ s.opened ∧ p.2.2 = y.r p.2.1 ∧ ∃ a ∈ s.salt, a.1 = p.1 ∧ p.2.1 ∉ a.2 then y.seed p.2.1
      else y.H.seed p
    wrap := fun p => if simHead y s = some p.1 ∧ simSlot k y ek ct s p.2.1 = some p.2.2 then
      ((y.eh p.2.1).1 - poly ((s.table.map (·.2)).getD 0) 0 y.a.1 (x p.2.1), (y.eh p.2.1).2) else y.H.wrap p}
def simSealed : Option (Lb × Sealed N V W L C) :=
  s.held.map fun h => (h.1, (fun j => (simSlot k y ek ct s j).map fun c => (c.1, y.eh j)), y.wv)
def simKeys (tb : Table N W EK) (b : Sealed N V W L C) (S : Finset (Fin N)) (g : Fin N → Option W) (j : Fin N) : Option W :=
  if j ∈ S ∧ s.Owns j then (b.1 j).map fun c => dec j c.1 else keyFrom k (simH x k y ek ct s) tb b g j
theorem simulate_verdict (l b S g d) : simulate x k y ek ct dec s (.verdict l b S g d) =
    if simSealed k y ek ct s = some (l, b) then none else (simView y ek s).map fun tb =>
      judge x (simH x k y ek ct s) tb l b (simKeys x k y ek ct dec s tb b S g) d
        fun σ M => simHead y s ≠ some (l, b.2) ∧ sealWith x k (simH x k y ek ct s) tb l σ M = b := rfl
end Parts
/-- The secret that judge interpolates. -/
def found (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb) (b : Sealed N V W L C) (κ : Fin N → Option W) : V :=
  atZero x (lowest tb.t (univ.filter fun j => ((κ j).bind (shareFrom H l b j)).isSome))
    fun j => ((κ j).bind (shareFrom H l b j)).getD 0

def ekOf (y : Fresh N V W L Lb Sd C) (j : Fin N) : EK := (k.keygen (y.seed j)).1
def ctOf (y : Fresh N V W L Lb Sd C) (j : Fin N) : C × W := k.encaps (ekOf k y j) (y.a.2 j)
def decOf (y : Fresh N V W L Lb Sd C) (j : Fin N) : C → W := k.decaps (k.keygen (y.seed j)).2

def real (β : Bool) : Rep (Draw N V W L Lb Sd C) (Call N V W L Lb EK C) (Call.Reply Sd) :=
  fun ω xs u => answer x k β ω.2.r ω.1 ω.2.H (st (u :: xs)) u
def ideal : Rep (Draw N V W L Lb Sd C) (Call N V W L Lb EK C) (Call.Reply Sd) :=
  fun ω xs u => simulate x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (decOf k ω.2) (st (u :: xs)) u

variable (ω : Draw N V W L Lb Sd C) (xs : List (Call N V W L Lb EK C))
/-- A call at the release of an unopened party. -/
def hitR : Call N V W L Lb EK C → Prop
  | .announce p => p.1 ∉ (st xs).opened ∧ p.2 = ω.2.r p.1
  | .seed p => p.2.1 ∉ (st xs).opened ∧ p.2.2 = ω.2.r p.2.1
  | .verdict _ _ _ g _ => ∃ j ∉ (st xs).opened, g j = some (ω.2.r j)
  | _ => False
/-- A call at σ, by the adversary or by a reader. -/
def hitS : Call N V W L Lb EK C → Prop
  | .expand p => p = ω.1
  | .mask p => p.2 = ω.1
  | .verdict l b S g _ => ∃ tb ∈ simView ω.2 (ekOf k ω.2) (st xs),
      found x (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (st xs)) tb l b
        (simKeys x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (decOf k ω.2) (st xs) tb b S g) = ω.1
  | _ => False
/-- The v that a call names. -/
def Call.names : Call N V W L Lb EK C → Option L
  | .wrap p => some p.1.2.2
  | .verdict _ b .. => some b.2.2
  | _ => none
/-- The challenge's v was named before, or is the hash of some secret under the challenge's label. -/
def hitV : Call N V W L Lb EK C → Prop
  | .challenge l .. => (st xs).held = none ∧ (st xs).table ≠ none ∧
      ((∃ σ, (ω.2.H.mask (l, σ)).2 = ω.2.wv.2) ∨ ∃ u ∈ xs, u.names = some ω.2.wv.2)
  | _ => False
/-- A call of wrap at the key of an unopened party's slot. -/
def hitK (j : Fin N) : Call N V W L Lb EK C → Prop
  | .wrap p => p.2 = (j, ctOf k ω.2 j) ∧ j ∉ (st xs).opened
  | _ => False
/-- Some call along xs meets hit. -/
def Ever (hit : List (Call N V W L Lb EK C) → Call N V W L Lb EK C → Prop) : Prop := ∃ u ys, u :: ys <:+ xs ∧ hit ys u
def good : Prop :=
  ¬ Ever xs (hitR ω) ∧ ¬ Ever xs (hitS x k ω) ∧ ¬ Ever xs (hitV ω) ∧ ∀ j, ¬ Ever xs fun ys => hitK k ω ys j
/-- The calls that Hidden counts. -/
abbrev counted : Call N V W L Lb EK C → Bool :=
  (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..)
end Seed.OwnKeys
