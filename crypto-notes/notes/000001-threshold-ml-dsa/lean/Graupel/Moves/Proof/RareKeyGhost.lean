import Graupel.Moves.Proof.RareKeyBets
import Graupel.Moves.Proof.RareLook
/-! # The values that enter each key of the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem}

/-- The values in the key at each place of each store. -/
abbrev Cells (L : Line) (kem : Kem) := Seat L → Under kem.CT → List (Aim L kem)
def Cells.first : Cells L kem := fun s => fun
  | .hk => [.inl (.inl s)]
  | .held j => if s.1 = 0 then [.inl (.inr (min s.2 j, max s.2 j))] else [.inl (.inl s)]
  | _ => []
/-- The place under which a call reads an input. -/
def placeOf (s : Seat L) : KeyCall L kem.CT → PrfIn kem.CT → Under kem.CT
  | .sign j _, _ => .held j
  | .draw me .., _ | .send _ me .., _ => coinAt s me
  | .link _ _ _ _ got, _ => .got got
  | .point r _ k .., _ => .made r k
  | .tag ref _, _ | .test ref .., _ => refAt ref
  | .keep r .., .stored _ i j => .made r (newNo (if i = s.2 then j else i))
  | .keep .., _ => .hk
def tagged (c : Cells L kem) : Door L kem → Mark L kem.CT → List (Aim L kem)
  | .key s _ x, .event (.used _ _ y true) => c s (placeOf s x y)
  | _, _ => []
/-- The value that s reads under a hidden key, if it may enter a key with the name h'. -/
def part (v : Vault L kem) (s : Seat L) (u : Under kem.CT) (x : PrfIn kem.CT) (h' : Option (Label L kem.CT)) : List (Aim L kem) :=
  (((v.label s u).filter v.Hidden).map fun h => .inr (place v.Inner h x).1).toList.filter fun z => ∃ h ∈ h', Names z h
def Cells.after (c : Cells L kem) (v v' : Vault L kem) : Door L kem → Cells L kem
  | .key s _ (.link r me k tid got) => ((v.ring s).sent r k).elim c fun y => update c s (update (c s) (.made r k)
      (part v s (.sent r k y.1) (half me k tid y.1 got me k) (v'.link s r k) ++ part v s (.got got) (half me k tid y.1 got k me) (v'.link s r k)))
  | .key s _ (.keep r rid ..) => update c s fun
      | .held j => if j = s.2 then part v s .hk (.coinKey 0 0) (v'.label s (.held j))
          else part v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j)) (v'.label s (.held j))
      | u => c s u
  | .pick _ => fun s => fun
      | .held j => if s.1 = 0 ∧ ¬ (s ∈ v.fallen ↔ (0, j) ∈ v.fallen) then [] else c s (.held j)
      | u => c s u
  | _ => c
/-- These values and the notes, which leave out the mark of a zero key. -/
abbrev Ghost (L : Line) (kem : Kem) := Cells L kem × List (Note L kem)
def noting (γ : Ghost L kem) (s : St L kem) (x : Door L kem) (_ : x.Reply) (s' : St L kem) : Ghost L kem :=
  (γ.1.after s.1 s'.1 x, ((s'.2.take (s'.2.length - s.2.length)).filter (· ≠ .zero)).map (fun e => (e, tagged γ.1 x e)) ++ γ.2)
variable (F : Prims E L kem.CT) (g : Table L kem)
theorem track_noting (x s γ) : (track F noting g x (s, γ)).2 = ((step F g x s).2, γ.1.after s.1 (turn F g .own x s.1).2 x,
    ((added F g x s).filter (· ≠ .zero)).map (fun e => (e, tagged γ.1 x e)) ++ γ.2) := by simp [track, noting, step]
/-- The notes follow the ledger, and each hidden key holds a value that may be bet on. -/
structure Tied (M : ℕ) (ρ : Room L) (s : St L kem) (γ : Ghost L kem) : Prop where
  marks : γ.2.map (·.1) = s.2.filter (· ≠ .zero)
  named : ∀ a u z, z ∈ γ.1 a u → (∃ j, u = .held j ∧ s.1.Stray a j) ∨ ∃ h, s.1.label a u = some h ∧ Names z h
  once : .odd ∉ s.2 → ∀ a r k, s.1.link a r k ≠ none → (s.1.ring a).sent r k = none ∧ ∃ me tid d, .aimed a r me k tid d ∈ s.2
  head : .odd ∉ s.2 → ∀ a u h, s.1.label a u = some h → s.1.Hidden h → ¬ Sealed h → (∀ j, u = .held j → ¬ s.1.Stray a j) →
    ∃ z, (γ.1 a u).head? = some z ∧ Aimed s.2 z
  notes : ∀ a t, a :: t <:+ γ.2 → .odd ∉ t.map (·.1) → ∀ y, claim a.1 = some y →
    (∀ z ∈ a.2, Names z y.1) ∧ ∃ z, a.2.head? = some z ∧ Aimed (t.map (·.1)) z
  coin : Still s.2 → ∀ a o k x, .used (.coin a (some o)) k x true ∈ s.1.log → (s.1.origin a).map (·.1) = some o
  coins : ∀ t a o o' k k' x x', .event (.used (.coin a (some o)) k x true) :: t <:+ s.2 → Still t →
    .event (.used (.coin a (some o')) k' x' true) ∈ t → o = o'
  claims : γ.2.countP (fun a => (claim a.1).isSome) + 128 * ρ.m ≤ M
end Graupel.Reshare.Moves.Rare
