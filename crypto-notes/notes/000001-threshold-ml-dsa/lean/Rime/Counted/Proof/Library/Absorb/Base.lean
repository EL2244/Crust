import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Circuit
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Circuit
open Shared.Games Shared.GamesRime Common Cost.Val

inductive Ab | kn (v : Val) | tb (T : Val) (u : Ab) | node (a b : Ab) | cell (w s : ℕ) (a b : Ab) | reg (w : ℕ) | span (l w : ℕ)
namespace Ab
abbrev zero : Ab := kn (num 0)
abbrev nat (w s : ℕ) : Ab := cell w s zero zero
def Has : Ab → Shape → Prop
  | kn v, t => t = .known v
  | tb T u, t => ∃ u', t = .table T u' ∧ u.Has u'
  | reg w, t => ∃ w', 1 ≤ w' ∧ w' ≤ w ∧ t = .cell w' (.known (num 0)) (.known (num 0))
  | span l w, t => ∃ w', (1 ≤ w' ∧ l ≤ w') ∧ w' ≤ w ∧ t = .cell w' (.known (num 0)) (.known (num 0))
  | node a b, t => (match t with | .node .. | .known (.pair ..) => True | _ => False) ∧ a.Has t.left ∧ b.Has t.right
  | cell w s a b, t => match t with
    | .known (.num n) => n.size ≤ s ∧ n.size ≤ w | .table .. => False | t => t.width ≤ w ∧ a.Has t.left ∧ b.Has t.right
def wid : Ab → ℕ | kn v | tb v _ => v.nat.size | node .. => 0 | cell w .. | reg w | span _ w => w
def lit : Ab → ℕ | kn v | tb v _ => v.nat.size | node .. | reg _ | span .. => 0 | cell _ s .. => s
def txt : Ab → ℕ
  | kn v => v.size | tb v u => v.size + u.txt | node a b => a.txt + b.txt + 1
  | cell w s a b => max (s + 1) (a.txt + b.txt + 1 + w / 2 ^ 64) | reg w | span _ w => 3 + w / 2 ^ 64
def rd : Ab → Need → ℕ
  | _, .none | kn _, _ | tb .., _ => 0 | node a b, d => a.rd d.fst + b.rd d.snd + 1
  | cell w _ a b, d => d.cut (w + 1) + a.rd d.fst + b.rd d.snd + 1 | reg w, d | span _ w, d => d.cut (w + 1) + 1
end Ab
namespace Need
def Le : Need → Need → Prop
  | none, _ | _, all => True | part n a b, part m a' b' => n ≤ m ∧ a.Le a' ∧ b.Le b' | _, _ => False
def gate : Need → ℕ → ℕ | none, _ => 0 | _, n => n
def two (n : ℕ) (x y : Need) : Need := if n ≤ 1 then none else part 0 x y
end Need
open Cost.Circuit.Ab

class Wid (A : Ab) (w s : outParam ℕ) : Prop where out : A.wid ≤ w ∧ A.lit ≤ s
class Txt (A : Ab) (k : outParam ℕ) : Prop where out : A.txt ≤ k
class Wire (A : Ab) (k : outParam ℕ) : Prop where out : A.rd .all ≤ k
class Live (A : Ab) : Prop where out : ∀ t, A.Has t → t.value = none
variable (L : Lent) (a g : ℕ)
class Gt (c : Code) (A : Ab) (B : outParam Ab) (n : outParam ℕ) : Prop where
  out : ∀ t, A.Has t → ∃ x, lay L a g c t = some x ∧ B.Has x.out ∧ ∀ d, x.pre + (x.back d).1 ≤ n
class Sh (c : Code) (A : Ab) (B : outParam Ab) : Prop where out : ∀ t, A.Has t → ∃ x, lay L a g c t = some x ∧ B.Has x.out
class Bk (c : Code) (A : Ab) (D : Need) (n : outParam ℕ) (D' : outParam Need) : Prop where
  out : ∀ t x, A.Has t → lay L a g c t = some x → ∀ d : Need, d.Le D → x.pre + (x.back d).1 ≤ n ∧ (x.back d).2.Le D'
variable {L a g} {c : Code} {A A' B B' : Ab} {n n' : ℕ} {D D' E E' : Need}
theorem Need.le_all : ∀ d : Need, d.Le .all | .none | .all | .part .. => trivial
theorem Gt.of (h : Sh L a g c A B) (h' : Bk L a g c A .all n D') : Gt L a g c A B n :=
  ⟨fun t p => let ⟨x, h1, h2⟩ := h.out t p; ⟨x, h1, h2, fun d => (h'.out t x p h1 d d.le_all).1⟩⟩
end Cost.Circuit
