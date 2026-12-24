import Cost.Statement.Circuit
/-! # Terms that the controls use

These definitions describe runs of the machine and values in circuits. They serve `Cost.Statement.Controls`, the claims on lent shapes and some witnesses, and no
bound on a reduction depends on them. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)

section Runs
variable {Q α β : Type} {R : Q → Type}
/-- Each path ends in `P`, with the number of calls counted from `k` on. -/
def Tally (P : α → ℕ → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, k => P a k
  | .draw _ f, k => ∀ b, Tally P (f b) k
  | .ask _ f, k => ∀ r, Tally P (f r) (k + 1)
/-- A subroutine makes no more calls than its price. -/
def Library.Fair (E : Library) : Prop := ∀ j v, (E.box j v).Calls (fun _ => true) (E.fee j v)
/-- An oracle with the bits `g` at the numbers under `N`, and any table `t` for the private oracle. -/
def answers {N : ℕ} (g : Fin N → Bool) (t : ℕ × Val → Val) : Val ⊕ ℕ × Val → Val
  | .inl v => num (if ∃ i : Fin N, v = num i ∧ g i then 1 else 0) | .inr z => t z
/-- Under the replies `g`, the code gives `f i` at each point `i` with probability above one half, in any number of steps. -/
def Mostly (E : Library) (g : Val ⊕ ℕ × Val → Val) {N : ℕ} (c : Code) (f : Fin N → Bool) : Prop :=
  ∀ i, 1 / 2 < (fixed g (run E c (code i))).toOuterMeasure {r | r.1 = code (f i)}
/-- The bits of the longest number in the tree. -/
def Val.wide : Val → ℕ | num n => n.size | pair a b => max a.wide b.wide
/-- The code has no draw, call or subroutine. -/
def Code.Still : Code → Prop
  | pair f g | comp f g | serve f g => f.Still ∧ g.Still | ite c t e => c.Still ∧ t.Still ∧ e.Still | loop b => b.Still
  | ask | draw _ | keep _ | box _ => False | _ => True
/-- The code runs no subroutine. -/
def Code.NoBox : Code → Prop
  | pair f g | comp f g | serve f g => f.NoBox ∧ g.NoBox | ite c t e => c.NoBox ∧ t.NoBox ∧ e.NoBox | loop b => b.NoBox
  | box _ => False | _ => True
/-- One pass of plain exhaustive search on the state `(x, i)`: it runs `test`, stops if it passes, and else adds 1 to `i`. -/
def tryNext (test : Code) : Code := .ite test (.pair (.num 0) .id)
  (.pair (.num 1) (.pair .fst (.comp (.op .add) (.pair .snd (.num 1)))))
/-- Exhaustive search over the numbers under `K`. Its text has the bits of `K` alone. -/
def exhaust (K : ℕ) (test : Code) : Code := .comp (.loop (tryNext test)) (.pair (.num K) (.pair .id (.num 0)))
/-- `k` doublings build a tree of `2^k` cells that shares its parts. -/
def doubled : ℕ → Code | 0 => .id | k + 1 => .comp (.pair .id .id) (doubled k)
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) (ρ : ℕ)
/-- Each call of `c` on `v` is a code, and each result meets `P`. -/
def Gives (c : Code) (v : Val) (P : Val → Prop) : Prop := Ends R' E ρ (fun r _ => P r.1) (run E c v) 0
end Runs

namespace Circuit
/-- The wires of a number, after one that tells it from a pair. -/
def mark : Val → ℕ | .num m => 2 * m + 1 | .pair .. => 0
/-- The two values agree on what is read. -/
def Need.Same : Need → Val → Val → Prop
  | .none, _, _ => True | .all, v, v' => v = v'
  | .part n d e, v, v' => mark v % 2 ^ n = mark v' % 2 ^ n ∧ d.Same v.fst v'.fst ∧ e.Same v.snd v'.snd
variable {Q' β : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) (ρ : ℕ)
/-- The shapes that a theorem fixes hold the replies from below and the values of the private oracles. -/
def Lent.Fits (L : Lent) : Prop :=
  (∀ t u, L.out none t = some u → ∀ x, t.Holds (code x) → ∀ r : R' x, (code r).size ≤ ρ → u.Holds (code r)) ∧
  ∀ j t u, L.out (some j) t = some u → ∀ v, t.Holds v → ∀ w ∈ (E.law j v).support, u.Holds w
/-- Each of these shapes holds some value. -/
def Lent.Full (L : Lent) : Prop := ∀ j t u, L.out j t = some u → ∃ v, u.Holds v
/-- A call below, or a point of the private oracle `j`. -/
def point : Option ℕ → Val → Val ⊕ ℕ × Val | none, v => .inl v | some j, v => .inr (j, v)
/-- The result of a run with no draw, where `w` answers each call. -/
def fixedBy (w : Val ⊕ ℕ × Val → Val) : Run β → Option β | .ret b => some b | .draw .. => none | .ask x k => fixedBy w (k (w x))
/-- `w` answers each code of a call below by a reply of at most `ρ` bits, and each private call by a value that can occur. -/
def Truly (w : Val ⊕ ℕ × Val → Val) : Prop :=
  (∀ v, Codes Q' v → ∃ x, ∃ y : R' x, code x = v ∧ w (.inl v) = code y ∧ (code y).size ≤ ρ) ∧ ∀ j v, w (.inr (j, v)) ∈ (E.law j v).support
/-- Take two runs whose calls are codes, on inputs that agree on what the circuit reads, under true answers that agree on
each need whose permutations cost at most what the circuit pays. Then their results agree on what is read. -/
def Follows (L : Lent) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) (ρ : ℕ) : Prop :=
  ∀ w w', Truly R' E ρ w → Truly R' E ρ w' → ∀ a g c t z v v' d, lay L a g c t = some z → t.Holds v → t.Holds v' →
  Gives R' E ρ c v (fun _ => True) → Gives R' E ρ c v' (fun _ => True) → (z.back d).2.Same v v' →
  (∀ j t u e k, L.out j t = some u → t.Holds k → (j = none → Codes Q' k) → g * max 1 (L.squeeze j t u e) ≤ (z.back d).1 →
    e.Same (w (point j k)) (w' (point j k))) →
  ∃ b m b' m', fixedBy w (run E c v) = some (b, m) ∧ fixedBy w' (run E c v') = some (b', m') ∧ d.Same b b'
end Circuit
end Cost
