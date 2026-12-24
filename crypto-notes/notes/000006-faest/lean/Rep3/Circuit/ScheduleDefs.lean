import Rep3.Circuit.Logic
/-! The invariant of a branch between the stages of a listing. -/
namespace Faest.Rep3

/-- What is affine for `R` is affine for `R'`, and has the same value in `s'` as in `s`. -/
structure Extends (R : Quads State) (s : State) (R' : Quads State) (s' : State) : Prop where
  sub : ∀ {a b c d}, R' a b c d → R a b c d
  val : ∀ {V : Type} [Space V] {x : Sec V}, Aff R x → x s' = x s

namespace Extends
variable {R R' R'' : Quads State} {s s' s'' : State} {V : Type} [Space V] {x : Sec V} {v : V}
theorem aff (e : Extends R s R' s') (h : Aff R x) : Aff R' x := ⟨fun q => h.bal (e.sub q)⟩
theorem keep (e : Extends R s R' s') (h : Aff R x ∧ x s = v) : Aff R' x ∧ x s' = v := ⟨e.aff h.1, (e.val h.1).trans h.2⟩
theorem refl : Extends R s R s := ⟨id, fun _ => rfl⟩
theorem trans (e : Extends R s R' s') (f : Extends R' s' R'' s'') : Extends R s R'' s'' :=
  ⟨fun q => e.sub (f.sub q), fun h => (f.val (e.aff h)).trans (e.val h)⟩
theorem later (Γ : Frame) {t t' : Nat} (h : t ≤ t') : Extends (Γ.At t) Γ.s (Γ.At t') Γ.s := ⟨Γ.mono h (by omega), fun _ => rfl⟩
end Extends

namespace Sched

def Rel (wires : Wire → Prop) (names : Name → Prop) : Quads State := fun a b c d =>
  (∀ w, wires w → d.val w = a.val w + b.val w + c.val w) ∧ ∀ n, names n → b.pub n = a.pub n ∧ c.pub n = a.pub n ∧ d.pub n = a.pub n

/-- `P` holds of each entry and those before it. -/
def Each {α : Type} (P : List α → α → Prop) (l : List α) : Prop := ∀ b i a, l = b ++ i :: a → P b i

/-- Only masks in `S` have a path to the wire. -/
inductive Clean (ps : List Product) (S : Name → Prop) : Wire → Prop where
  | input {i j} : Clean ps S (.input i j)
  | coin {j} : Clean ps S (.coin j)
  | mask {n} : S n → Clean ps S (.mask n)
  | result {p} : p ∈ ps → (∀ w, p.Uses w → Clean ps S w) → Clean ps S (.result p.name)

def runAll (coins : Nat → Bool) (masks : Name → K) (l : List Instr) (s : State) : State := l.foldl (Instr.run coins masks) s

structure Inv (P : Program) (stage : Nat) (l : List Instr) : Prop where
  allowed : Each (Instr.Allowed P.inputs P.coins) l
  names : ((products l).map (·.name)).Nodup
  old : ∀ p ∈ products l, p.name.headD 0 < stage
  masks : Each (fun b p => p.masked = true → ∀ w, p.Uses w → Clean (products l) (Publishes b) w) (products l)
  clean : ∀ w, Defined P.inputs l w → Clean (products l) (Publishes (products l)) w
  checked : unchecked l = []

end Sched

/-- A place on a branch of a listing for `P`. Earlier stages have numbers below `stage`, the listed elements (of `n` bits) of the coins
have been drawn, and `ended` says that the last instruction was an opening. -/
structure Point (P : Program) (n : Nat) (input : (i : Party) → BitVec (P.inputs i)) (coins : BitVec P.coins) (stage : Nat)
    (drawn : List Nat) (ended : Bool) where
  masks : Name → K
  before : List Instr
  s : State
  inv : Sched.Inv P stage before
  isDrawn : ∀ c, .coin c ∈ before ↔ ∃ j ∈ drawn, ∃ b, b < n ∧ c = n * j + b
  ends : ended = true → ∃ i, before.getLast? = some i ∧ i.isOpening = true
  inputVal : ∀ i j, j < P.inputs i → s.val (.input i j) = .ofBool ((input i).getLsbD j)
  coinVal : ∀ c, .coin c ∈ before → s.val (.coin c) = .ofBool (coins.getLsbD c)

namespace Point
variable {P : Program} {n : Nat} {input : (i : Party) → BitVec (P.inputs i)} {coins : BitVec P.coins} {stage : Nat} {drawn : List Nat}
  {ended : Bool} (p : Point P n input coins stage drawn ended)

def R : Quads State := Sched.Rel (Defined P.inputs p.before) (Publishes (products p.before))

/-- If `L` follows, every branch is well formed, and the rest of the output satisfies `Q`. -/
structure Good (L : Listing) (Q : Output → Prop) : Prop where
  branch : ∀ rest, L.Branch rest → WellFormed P.inputs P.coins (p.before ++ rest)
  out : Q (L.run coins.getLsbD p.masks p.s)

end Point
end Faest.Rep3
