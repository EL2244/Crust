import Graupel.Keygen.Quantum.Statement.Tosses
import Graupel.Keygen.Quantum.Proof.Acts
/-! # The plan for the tosses

All games between the real and the ideal form run one host over four operations. They differ in what answers these. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open Graupel.Keygen.Quantum (Acts Opens)
variable {P : Plan} {Q Z Z₀ τ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type}

/-- The strings from which values and matrices are read. -/
structure Strings (P : Plan) : Type 1 where
  (Y : Type) [fin : Fintype Y] [ne : Nonempty Y] (a : Y → P.V) (b : Y → P.U) (ha : (unif Y).map a = P.μ) (hb : (unif Y).map b = P.ν)
attribute [instance] Strings.fin Strings.ne
instance : (x : Call P) → Nonempty x.Ans
  | .G (.commit ..) | .commit .. | .reveal .. | .read .. | .G (.crs _) => inferInstance
  | .G (.toss ..) => ⟨P.μ.support_nonempty.some⟩
abbrev Lab (P : Plan) := P.S × P.Id
abbrev Pt (P : Plan) := Lab P × P.Rnd
/-- The points of tosses and of seeds. -/
abbrev Spot (P : Plan) := P.S × P.M ⊕ P.M
abbrev Player (P : Plan) := Prog (Call P) (Call.Ans P) Prop
abbrev isG : Call P → Bool := (· matches .G _)
abbrev isStep : Call P → Bool := fun x => !(x matches .G _)

/-! ## One host -/
/-- The value under the written points, the string at a point of a toss, the first part of a late commitment, and its opening with its pad. -/
structure Ops (Φ : Strings P) (R : Q → Type) where
  (base : Pt P → Prog Q R (P.Fp × P.W)) (cell : Spot P → Prog Q R Φ.Y) (first : Lab P → Prog Q R P.Fp)
  (opens : P.S → P.Id → P.κ → P.Fp × P.W → State P → Prog Q R (P.Rnd × P.W))
variable {Φ : Strings P}
def Ops.look (o : Ops Φ R) (z : State P) : (x : Hash P) → Prog Q R x.Ans
  | .commit s j r => (z.com (s, j, r)).elim (o.base ((s, j), r)) pure
  | .toss s m => Φ.a <$> o.cell (.inl (s, m))
  | .crs m => Φ.b <$> o.cell (.inr m)
def vowing (z : State P) (s : P.S) (j : P.Id) (c : P.Fp × P.W) (r : Option P.Rnd) : State P :=
  { z with vowed := update z.vowed (s, j) (some (c, r)) }
def wrote (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (y : P.Rnd × P.W) : State P :=
  { z with com := update z.com (s, j, y.1) (some (c.1, y.2)), vowed := update z.vowed (s, j) (some (c, some y.1))
           opened := update z.opened (s, j) (some k) }
/-- A late commitment on the list is opened by another string than its own. -/
def Twice (z : State P) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : Prop :=
  ∃ j ∈ P.late s, ∃ c r₀, z.vowed (s, j) = some (c, some r₀) ∧ c.1 = (P.list s k j).1 ∧ r j ≠ r₀
/-- The flag is set when a reader accepts a second opening. -/
def Ops.host (o : Ops Φ R) : (x : Call P) → State P × Prop → Prog Q R (x.Ans × State P × Prop)
  | .G x, u => (·, u) <$> o.look u.1 x
  | .commit s j, u => match u.1.vowed (s, j) with
    | some c => pure (c.1, u)
    | none => if j ∉ P.late s then (fun r => (r.1, r.2, u.2)) <$> vow (o.look u.1) s j u.1 else
      o.first (s, j) >>= fun f => (fun w => ((f, w), vowing u.1 s j (f, w) none, u.2)) <$> sample (unif P.W)
  | .reveal s j k, u => match u.1.vowed (s, j) with
    | some (_, some r) => pure (r, u)
    | some (c, none) => (fun y => (y.1, wrote u.1 s j k c y, u.2)) <$> o.opens s j k c u.1
    | none => pure (default, u)
  | .read s k r, u => total (o.look u.1) s k r ((P.who s).sort (· ≤ ·)) 0 >>= fun
    | none => pure (none, u)
    | some m => (·, u.1, u.2 ∨ Twice u.1 s k r) <$> expand (o.look u.1) s m
def verdict (strict : Prop) (r : Prop × State P × Prop) : Bool := decide (r.1 ∧ (strict → ¬ r.2.2))
def Ops.run (o : Ops Φ R) (A : Player P) : Prog Q R (Prop × State P × Prop) := A.serve o.host (.init P, False)
/-- The chance when the operations call random oracles. -/
def plain (ν : (z : Z) → PMF (V z)) (o : Ops Φ V) (strict : Prop) (A : Player P) : ℝ :=
  (lazy ν (verdict strict <$> o.run A) (fun _ => none) true).toReal
/-- The chance when the code H answers the operations from random oracles. -/
def served (ν : (z : Z) → PMF (V z)) (H : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (o : Ops Φ R) (strict : Prop) (A : Player P) : ℝ :=
  (lazy ν ((fun r => verdict strict r.1) <$> (o.run A).serve H t) (fun _ => none) true).toReal
/-- The host as a layer into a box. -/
def layer (ν₀ : (z : Z₀) → PMF (V₀ z)) (o : Ops Φ (Two R V₀)) (strict : Prop) : Layer Unit (Call.Ans P) Prop Unit R Bool :=
  ⟨State P × Prop, Z₀, V₀, ν₀, fun _ => pure ((), .init P, False), o.host, fun a u => pure (verdict strict (a, u))⟩

/-! ## The games -/
variable (Φ)
abbrev Strs : Spot P → Type := fun _ => Φ.Y
abbrev Pairs (P : Plan) (X : Type) : X → Type := fun _ => P.Fp × P.W
abbrev Basic : Spot P ⊕ Pt P → Type := Two (Strs Φ) (Pairs P (Pt P))
def basicLaw : (z : Spot P ⊕ Pt P) → PMF (Basic Φ z) := laws (fun _ => unif _) fun _ => unif _
/-- A late commitment is read from a private cell of its label. -/
def owned : Ops Φ (Two (Basic Φ) (Pairs P (Lab P))) where
  base p := .ask (.inl (.inr p)) .ret
  cell x := .ask (.inl (.inl x)) .ret
  first l := .ask (.inr l) fun y => .ret y.1
  opens s j _ _ _ := .draw (unif P.Rnd) fun r => .ask (.inr (s, j)) fun y => .ret (r, y.2)
def ownedLaw : (z : (Spot P ⊕ Pt P) ⊕ Lab P) → PMF (Two (Basic Φ) (Pairs P (Lab P)) z) := laws (basicLaw Φ) fun _ => unif _
/-- Its parts are drawn when they are first used. -/
def drawn : Ops Φ (Basic Φ) where
  base p := .ask (.inr p) .ret
  cell x := .ask (.inl x) .ret
  first _ := sample (unif _)
  opens _ _ _ _ _ := .draw (unif P.Rnd) fun r => .draw (unif P.W) fun y => .ret (r, y)
/-- First parts, and pads by first parts. -/
abbrev Fac (P : Plan) := Pt P ⊕ Lab P × P.Fp
abbrev Fac.Ans (P : Plan) : Fac P → Type := SmallRange.Cell (Pt P) P.Fp fun _ : Lab P => P.W
def facLaw (P : Plan) : (z : Fac P) → PMF (Fac.Ans P z) | .inl _ => unif P.Fp | .inr _ => unif P.W
/-- The pad is a function of the first part. -/
def factored : Ops Φ (Two (Strs Φ) (Fac.Ans P)) where
  base p := .ask (.inr (.inl p)) fun f => .ask (.inr (.inr (p.1, f))) fun y => .ret (f, y)
  cell x := .ask (.inl x) .ret
  first _ := sample (unif _)
  opens _ _ _ _ _ := .draw (unif P.Rnd) fun r => .draw (unif P.W) fun y => .ret (r, y)
def factoredLaw : (z : Spot P ⊕ Fac P) → PMF (Two (Strs Φ) (Fac.Ans P) z) := laws (fun _ => unif _) (facLaw P)
/-- The opening of j on the view k is the last one. -/
def Last (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) : Prop := ∀ i ∈ P.late s,
  if i = j then c = P.list s k j else z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i)
/-- The points that the total m names. -/
def spots (s : P.S) (m : P.M) : List (Spot P) := if P.seeded s then [.inl (s, m), .inr m] else [.inl (s, m)]
abbrev Setting := Two (Redraw.Call.Reply (X := Spot P) (S := P.W) Φ.Y) (Fac.Ans P)
/-- The piece of another holder, from its written pad or from the pad of its first part. -/
def other (z : State P) (s : P.S) (k : P.κ) (i : P.Id) : Prog _ (Setting Φ) P.M := let c := P.list s k i
  if i ∈ P.late s then pure (P.enc.symm (c.2 - ((z.com (s, i, ((z.vowed (s, i)).bind (·.2)).getD default)).getD (default, 0)).2))
  else .ask (.inr (.inr ((s, i), c.1))) fun y => .ret (P.enc.symm (c.2 - y))
/-- The last opening draws its pad through the box, which may set the points of the total anew. -/
def setting : Ops Φ (Setting Φ) where
  base p := .ask (.inr (.inl p)) fun f => .ask (.inr (.inr (p.1, f))) fun y => .ret (f, y)
  cell x := .ask (.inl (.ask x)) .ret
  first _ := sample (unif _)
  opens s j k c z := .draw (unif P.Rnd) fun r => (r, ·) <$> if Last z s j k c then
      (((P.who s).erase j).sort (· ≤ ·)).mapM (other Φ z s k) >>= fun l =>
        .ask (.inl (.set ((unif P.W).map fun y => (spots s (l.sum + P.enc.symm (c.2 - y)), y)))) fun a =>
          a.elim (sample (unif P.W)) fun a => pure a.2
    else sample (unif P.W)
/-- The chance in the box, for n steps. -/
def redrawn (new : Bool) (n : ℕ) (A : Player P) : ℝ :=
  (Redraw.game Φ.Y new n (1 / Fintype.card P.M)).chance ((layer (facLaw P) (setting Φ) True).run fun _ => A)

/-! ## The hops -/
abbrev Always (p : ∀ (P : Plan) (_ : Strings P) (_ : Player P) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ (P : Plan) Φ (A : Player P) (q d h n : ℕ), Acts isG q d h (fun _ : Unit => A) → Law.Calls isStep A n → p P Φ A (gains P q d h n) n
def Hides : Prop := Always fun P Φ A v _ => Near (realChance A) (plain (ownedLaw Φ) (owned Φ) False A)
  (v.hideX 1 0 (1 / Fintype.card P.Rnd)) (v.hideE 1 0 (1 / Fintype.card P.Rnd))
def Binds : Prop := Always fun P Φ A v n => plain (ownedLaw Φ) (owned Φ) False A ≤ plain (ownedLaw Φ) (owned Φ) True A +
  v.collide 1 (n * (P.N + 2)) (1 / Fintype.card P.Fp)
def Defers : Prop := ∀ (P : Plan) (Φ : Strings P) (A : Player P), plain (ownedLaw Φ) (owned Φ) True A ≤ plain (basicLaw Φ) (drawn Φ) True A
def Splits : Prop := ∀ (P : Plan) Φ (A : Player P) (q d h n : ℕ), Acts isG q d h (fun _ : Unit => A) → Law.Calls isStep A n →
  Near (plain (basicLaw Φ) (drawn Φ) True A) (plain (factoredLaw Φ) (factored Φ) True A)
    (Graupel.Keygen.Quantum.smallRange q d (h + 2 * n * (P.N + 2)) (Fintype.card P.Fp)) 0
def Sets : Prop := Always fun P Φ A v n => Near (plain (factoredLaw Φ) (factored Φ) True A) (redrawn Φ true n A)
  (v.freshX 1 0 n (1 / Fintype.card P.M)) (v.freshE 1 0 n (1 / Fintype.card P.M))
def Settles : Prop := ∀ (P : Plan) (Φ : Strings P) (A : Player P) (n : ℕ), Law.Calls isStep A n →
  redrawn Φ true n A ≤ idealChance A + n ^ 2 / Fintype.card P.M
end MoulinUnaided.EngineWire.Tosses.Lifted
