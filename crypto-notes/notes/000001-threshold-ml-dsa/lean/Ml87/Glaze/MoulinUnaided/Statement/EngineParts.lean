import Ml87.Glaze.MoulinUnaided.Statement.EngineCompiled
import Ml87.Glaze.MoulinUnaided.Statement.ByParts
-- A copy of `MoulinUnaided.Statement.EngineParts`, cut to what is used here, with no constant changed.
/-! # Calls of `G` for one part

In `EngineWire` one call of `G` gives a whole toss or all matrices of a seed, and a solver draws all of it. Here the adversary may
also call `G` for one part, which is one entry of a toss or one ring element of a matrix. The real game and the compiler keep the
tables of tosses and seeds part by part, so such a call costs one small draw. Honest steps read or write all parts at one
point.

This file holds the parts, the tables, the hosts of the game and of the compiler, and the terms `Indistinct` and `Asks`. It holds no claim.
`Game/Statement/EngineParts` joins the hosts into the game and the compiler. It claims that both act as those on whole values do for the adversary that
reads the whole value and keeps the part.

*Counts.* `Asks` has one count `q` for guesses and for draws. Guesses depend on points, and `q` counts parts. So the term `guesses` is up to `544²`, about `2^18.2`,
times what a count by blocks of cSHAKE256 gives: `2^-149.4` in place of `2^-167.6` at `2¹⁸⁰` calls, which may be `2^170.9` blocks. It passes 1 from about `2^245.6`
blocks on. A call for a whole toss counts 1 in `q` and makes a solver draw about `2^33.8` bits. Only `Weighed` in `Game/Statement/EngineParts` limits such calls.
*Seeds.* No step of a batch is seeded, so no pool reads a ring element of these matrices, which is the largest part (69,632 bits). The last entries of a toss
serve dealings and keep the sizes of ML-DSA-65.
*Left out.* The step from byte streams to parts is not written, and neither is the writing of a given value into streams that are read by rejection. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)

/-! ## The tosses, with their two tables as calls -/
namespace Tosses
variable {P : Plan} (σ : Parts.Split P.V) (σ' : Parts.Split P.U)
/-- The points of tosses and of seeds. -/
@[reducible] def shape : Parts.Shape where
  X := P.S × P.M ⊕ P.M
  V | .inl _ => P.V | .inr _ => P.U
  μ | .inl _ => P.μ | .inr _ => P.ν
  σ | .inl _ => σ | .inr _ => σ'
/-- Programs that call the two tables. -/
abbrev Tabled := Prog (Parts.Call (shape σ σ')) (Parts.Call.Ans _)
/-- One call of a table. -/
def table (c : Parts.Call (shape σ σ')) : Tabled σ σ' c.Ans := call c
/-- `opening`, which writes to the tables. -/
def writing (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (v : P.V) (u : P.U) (z : State P) : Tabled σ σ' (P.Rnd × State P) := do
  let r ← sample (unif P.Rnd); let pad ← sample (unif P.W)
  let z := { z with com := update z.com (s, j, r) (some (c.1, pad)), vowed := update z.vowed (s, j) (some (c, some r))
                    opened := update z.opened (s, j) (some k) }
  let m := ∑ i ∈ P.who s, extract z s k i
  if ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i) then do
    table σ σ' (.set (.inl (s, m)) v)
    (fun _ => (r, { z with done := update z.done s (some (k, v, if P.seeded s then u else default)) })) <$>
      if P.seeded s then table σ σ' (.set (.inr m) u) else pure ()
  else pure (r, z)
/-- `expand`, which reads the tables. -/
def reading (s : P.S) (m : P.M) : Tabled σ σ' (Option (P.V × P.U)) := do
  let v ← table σ σ' (.whole (.inl (s, m)))
  (fun u => some (v, u)) <$> if P.seeded s then table σ σ' (.whole (.inr m)) else pure default
/-- `host`, where the two tables of the state stay unused. -/
def steps (real : Bool) : (x : Call P) → State P → Tabled σ σ' (x.Ans × State P)
  | .G (.toss s m), z => (·, z) <$> table σ σ' (.whole (.inl (s, m)))
  | .G (.crs m), z => (·, z) <$> table σ σ' (.whole (.inr m))
  | .G (.commit s j r), z => sample (hash (.commit s j r) z)
  | .commit s j, z => sample (host real (.commit s j) z)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => do writing σ σ' s j k c (← sample P.μ) (← sample P.ν) z
    | none => pure (default, z)
  | .read s k r, z => do
    let y ← sample (total s k r ((P.who s).sort (· ≤ ·)) 0 z)
    match y.1, y.2.done s with
    | none, _ => pure (none, y.2)
    | some m, some (k', v) => if k' = k then pure (some v, y.2) else (·, y.2) <$> reading σ σ' s m
    | some m, none => (·, y.2) <$> reading σ σ' s m
end Tosses

variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}
/-- The entries of the projections, of both kinds of weights and of the test vectors, and the challenge. -/
abbrev Entry (G : Setup) := (Fin 256 × Column G × Fin 16384) ⊕ (Fin 12 × Fin 256) ⊕ (Fin 3 × (Fin 192 × Cell ⊕ Fin 2097152)) ⊕ Unit ⊕ Fin 6 × Fin 5895
abbrev Entry.Value : Entry G → Type
  | .inl _ => Fin 4 | .inr (.inl _) => Fin (Q - 1 + 1) | .inr (.inr (.inl _)) => Fp | .inr (.inr (.inr (.inl _))) => Coin3
  | .inr (.inr (.inr (.inr _))) => Fp
/-- A toss, cut into its entries. -/
def entries (G : Setup) : Parts.Split (Coins G × Coin) where
  ι := Entry G
  B := Entry.Value
  e := { toFun v := fun | .inl x => v.1.1 x.1 x.2.1 x.2.2 | .inr (.inl x) => v.1.2.1.1 x.1 x.2 | .inr (.inr (.inl x)) => v.1.2.1.2 x.1 x.2
                        | .inr (.inr (.inr (.inl _))) => v.1.2.2 | .inr (.inr (.inr (.inr x))) => v.2 x.1 x.2
         invFun f := ((fun a b c => f (.inl (a, b, c)), (fun a b => f (.inr (.inl (a, b))), fun a b => f (.inr (.inr (.inl (a, b))))),
           f (.inr (.inr (.inr (.inl ()))))), fun a b => f (.inr (.inr (.inr (.inr (a, b))))))
         left_inv _ := rfl
         right_inv _ := funext fun | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr _))) => rfl }
  β | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr _))) => unif _
/-- The ring elements of the 128 matrices. -/
def elements : Parts.Split Matrices where
  ι := Fin 128 × Fin 32 × Fin 6
  B _ := O
  e := ⟨fun u x => u x.1 x.2.1 x.2.2, fun f a b c => f (a, b, c), fun _ => rfl, fun _ => rfl⟩
  β _ := distM 0 (elt 16 (Moulin.Engine.below Q0))
/-- The tables of tosses and seeds with these parts. -/
abbrev Suite.tables (Γ : Suite G) := Tosses.shape (P := Γ.plan) (entries G) elements
/-- A call for one part. -/
abbrev Small (Γ : Suite G) := (x : Γ.tables.X) × (Γ.tables.σ x).ι
abbrev Small.Ans (y : Small Γ) : Type := (Γ.tables.σ y.1).B y.2
/-- An adversary that makes the moves of `EngineWire` and calls for one part. -/
abbrev Asker (F : Face G) (Γ : Suite G) (α : Type) := F.I × Crs G → Prog (Move F Γ ⊕ Small Γ) (Two Move.Reply Small.Ans) α
/-- The adversary of `EngineWire` that reads the whole value and keeps the part. -/
def unparted (A : Asker F Γ α) : Attacker F Γ α := fun x => (A x).via fun
  | .inl m => call m
  | .inr ⟨.inl p, i⟩ => ((entries G).e · i) <$> (call (Move.G (.toss p.1 p.2)) : Prog (Move F Γ) Move.Reply _)
  | .inr ⟨.inr m, i⟩ => (elements.e · i) <$> (call (Move.G (.crs m)) : Prog (Move F Γ) Move.Reply _)
section
variable {Q : Type} {R : Q → Type}
/-- Programs that make their own calls and call the tables. -/
abbrev WithTables (Γ : Suite G) (R : Q → Type) := Prog (Q ⊕ Parts.Call Γ.tables) (Two R (Parts.Call.Ans _))
/-- A program that calls no table. -/
def toBase (p : Prog Q R β) : WithTables Γ R β := p.via fun y => .ask (.inl y) .ret
/-- A program that calls the tables alone. -/
def toTables (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β) : WithTables Γ R β := p.via fun y => .ask (.inr y) .ret
/-- The host `h` answers the calls of the tables, and other calls pass on. -/
def keeping {T : Type} (h : (c : Parts.Call Γ.tables) → T → PMF (c.Ans × T)) :
    (y : Q ⊕ Parts.Call Γ.tables) → T → Prog Q R (Two R (Parts.Call.Ans _) y × T)
  | .inl y, t => (·, t) <$> call y
  | .inr c, t => sample (h c t)
/-- The program keeps its tables part by part. -/
def parted (p : WithTables Γ R β) : Prog Q R β := Prod.fst <$> p.serve (keeping Parts.byParts) fun _ _ => none
end
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
/-- The answers of the parties, of the primitives and of the tables for one part. -/
abbrev Asked (F : Face G) (Γ : Suite G) := Two (Two (Op.Ans F) (Prim.Ans Γ)) (Small.Ans (Γ := Γ))
/-- The channel code `wire` of `EngineWire`, which passes calls for one part on. -/
def wiring (W : Party G → Matrix) : (y : Move F Γ ⊕ Small Γ) → Desk G → Prog _ (Asked F Γ) (Two Move.Reply Small.Ans y × Desk G)
  | .inl m, w => (wire L W m w).via fun y => .ask (.inl y) .ret
  | .inr y, w => .ask (.inr y) fun b => .ret (b, w)
/-! ## The hosts of the real game and of the compiler -/
/-- `below` of the real game, with tosses and seeds in the tables. -/
def belowParts : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    WithTables Γ (Two K.V fun _ : Handle G × Input G (Digest G) (Name G) => Γ.Tag × Dealt)
      (Asked F Γ x × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> toTables (Tosses.steps _ _ true x z.2.2)
  | .inl x, z => toBase (below ρ s K x z)
  | .inr y, z => .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z)
/-- `tossing` of the compiler, with tosses and seeds in the tables. -/
def tossingParts (S : Crs (naming L G).N) : (x : Tosses.Call Γ.plan) → Tosses.State Γ.plan →
    WithTables Γ (Moulin.Engine.Move.Reply (F := F)) (x.Ans × Tosses.State Γ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← toBase (move (.coin e d)); let l ← toBase (move .look)
      let v ← sample Γ.plan.μ; let u ← sample Γ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      toTables (Tosses.writing (P := Γ.plan) _ _ (s, e) i d c
        (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => toTables (Tosses.steps _ _ false (.reveal (s, e) i d) z)
  | x, z => toTables (Tosses.steps _ _ false x z)
/-- `compiling` of the compiler, with tosses and seeds in the tables. -/
def compilingParts (S : Crs (naming L G).N) : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (ℕ → Option ℕ) × Tables Γ →
    WithTables Γ (Moulin.Engine.Move.Reply (F := F)) (Asked F Γ x × (ℕ → Option ℕ) × Tables Γ)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, { z.2 with toss := r.2 })) <$> tossingParts L S x z.2.toss
  | .inl x, z => toBase (compiling L S x z)
  | .inr y, z => .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z)
/-! ## Terms for the claims -/
/-- Two programs give the same result and leave the same state under every host. -/
def Indistinct {Q : Type} {R : Q → Type} (p p' : Prog Q R β) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (t : σ), lawWith h p t = lawWith h p' t
/-- The adversary hands `n` messages to honest parties and makes `q` calls of `G` of both kinds at most. A part of toss 1 has two bits,
so one block of cSHAKE256 counts as 544 calls. The cap `R` of the network on tosses, a device of its model, is at least `n`. -/
structure Asks (A : Asker F Γ α) (n q : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) n
  hashes : ∀ x, (A x).Calls (· matches .inl (.G _) | .inr _) q
  tosses : n ≤ G.R
end MoulinUnaided.EngineWire
