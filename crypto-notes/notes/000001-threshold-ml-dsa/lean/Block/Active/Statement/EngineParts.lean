import Block.Active.Statement.EngineCompiled
import MoulinUnaided.Statement.ByParts
/-! # Calls of `G` for one part, with blocks

This is `MoulinUnaided/Statement/EngineParts` over the model of `Block/Engine`. A part is one entry of a toss, one byte of the public signs
or one ring element of a matrix. -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open Moulin (Fp)
open MoulinBlock.Engine (Rest)

/-! ## The tosses, with their two tables as calls -/
namespace Tosses
open MoulinUnaided.EngineWire.Tosses
variable {P : Plan} (σ : Parts.Split P.V) (σ' : Parts.Split P.U)
/-- The points of tosses and of seeds. -/
@[reducible] def shape : Parts.Shape where
  X := P.S × P.M ⊕ P.M
  V | .inl _ => P.V | .inr _ => P.U
  μ | .inl _ => P.μ | .inr _ => P.ν
  σ | .inl _ => σ | .inr _ => σ'
abbrev Tabled := Prog (Parts.Call (shape σ σ')) (Parts.Call.Ans _)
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
/-- The entries of the projections, the bytes of the public signs, the entries of both kinds of weights and of the test vectors, and the challenge. -/
abbrev Entry (G : Setup) := ((Fin 256 × Column G × Fin 16384) ⊕ Fin 18 × Fin 468025) ⊕ (Fin 12 × Fin 256) ⊕
  (Fin 3 × (Fin 728 × Cell ⊕ Fin 8388608)) ⊕ Unit ⊕ Fin 6 × Fin 5895
abbrev Entry.Value : Entry G → Type
  | .inl (.inl _) => Fin 4 | .inl (.inr _) => Fin 256 | .inr (.inl _) => Fin (Q - 1 + 1) | .inr (.inr (.inl _)) => Fp
  | .inr (.inr (.inr (.inl _))) => Coin3 | .inr (.inr (.inr (.inr _))) => Fp
def entries (G : Setup) : Parts.Split (Coins G × Coin) where
  ι := Entry G
  B := Entry.Value
  e := { toFun v := fun | .inl (.inl x) => v.1.1.1 x.1 x.2.1 x.2.2 | .inl (.inr x) => v.1.1.2 x.1 x.2 | .inr (.inl x) => v.1.2.1.1 x.1 x.2
                        | .inr (.inr (.inl x)) => v.1.2.1.2 x.1 x.2
                        | .inr (.inr (.inr (.inl _))) => v.1.2.2 | .inr (.inr (.inr (.inr x))) => v.2 x.1 x.2
         invFun f := (((fun a b c => f (.inl (.inl (a, b, c))), fun a b => f (.inl (.inr (a, b)))),
           (fun a b => f (.inr (.inl (a, b))), fun a b => f (.inr (.inr (.inl (a, b))))),
           f (.inr (.inr (.inr (.inl ()))))), fun a b => f (.inr (.inr (.inr (.inr (a, b))))))
         left_inv _ := rfl
         right_inv _ := funext fun
           | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr _))) => rfl }
  β | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr _))) => unif _
/-- The ring elements of the 128 matrices. -/
def elements : Parts.Split Matrices where
  ι := Fin 128 × Fin 32 × Fin 6
  B _ := O
  e := ⟨fun u x => u x.1 x.2.1 x.2.2, fun f a b c => f (a, b, c), fun _ => rfl, fun _ => rfl⟩
  β _ := distM 0 (elt 16 (MoulinBlock.Engine.below Q0))
abbrev Suite.tables (Γ : Suite G) := Tosses.shape (P := Γ.plan) (entries G) elements
/-- A call for one part. -/
abbrev Small (Γ : Suite G) := (x : Γ.tables.X) × (Γ.tables.σ x).ι
abbrev Small.Ans (y : Small Γ) : Type := (Γ.tables.σ y.1).B y.2
abbrev Asker (F : Face G) (Γ : Suite G) (α : Type) := F.I × Crs G → Prog (Move F Γ ⊕ Small Γ) (Two Move.Reply Small.Ans) α
/-- The adversary of `EngineWire` that reads the whole value and keeps the part. -/
def unparted (A : Asker F Γ α) : Attacker F Γ α := fun x => (A x).via fun
  | .inl m => call m
  | .inr ⟨.inl p, i⟩ => ((entries G).e · i) <$> (call (Move.G (.toss p.1 p.2)) : Prog (Move F Γ) Move.Reply _)
  | .inr ⟨.inr m, i⟩ => (elements.e · i) <$> (call (Move.G (.crs m)) : Prog (Move F Γ) Move.Reply _)
section
variable {Q : Type} {R : Q → Type}
abbrev WithTables (Γ : Suite G) (R : Q → Type) := Prog (Q ⊕ Parts.Call Γ.tables) (Two R (Parts.Call.Ans _))
def toBase (p : Prog Q R β) : WithTables Γ R β := p.via fun y => .ask (.inl y) .ret
def toTables (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β) : WithTables Γ R β := p.via fun y => .ask (.inr y) .ret
def keeping {T : Type} (h : (c : Parts.Call Γ.tables) → T → PMF (c.Ans × T)) :
    (y : Q ⊕ Parts.Call Γ.tables) → T → Prog Q R (Two R (Parts.Call.Ans _) y × T)
  | .inl y, t => (·, t) <$> call y
  | .inr c, t => sample (h c t)
/-- The program keeps its tables part by part. -/
def parted (p : WithTables Γ R β) : Prog Q R β := Prod.fst <$> p.serve (keeping Parts.byParts) fun _ _ => none
end
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
abbrev Asked (F : Face G) (Γ : Suite G) := Two (Two (Op.Ans F) (Prim.Ans Γ)) (Small.Ans (Γ := Γ))
def wiring (W : Party G → Matrix) : (y : Move F Γ ⊕ Small Γ) → Desk G → Prog _ (Asked F Γ) (Two Move.Reply Small.Ans y × Desk G)
  | .inl m, w => (wire L W m w).via fun y => .ask (.inl y) .ret
  | .inr y, w => .ask (.inr y) fun b => .ret (b, w)
def wiredParts (A : Asker F Γ α) (x : F.I × Crs G) : Prog _ (Asked F Γ) α :=
  Prod.fst <$> (A x).serve (wiring L x.2.W) ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩

/-! ## The real game and the compiler -/
def belowParts : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    WithTables Γ (Two K.V fun _ : Handle G × Input G (Digest G) (Name G) => Γ.Tag × Dealt)
      (Asked F Γ x × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> toTables (Tosses.steps _ _ true x z.2.2)
  | .inl x, z => toBase (below ρ s K x z)
  | .inr y, z => .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z)
def openParts (A : Asker F Γ α) : Open K Γ Prop := parted do
  let s ← constants
  let (i, k) ← toBase (K.init.via fun y => .ask (.inl y) .ret)
  let (a, z) ← (wiredParts L A (i, s)).serve (belowParts ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)
def tossingParts (S : Crs (naming L G).N) : (x : Tosses.Call Γ.plan) → Tosses.State Γ.plan →
    WithTables Γ (MoulinBlock.Engine.Move.Reply (F := F)) (x.Ans × Tosses.State Γ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← toBase (move (.coin e d)); let l ← toBase (move .look)
      let v ← sample Γ.plan.μ; let u ← sample Γ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      toTables (Tosses.writing (P := Γ.plan) _ _ (s, e) i d c
        (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => toTables (Tosses.steps _ _ false (.reveal (s, e) i d) z)
  | x, z => toTables (Tosses.steps _ _ false x z)
def compilingParts (S : Crs (naming L G).N) : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (ℕ → Option ℕ) × Tables Γ →
    WithTables Γ (MoulinBlock.Engine.Move.Reply (F := F)) (Asked F Γ x × (ℕ → Option ℕ) × Tables Γ)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, { z.2 with toss := r.2 })) <$> tossingParts L S x z.2.toss
  | .inl x, z => toBase (compiling L S x z)
  | .inr y, z => .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z)
/-- **The compiler by parts.** -/
def compileParts (A : Asker F Γ α) (x : F.I × Crs (naming L G).N) : Net F α := parted <|
  Prod.fst <$> (wiredParts L A (x.1, (naming L G).str x.2 ⟨.make L.first⟩)).serve (compilingParts L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
def chanceParts (A : Asker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (toPrf K (openParts ρ L K A)).serve (underKeys Γ.F) fun _ => none)
def costParts (A : Asker F Γ α) (n q : ℕ) : ℝ := let D := openParts ρ L K A
  prfMany (.random K.ν) Γ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) + guesses Γ n q

/-! ## Claims -/
/-- Two programs give the same result and leave the same state under every host. -/
def Indistinct {Q : Type} {R : Q → Type} (p p' : Prog Q R β) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (t : σ), lawWith h p t = lawWith h p' t
/-- **The game and the compiler by parts act as those of `EngineWire`.** -/
def ActAlike : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (L : Limits) (A : Asker F Γ α),
  Indistinct (openParts ρ L K A) (openGame ρ L K (unparted A)) ∧ ∀ x, Indistinct (compileParts L A x) (compile L (unparted A) x)
/-- The adversary hands `n` messages to honest parties and makes `q` calls of `G` of both kinds at most. A part of toss 1 has two bits,
so one block of cSHAKE256 counts as 544 calls. -/
structure Asks (A : Asker F Γ α) (n q : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) n
  hashes : ∀ x, (A x).Calls (· matches .inl (.G _) | .inr _) q
  tosses : n ≤ G.R
/-- **The engine on real messages realizes ideal preprocessing, with solvers that draw one part for such a call.** -/
def RealizesByParts : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Asker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → D.Right ρ.lay →
  let P := K.after ρ.lay; let P' := D.after ρ.lay; let ν := naming L G; let B := compileParts L A
  chanceParts ρ L P A ≤ (Engine.Shared.game ν ρ P).chance B + costParts ρ L P A n q ∧
  chanceParts ρ L P A ≤ Engine.Shared.trapdoorTerms ν ρ P' B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTerms ν ρ P' B + P'.ideal.chance ((Engine.Shared.simulator ν ρ).run B)) + costParts ρ L P A n q
end MoulinBlock.EngineWire
