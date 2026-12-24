import Graupel.Keygen.Quantum.Statement.Tosses
import Graupel.Keygen.Links.Statement.Cut
/-! # Rounds 0 to 22 on real messages, against quantum adversaries

The game is that of Links.Statement.Cut, with the limits that Cut and Program.Statement.Fixed list. Among them, corruption is static, there
is one committee, and the streams of honest pairs are a random function. The coins of parties are fresh and G has no label for draws, so the
search for the keys of draws has no term. The name of a session enters G unhashed, and G returns values and no bits. The adversary calls the
engine's random oracle G and the marked calls of the later protocol H in superposition. A call for a whole toss or for all matrices of
a seed counts as one call, as a call for one part does. The game fills its tables of G as they are read. No claim of this file ties its
chance to Born's rule, and Claim.Played does so for the game of all rounds.

*The compiler* is that of MoulinUnaided.Statement.EngineCompiled, with the ideal tosses of Tosses in place of its tables of G. Its private
functions have infinitely many points and values of up to 2 ^ 33.8 bits (computed), in finite types. No term pays for them, and no claim removes
them. The step to the usual model of queries also needs a finite code for the marked answers of H. A solver needs a family of hash functions
of high independence or a PRF that is secure in superposition, on a point and a part. Each call in superposition is also compared with
the written points, by a scan or in quantum memory. Each late opening draws a whole toss and 128 matrices. No claim counts this work. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Finset Function Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face Crs Echo)
open MoulinUnaided.EngineWire.Tosses
open Program (rest rules layout Sized setup)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (L : Limits)

/-! ## The compiler -/
/-- A call for one part reads the whole value through g and keeps the part. -/
def part {Q : Type} {R : Q → Type} (g : (x : Tosses.Hash Γ.plan) → Prog Q R x.Ans) : (y : Small Γ) → Prog Q R y.Ans
  | ⟨.inl p, i⟩ => ((entries G).e · i) <$> g (.toss p.1 p.2)
  | ⟨.inr m, i⟩ => (elements.e · i) <$> g (.crs m)
/-- Programs that move in the engine's network and call the private functions. -/
abbrev Below (F : Face G) (Γ : Suite G) := Prog (Moulin.Engine.Move F ⊕ Lifted.Cell Γ.plan) (Two Moulin.Engine.Move.Reply Lifted.Cell.Ans)
def inNet (p : Net F β) : Below F Γ β := p.via fun y => .ask (.inl y) .ret
def inCells (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans β) : Below F Γ β := p.via fun y => .ask (.inr y) .ret
/-- The ideal tosses, where a late opening reads the value from the network and plants the matrices. -/
def tossing (S : Crs (naming L G).N) : (x : Tosses.Call Γ.plan) → Tosses.State Γ.plan → Below F Γ (x.Ans × Tosses.State Γ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← inNet (move (.coin e d)); let l ← inNet (move .look)
      let v ← sample Γ.plan.μ; let u ← sample Γ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      inCells (Lifted.opening (P := Γ.plan) (s, e) i d c (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => inCells (Lifted.ideal (.reveal (s, e) i d) z)
  | x, z => inCells (Lifted.ideal x z)
/-- The primitives of the compiler. All but the tosses and G are those of EngineCompiled. -/
def compiling (S : Crs (naming L G).N) : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (ℕ → Option ℕ) × Tables Γ →
    Below F Γ (Asked F Γ x × (ℕ → Option ℕ) × Tables Γ)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, { z.2 with toss := r.2 })) <$> tossing L S x z.2.toss
  | .inl x, z => inNet (MoulinUnaided.EngineWire.compiling L S x z)
  | .inr y, z => (·, z) <$> inCells (part (Lifted.look z.2.toss) y)
/-- The coefficients of 128 matrices, and the matrices that they give. -/
abbrev Grid := Fin 128 → Fin 32 → Fin 6 → Fin (16384 / 16) → Fin (Moulin.Engine.Q0 - 1 + 1)
def Grid.matrices (y : Grid) : Matrices := fun a b c => Moulin.Engine.poly 16 fun i => if h : i < 16384 / 16 then (y a b c ⟨i, h⟩).val else 0
/-- What the private functions return: a uniform element of a finite type, which for a seed is a grid. -/
abbrev Raw : Lifted.Cell Γ.plan → Type | .print .. => Γ.plan.Fp | .pad .. => Γ.plan.W | .toss .. => Γ.plan.V | .crs _ => Grid
def Raw.law : (c : Lifted.Cell Γ.plan) → PMF (Raw c) | .print .. => unif _ | .pad .. => unif _ | .toss .. => Γ.plan.μ | .crs _ => unif _
def Raw.value : (c : Lifted.Cell Γ.plan) → Raw c → c.Ans | .print .. => id | .pad .. => id | .toss .. => id | .crs _ => Grid.matrices
/-- The program p, which reads the value of each cell off what its function returns. -/
def written (p : Below F Γ β) : Prog (Moulin.Engine.Move F ⊕ Lifted.Cell Γ.plan) (Two Moulin.Engine.Move.Reply Raw) β := p.via fun
  | .inl y => .ask (.inl y) .ret
  | .inr c => .ask (.inr c) fun v => .ret (Raw.value c v)
variable (F Γ α) in
/-- **The compiler.** It runs the adversary once, with the channel code of the real game. -/
def compiler : Layer (F.I × Crs G) (Asking F Γ) α (F.I × Crs (naming L G).N) (Moulin.Engine.Move.Reply (F := F)) α where
  σ := Crs (naming L G).N × Desk G × (ℕ → Option ℕ) × Tables Γ
  Z := Lifted.Cell Γ.plan
  V := Raw
  ν := Raw.law
  first x := let s := (naming L G).str x.2 ⟨.make L.first⟩
    pure ((x.1, s), x.2, Program.Fixed.desk L s.W, fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  host x u := written <| (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
    (wiring L ((naming L G).str u.1 ⟨.make L.first⟩).W x u.2.1).serve (compiling L u.1) u.2.2
  last a _ := pure a
/-- The host h, which passes the calls of private oracles on. -/
def past {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    (x : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × σ)
  | .inl x, s => (h x s).via fun y => .ask (.inl y) .ret
  | .inr z, s => .ask (.inr z) fun v => .ret (v, s)
open Links.Cut in
/-- **The guard of cut sides**, with the streams of pads private. -/
@[reducible] def guarding (Φ : Wider Γ) : Layer (F.I × Crs G) (Two (Asking F Γ) fun _ : Sides G => Unit) α (F.I × Crs G) (Asking F Γ) α where
  σ := (Book Γ × Sides G) × Guard G
  Z := Read G
  V _ := Wide.Ans Γ
  ν _ := unif _
  first x := pure (x, (.init, ⊥), ⟨⊥, [], fun _ => none, fun _ => False⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (Links.Cut.padded Φ x u.1).serve (past guard) u.2
  last a _ := pure a

/-! ## Claims -/
section
variable {H : Whole.Host α} (o : H.Q → Bool) {T N : ℕ} {C : Finset Party} {R : ℕ} {Γ : Suite (setup T N C R)}
/-- The calls in superposition: the marked calls of H, and the calls of G of both kinds. -/
def mark : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool
  | .inl (.base (.inl x)) => o x | .inl (.G _) | .inr _ => true | _ => false
/-- The messages to honest parties in rounds 0 to 22. -/
def messages : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool | .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..) => true | _ => false
end
/-- **The engine's tosses meet the premise of the claim on tosses.** -/
def Flats : Prop := ∀ (G : Setup) (Γ : Suite G), Lifted.Flat Γ.plan
/-- **An adversary that cuts sides gives one in the engine's network**, for m ≤ R messages. A message makes four steps of tosses at most. -/
def Compiles : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Links.Cut.Cutter (rest H T N C R).face Γ α) (q d h m : ℕ), Sized T N C → Program.Quantum.Answers H o →
  Acts (onBelow (mark o)) q d h A → (∀ x, Law.Calls (onBelow messages) (A x) m) → m ≤ R →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout
  Near (Links.Cut.chance Φ ρ L K A - 512 * m / Fintype.card Γ.Tag)
    ((MoulinUnaided.Engine.Shared.game (naming L (setup T N C R)) ρ K).chance ((compiler _ _ Γ L).run (Links.Cut.guarded Φ A)))
    (Lifted.root Γ.plan q d h (4 * m)) (Lifted.extra Γ.plan q d h (4 * m))
/-- **The compiler and the guard pass calls.** For a marked call the compiler makes at most two private calls and then one call below.
By its code it passes a call of H on, and it answers a call of G privately. -/
def Named : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits),
  Passes (compiler α (rest H T N C R).face Γ L) (mark o) (Program.Quantum.mark o) 2 1040 8 ∧
  Is (guarding Φ) (Links.Cut.guarded (F := (rest H T N C R).face) (α := α) Φ) (onBelow (mark o)) (mark o) 0 255 1
/-- At 2 ^ 128 calls in 2 ^ 64 layers, 2 ^ 90 classical calls and 2 ^ 64 messages. Tosses states the range of these terms. -/
def Figure : Prop := ∀ (G : Setup) (Γ : Suite G) (q d h m : ℕ), q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h ≤ 2 ^ 90 → m ≤ 2 ^ 64 →
  Lifted.root Γ.plan q d h (4 * m) ≤ 1 / 2 ^ 91 ∧ Lifted.extra Γ.plan q d h (4 * m) ≤ 1 / 2 ^ 162
end Graupel.Keygen.Quantum.Early
