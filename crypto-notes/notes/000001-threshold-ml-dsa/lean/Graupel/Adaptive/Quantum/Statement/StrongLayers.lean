import Graupel.Adaptive.Quantum.Statement.StrongGame
import Graupel.Adaptive.Whole.Statement.Front
import Graupel.Adaptive.Whole.Statement.Rows
import Graupel.Statement.Strong.Release.Layers
/-! # Graupel under adaptive corruption: the layers for the strong forms

These are the layers of Strong.Release.Layers for the adaptive game. The layer sifting drops invalid and repeated
signatures, and packing writes the others, each with its commitment w₁, into one string. The reduction to MSIS plays the
real game on the given matrix. Each reduction that plays the ideal signer notes the point at which each attempt picked its
challenge, and lists the attempts whose lock opened. Its last step takes the first listed signature at a point that none
of these attempts picked. -/
noncomputable section
namespace Graupel.Adaptive.Strong
export Graupel.Falls (Given Moves)
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer Nothing)
open Graupel.OneMore (marked pack dealAt)
open Graupel.Release (recorded)
open Graupel.Release.Marks (Points pickAt)

section
variable {E : Evaluator} (F : Primitives E) (T N n : ℕ) {α β : Type}
/-- A layer that passes every move on and ends by last, which may call the hash. -/
def ending (last : (Bytes → Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) Out) → PK → α →
    Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) β) : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) β where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1.pk)
  host x pk := (·, pk) <$> call (R := Two (Moves F T N) Nothing) (Sum.inl x)
  last a pk := last (fun y => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.inl (.H y))))) pk a
/-- It keeps the valid signatures among the first n, each once. -/
def sifting := ending F T N fun hash pk (a : Many) => (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
  (a.2.2.take n).mapM fun s => (·, s) <$> accepts hash 55 pk a.2.1 s
/-- It packs the first n signatures if all are valid and their commitments differ. -/
def packing := ending F T N fun hash pk (a : Many) => (fun m => (⟨a.1, a.2.1,
  ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩ : Forgery types)) <$> marked n hash pk a
/-- The first signature alone, and both signatures, as lists. -/
def single := ending F T N fun _ _ (y : Forgery types × Sig) => pure ((y.1.origin, y.1.msg, [y.1.sig]) : Many)
def both := ending F T N fun _ _ (y : Forgery types × Sig) => pure ((y.1.origin, y.1.msg, [y.1.sig, y.2]) : Many)
/-- The reduction's own oracles, with the given matrix at the given seed. -/
def planted (a : Rho × Mat) : (z : Query) → Prog (Bytes ⊕ Query) (Two (fun _ => Out) Query.Ans) z.Ans
  | .inl (.expandA ρ) => if ρ = a.1 then pure a.2 else call (Sum.inr (Sum.inl (Oracle.expandA ρ)))
  | z => call (Sum.inr z)
/-- The reduction to MSIS plays the real game on the given matrix, and subtracts two responses with one commitment. -/
def toMsis : Layer (Given E) (Moves F T N) Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × Config (scheme F T N)
  Z := Query
  V := Query.Ans
  ν := Query.law
  first a := (fun d => ((d.1, fun _ => none), a, ⟨⟨d.1, []⟩, fun i => (d.2 i, []), ()⟩)) <$>
    (dealAt F T N a.1).via fun z => planted a (.inl z)
  host x s := (fun r => (r.1, s.1, r.2)) <$> ((model F T N).answer x s.2).via (planted s.1)
  last a s := (fun m =>
    let x := ((m ×ˢ m).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z).elim 0 fun e => e.1.2.2.z - e.2.2.2.z
    (x, -s.1.2.app x)) <$> marked n (fun y => planted s.1 (.inl (.H y))) s.2.log.pub.pk a
end

/-! ## The ideal signer -/
open Graupel.Proof.Sign (Tries Plant Holder)
variable {Z γ ρ β κ σ α δ I I' Q' : Type} {V : Z → Type} {R' : Q' → Type} {C : Sign.Caps}
/-- The record after a call with its reply, which lead from the tries t to the tries t'. An opening notes its point. A call
of the lock that is answered lists the attempt if the reported value is true and the bit accepts. -/
def next (n : Points) (A : Mat) (t t' : Tries β) : (x : Signer.Call Z γ) → x.Reply C V ρ → Points
  | .moment x, r => n.used A t t' (.moment x) r
  | .round (.lock τ l' ..), some _ => match t.stage τ with
    | .ready c a z => if Signer.Opens (c, a, z) l' then { n with freed := τ :: n.freed } else n
    | _ => n
  | _, _ => n
/-- The layer L, which plays the ideal signer, with the record and the last step last. view is the identity on its state,
and key reads the public key. -/
def pointed (L : Layer I (Signer.Call.Reply (γ := γ) C V ρ) Sign.Output I' R' α) (view : L.σ → Signer.State κ β σ) (key : κ → PK)
    (last : Sign.Output → L.σ → Points → Prog (Q' ⊕ L.Z) (Two R' L.V) δ) : Layer I (Signer.Call.Reply (γ := γ) C V ρ) Sign.Output I' R' δ :=
  recorded L Points.start (fun x s r n => next n (key (view s).1).A (view s).2.1.1 (view r.2).2.1.1 x r.1) last
/-- The solvers of ring-LWE under the opening key, of circular security and of the generator, and the layer over the games
on the lock's centre. -/
def toOpening := pointed (κ := Plant engine × Holder × GeneratorSeed) (Signer.toOpening true) id (·.2.1.pk) fun o (s : Signer.State ..) n =>
  n.beaten ((Sign.planted caps engine s.1).hash s.2.1.2) s.1.2.1.pk o
def toCircular := pointed (κ := Plant engine × Holder × GeneratorSeed) (Signer.toCircular true) id (·.2.1.pk) fun o (s : Signer.State ..) n =>
  n.beaten ((Sign.planted caps engine s.1).hash s.2.1.2) s.1.2.1.pk o
def toBlocks := pointed (κ := Holder × GeneratorSeed) (Signer.toBlocks caps engine true) id (·.1.pk) fun o (s : Signer.State ..) n =>
  n.beaten ((Sign.marking caps engine (fun _ => call ()) s.1).hash s.2.1.2) s.1.1.pk o
def toLock := pointed (κ := Holder) (Signer.toLock caps engine true) id (·.pk) fun o (s : Signer.State ..) n =>
  n.beaten ((Signer.picking caps engine s.1).hash s.2.1.2) s.1.pk o
variable (B : Signer.Caller)
set_option exponentiation.threshold 500 in
/-- The sum of the terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) +
  advantage generator (toBlocks.run (Signer.tableless B) ()) +
  ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run (toLock.run (Signer.freshBlocks B)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger sees
all of t. The forger is the static one for the strong forms. -/
def advForgery : ℝ := World.rom.nma65 true ((Release.Marks.toForger caps engine).run ((Signer.late caps engine).run (Signer.freshBlocks B)))
end Graupel.Adaptive.Strong
