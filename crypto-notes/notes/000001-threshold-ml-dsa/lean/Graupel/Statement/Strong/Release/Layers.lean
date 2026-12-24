import Graupel.Statement.OneMore.Reductions
import Graupel.Statement.Release.Layers
import Graupel.Statement.Strong.Release.Game
/-! # Graupel: the layers for the strong and one-more forms at a true release

All forms share one chain of reductions. The layer packing (OneMore.Pack) checks the adversary's signatures and writes
them, each with its commitment w₁, into one string. For the form by points, the layer sifting first drops invalid and
repeated signatures. The layers from there to the ideal signer are those of the claim at a true release. The reduction to
the PRF keeps the game's record and computes the picked points again from the log. Each reduction that plays the ideal signer notes the point
μ ‖ w₁ at which each attempt picked its challenge, and lists the attempts whose lock opened. Its last step takes the first
listed signature at a point that none of these attempts picked. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
open Graupel.OneMore (packing unpack)

/-- The layer passes every move on, as packing does. It keeps the valid signatures among the first n, each once. -/
def sifting {E : Evaluator} (F : Primitives E) (T N n : ℕ) : Layer (Given E) (Moves F T N) Many (Given E) (Moves F T N) Many where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first := (packing F T N n).first
  host := (packing F T N n).host
  last a pk := (fun m => (a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup)) <$> (a.2.2.take n).mapM fun s =>
    (·, s) <$> accepts (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) 55 pk a.2.1 s
/-- The adversary behind this layer. -/
def sifted {E : Evaluator} (F : Primitives E) (T N n : ℕ) (A : ManyAdversary F T N) : ManyAdversary F T N := (sifting F T N n).run A
/-- The key is protected, and the string holds a commitment w₁ whose point μ ‖ w₁ no released attempt picked, or more
signatures than there are released attempts. -/
def beyondGoal {E : Evaluator} (F : Primitives E) (T N : ℕ) (l : List Mark) : Goal (scheme F T N) (Forgery types) := fun f g => do
  let μ ← digest (fun y => call (Oracle.H y)) g.log.pub.pk f.msg
  let p ← picked F T N l g.log f.origin f.msg
  pure ((model F T N).Protects g.log true f.origin ∧ ((∃ e ∈ unpack f.sig.ct, μ ++ w1Encode e.1 ∉ p) ∨
    released F T N l g.log f.origin f.msg < (unpack f.sig.ct).length))
/-- The reduction to the PRF. It holds the shares of all parties, keeps the game's record and returns this test, for
which it reads its own oracles again. -/
def toPrf {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) :
    Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  recorded (Graupel.toPrf F T N .opened C) [] (fun x s r l => marked F T N s.1 (entries F T N s.1 x r.1) ++ l)
    fun f s l => (fun b => decide b) <$> (beyondGoal F T N l f s.1).via fun z => call (Sum.inr z)

/-! ## The ideal signer -/
section
open Graupel.Proof.Sign
variable {Q Z γ ρ β κ σ α I I' Q' : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type}
/-- The point that each opened attempt picked, and the attempts whose lock opened. -/
structure Points where (point : Name → Option Bytes) (freed : List Name)
/-- The empty record. -/
def Points.start : Points := ⟨fun _ => none, []⟩
/-- The point among y that an attempt at this stage picked. -/
def pickAt (y : Fin 16 → Bytes) : Lock.Stage (Vec 5 Fq) → Option Bytes | .ready _ a _ => some (y a.pick) | _ => none
/-- The record after a call of an attempt with its reply, which lead from the tries t to the tries t'. An opening notes its
point, from the newest μ and the w that it shows. A call of the lock lists the attempt if the reported value is true and
the bit accepts. -/
def Points.used (n : Points) (A : Mat) (t t' : Tries β) : (u : Sign.Use) → Option u.Value → Points
  | .moment x, some w => { n with point := update n.point x.τ (pickAt (x.cells A (t'.mus.headD []) w.1) (t'.stage x.τ)) }
  | .moment _, none => n
  | .lock x, _ => match t.stage x.τ with
    | .ready c a z => if Sign.Released x (c, a, z) then { n with freed := x.τ :: n.freed } else n
    | _ => n
/-- Other calls leave the record as it is. -/
def Points.next (n : Points) (A : Mat) (t t' : Tries β) : (x : Sign.Call Z γ) → x.Reply V ρ → Points
  | .use u, r => n.used A t t' u r
  | _, _ => n
/-- An attempt whose lock opened picked the point z. -/
def Points.Spent (n : Points) (z : Bytes) : Prop := ∃ τ ∈ n.freed, n.point τ = some z
variable (n : Points) (hash : Bytes → Prog Q R Out) (pk : PK)
/-- The first listed signature with at most 55 hints whose listed commitment gives a point that is not spent. It reads H
twice. -/
def Points.choose (o : Sign.Output) : Prog Q R Sign.Output := o.elim (pure none) fun f =>
  (fun mu => ((unpack f.2.ct).find? fun e => ¬ n.Spent (mu ++ w1Encode e.1) ∧ weight e.2.h ≤ 55).map fun e => (f.1, e.2)) <$>
    digest hash pk f.1
/-- The chosen signature passes the two tests of verify, and the point that verify hashes is not spent. It reads H six
times. -/
def Points.beaten (o : Sign.Output) : Prog Q R Bool := n.choose hash pk o >>= fun o => o.elim (pure false) fun f => do
  let r ← recompute hash pk f.1 f.2; let z := r.1 ++ w1Encode r.2.1
  (fun y => decide ((size (centred f.2.z) < 524288 - 196 ∧ f.2.ct = take 48 y) ∧ ¬ n.Spent z)) <$> hash z
/-- The layer L, which plays the ideal signer, with the record and the last step last. The state of L is a triple with the
attempts in the middle, view is the identity on it, and key reads the public key. -/
def pointed (L : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' α) (view : L.σ → κ × Tries β × σ) (key : κ → PK)
    {δ : Type} (last : Sign.Output → L.σ → Points → Prog (Q' ⊕ L.Z) (Two R' L.V) δ) :
    Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' δ :=
  recorded L Points.start (fun x s r n => n.next (key (view s).1).A (view s).2.1 (view r.2).2.1 x r.1) last
end
/-- The reduction to ring-LWE under the opening key. -/
def toOpening := pointed Graupel.toOpening id (·.2.1.pk) fun o s n =>
  n.beaten ((Sign.planted caps engine s.1).hash s.2.2) s.1.2.1.pk o
/-- The reduction to circular security. -/
def toCircular := pointed Graupel.toCircular id (·.2.1.pk) fun o s n =>
  n.beaten ((Sign.planted caps engine s.1).hash s.2.2) s.1.2.1.pk o
/-- The reduction to the generator. -/
def toBlocks (C : Sign.Caps) (E : Two.Sign.Engine) := pointed (Reductions.toBlocks C E) id (·.1.pk) fun o s n =>
  n.beaten ((Sign.marking C E (fun _ => call ()) s.1).hash s.2.2) s.1.1.pk o
/-- The layer over the lock's game. -/
def toLock (C : Sign.Caps) (E : Two.Sign.Engine) := pointed (Reductions.toLock C E) id (·.pk) fun o s n =>
  n.beaten ((Sign.locking C E s.1).hash s.2.2) s.1.pk o
/-- The key-only forger of OneMore.Single. It outputs the chosen signature, or a fixed pair that the verifier refuses. -/
def toForger (C : Sign.Caps) (E : Sign.Engine) := pointed (OneMore.toForger C E) id (·.pk) fun o s n =>
  (·.getD ([], ⟨[], 0, fun _ => false⟩)) <$> n.choose (Sign.read Sign.outer s.2.2) s.1.pk o
end Graupel.Release.Marks
