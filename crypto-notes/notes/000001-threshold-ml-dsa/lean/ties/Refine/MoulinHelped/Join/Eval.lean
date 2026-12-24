import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Tables
import MoulinHelped.Proof.Packed.Base
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Common (Nothing)
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

abbrev Sixty' := Fin 64 → Fin 256
structure Feed where (u : List Sixty') (i : ℕ)
abbrev Pick := ℕ → ∀ {γ : Type}, PMF γ → γ
def runC (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) : Prog Q R α → σ → Feed → α × σ × Feed
  | .ret a, s, f => (a, s, f)
  | .ask q k, s, f => let r := ans q s f; runC ch ans (k r.1) r.2.1 r.2.2
  | .draw p k, s, f => runC ch ans (k (ch f.i p)) s ⟨f.u, f.i + 1⟩
def runP (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) : Prog Q R α → σ → Feed → α × σ × Feed
  | .ret a, s, f => (a, s, f)
  | .ask q k, s, f => let r := ans q s f; runP ch ans (k r.1) r.2.1 r.2.2
  | .draw (β := γ) p k, s, f => if h : γ = Sixty' then (match f.u with
      | x :: u => runP ch ans (k (cast h.symm x)) s ⟨u, f.i⟩
      | [] => runP ch ans (k (ch f.i p)) s ⟨[], f.i + 1⟩)
    else runP ch ans (k (ch f.i p)) s ⟨f.u, f.i + 1⟩

variable (k : Kit G) (X : Tables) (ch : Pick)
def ringAt (x : KemCall G) (r : KemState G) (f : Feed) : x.Reply × KemState G × Feed :=
  runC ch (fun e => e.elim) (KemCall.answer (Q := Empty) (R := Nothing) k false (fun _ => true) x r) () f |> fun y => (y.1.1, y.1.2, y.2.2)
def safeAt (x : SecretCall G) (s : Safe G × KemState G) (f : Feed) : x.Reply × (Safe G × KemState G) × Feed :=
  let y := runP ch (fun (q : KemCall G ⊕ Fun) (r : KemState G) (f : Feed) => match q with
      | .inl z => let w := ringAt k ch z r f; ((w.1 : Two KemCall.Reply Fun.Ans (.inl z)), w.2.1, w.2.2)
      | .inr g => ((X.fn g : Two KemCall.Reply Fun.Ans (.inr g)), r, f))
    (s.1.answer k true x) s.2 f
  (y.1.1, (y.1.2, y.2.1), y.2.2)
def coreAt (x : StepCall G) (z : GameState G) (f : Feed) : x.Reply × GameState G × Feed :=
  runC ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) (x.answer z) () f |> fun y => (y.1.1, y.1.2, y.2.2)
def vaultAt (x : Vault G) (b : GameState G × Safe G × KemState G) (f : Feed) : x.Reply × (GameState G × Safe G × KemState G) × Feed :=
  runC ch (fun (q : StepCall G ⊕ SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) => match q with
      | .inl y => let w := coreAt X ch y b.1 f; ((w.1 : Beneath G (.inl y)), (w.2.1, b.2), w.2.2)
      | .inr y => let w := safeAt k X ch y b.2 f; ((w.1 : Beneath G (.inr y)), (b.1, w.2.1), w.2.2))
    (x.answer false) b f
def wireAt (x : ByteMove G) (s : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    x.Reply × (Wires G × GameState G × Safe G × KemState G) × Feed :=
  let y := runC ch (vaultAt k X ch) (Wires.answer k x s) b f
  (y.1.1, (y.1.2, y.2.1), y.2.2)
end Refine.Helped
