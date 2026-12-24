import Graupel.Proof.Top.KeyEnd
import Graupel.Statement.LastMessage.Spare
import Graupel.Statement.LastMessage.Watch
import Graupel.Statement.Reductions.Caller
open Graupel.Proof Graupel.Proof.Sign Graupel.Reductions
/-! # Graupel: callers that forge on no finished message, and the last step that reads no list

The claims on the count at the last message read `blank` alone from this file. The rest states steps of their proof:
below the layer `watch`, a caller forges on no message for which it asked for the lock of an attempt (`Silenced`), and
such a caller's valid signature gives a key-only forgery (`Ending`). -/
noncomputable section
namespace Graupel.Proof.Sign
/-- The state with no listed value of μ, so that `Code.forges` holds of any valid signature. -/
def blank {β σ : Type} (s : Tries β × σ) : Tries β × σ := ({ s.1 with mus := [] }, s.2)
end Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign.Blind
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Sign
open Common (Game)
/-- The game in which `simulated` answers all requests, for a uniform A and a vector drawn from `t A` as t. Any valid
signature wins. -/
def plain (C : Caps) (E : Proof.Sign.Engine) (t : Mat → PMF (Vec 6 Fq)) : Game Given InReply Output := .on Inner.dist
  (do let A ← sample (unif Mat); let T ← sample (t A); let k ← sample (plains C (A, T))
      pure (k.given, k, Tries.start, fun _ => none))
  (hosting C (simulated C E call) (·.pk)) fun o s => (simulated C E call s.1).forges s.1.pk o (blank s.2)
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.LastMessage
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Sign
open Common (Gains)
open Graupel.Proof.Hops.Core (muOf)
variable {Q α σ Z γ ρ : Type} {R : Q → Type}

/-- In each run whose replies meet ok, the output and the record that note keeps of the calls meet P. -/
def Keeps (ok : (x : Q) → R x → Prop) (note : Q → σ → σ) (P : α → σ → Prop) : Prog Q R α → σ → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Keeps ok note P (k b) s
  | .ask x k, s => ∀ r, ok x r → Keeps ok note P (k r) (note x s)
/-- The hash answers by g at the inputs that a digest under pk reads. -/
def Exact (g : Bytes → Out) (pk : PK) (y : Bytes) (o : Out) : Prop :=
  y = pk.encode ∨ take 64 (g pk.encode) <+: y → o = g y
/-- The messages of the calls `moment` with the names of their attempts, and the names of the attempts with a call `lock`. -/
structure Record where (opened : List (Name × Bytes)) (locked : List Name)
/-- The record after a call, whether the call is granted or refused. -/
def Record.note : Call Z γ → Record → Record
  | .use (.moment x), s => { s with opened := x.m.toList.map (x.τ, ·) ++ s.opened }
  | .use (.lock x), s => { s with locked := x.τ :: s.locked }
  | _, s => s
/-- The forged message does not have the μ of an attempt with a call `lock`. -/
def Spared (g : Bytes → Out) (pk : PK) (o : Output) (s : Record) : Prop :=
  ∀ f ∈ o, ∀ e ∈ s.opened, e.1 ∈ s.locked → muOf g pk f.1 ≠ muOf g pk e.2
/-- The replies of H agree with `g` at the inputs that a digest under `pk` reads, and other replies are free. -/
def exactInner (g : Bytes → Out) (pk : PK) : (x : Call Sign.Inner (Fin 8)) → InReply x → Prop
  | .ora (.inl (.h y)), o => Exact g pk y o
  | _, _ => True
/-- In each run whose replies of H at these inputs agree with some `g`, the caller outputs no forgery on the μ of an
attempt whose lock it asked for. -/
def Quiet (B : Given → Prog (Call Sign.Inner (Fin 8)) InReply Output) : Prop := ∀ g i,
  Keeps (exactInner g (key i.1 i.2.2)) Record.note (Spared g (key i.1 i.2.2)) (B i) ⟨[], []⟩

/-! ## The statements -/
/-- The last step that verifies the signature and reads no list of values μ. -/
def valid {E : Engine} : Up.Held.Ends E Output := fun o pk _ => Up.Held.forging o pk []
/-- The factor on the key-only forger's chance in `Ending`. -/
def unseen : ℝ := 1 + phi ^ 2 * most / (1 - most)
/-- Under a stock key, the chance of a caller that meets `Quiet` in the game `Blind.plain` is bounded by the factor
`unseen` on the chance of the key-only forger of Spare, with terms in the oracle calls and 2 ^ -198. It asks for
the grid 2 ^ -400, rates `g` of at most 0.5675, and outputs with at most 55 hints. -/
def Ending : Prop := ∀ (C : Caps) (E : Engine) B (v : Gains), C.bits = 400 → (∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) → Positive v →
  v.Bounds Call.isOra B → (∀ i, Leaves Key.Hinted (B i)) → Quiet B →
  (Two.Sign.Blind.plain C E fun A => Stock.key.map (image A)).chance B ≤
    unseen * (√(Common.World.rom.nma65 true ((toForger C E).run B) + v.freshE 1 (own C) C.tries eCell) +
      v.freshX 1 (own C) C.tries eCell) ^ 2 + (max 0 (v.search 1 (own C) (1 / 2 ^ 512)) + 1 / 2 ^ 198)
open Graupel.Proof.Two Graupel.Proof.Two.Whole in
/-- Each caller that the layers from `watch` down to `toInner` make meets `Quiet`. -/
def Silenced : Prop := ∀ (C : Caps) H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Up.Held.Rosters S) (N : Wide.Links S)
  (X : Up.Given S → Prog (Wide.Call C S) Wide.Call.Reply Output),
  Quiet (toInner.run ((toCore E.toEngine).run (Up.Held.caller R C H ((toHanded R N C _).run
    ((Reductions.control R N C _).run ((watch R C).run X))))))
end Graupel.LastMessage
