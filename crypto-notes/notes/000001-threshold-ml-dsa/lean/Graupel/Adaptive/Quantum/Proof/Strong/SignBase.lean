import Graupel.Adaptive.Quantum.Proof.SignChain
import Graupel.Adaptive.Quantum.Statement.StrongLayers
import Graupel.Proof.Strong.Release.Counts
open Common.Hop
/-! # The ideal signer with strings and the record of picked points: the games and their hops -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed
open Classical Function Common Graupel.Adaptive Graupel.Proof
open Common (Game Layer Gains Sends)
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Falls.Signer.Steady (past)
open Graupel.Proof.Sign (Mode Premises Positive eTau eName gap signing coring marking)
open Graupel.Release (recorded_profile)
open Graupel.Release.Marks (Points)
variable {Q Q' Z I I' α β β' γ δ ρ σ κ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {C : Caps}

theorem next_ora (n : Points) (A : Mat) (t t' : Tries β) {x : Call Z γ} (r : x.Reply C V ρ) (h : x.isOra) : next n A t t' x r = n := by
  cases x <;> first | rfl | cases h
/-- The record after a call of the last round. -/
def rounded (n : Points) (stage : Name → Lock.Stage (Vec 5 Fq)) : (x : Round) → x.Reply C → Points
  | .lock τ l' .., some _ => match stage τ with
    | .ready c a z => if Opens (c, a, z) l' then { n with freed := τ :: n.freed } else n
    | _ => n
  | _, _ => n
theorem next_round (n : Points) (A : Mat) (t t' : Tries β) (x : Round) (r : x.Reply C) :
    next (V := V) (ρ := ρ) n A t t' (.round x : Call Z γ) r = rounded n t.stage x r := by
  rcases x with _ | _ | _ <;> cases r <;> rfl
theorem pointed_profile {L : Layer I (Call.Reply (γ := γ) C V ρ) Output I' R' α} {view : L.σ → State κ β σ} {key : κ → PK}
    {last : Output → L.σ → Points → Prog (Q' ⊕ L.Z) (Two R' L.V) δ} {o' c} (h : L.Profile Call.isOra o' c) :
    (pointed L view key last).Profile Call.isOra o' c := recorded_profile h fun _ _ _ _ => next_ora _ _ _ _ _
variable (C) (code : κ → Code R V β γ ρ σ) (last : κ → Last C R) (key : κ → PK)
/-- The rules of the signer, with the record. -/
def keeping (x : Call Z γ) (s : State κ β σ × Points) : Prog Q R (x.Reply C V ρ × State κ β σ × Points) :=
  (fun r => (r.1, r.2, next s.2 (key s.1.1).A s.1.2.1.1 r.2.2.1.1 x r.1)) <$> hosting C code last key x s.1
/-- The last step, on the hash as the code reads it. -/
abbrev ending (o : Output) (s : State κ β σ × Points) : Prog Q R Bool := s.2.beaten ((code s.1.1).hash s.1.2.1.2) (key s.1.1) o
omit code last key
variable (E : Engine)
/-- The games of the plain claims, with the record and its verdict. -/
def signed : Game (Public E) (Reply C E) Output :=
  .on (Sign.Top.dist E) ((fun r => (r.1, (r.2, (.start, ()), .start), .start)) <$> Two.Sign.start E)
    (keeping C (signing C E) (fun k => real C E (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk)) (ending (signing C E) (·.1.pk))
def core : Game Given (MidReply C) Output := .on Sign.Mid.dist
  (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, ((k, K), (.start, ()), .start), .start))
  (keeping C (coring C E) (fun k => real C E (fun z => call (Sum.inl z)) k.1.D) (·.1.pk)) (ending (coring C E) (·.1.pk))
def tried (m : Mode) (ideal : Bool) (ok : Mat → Prop := fun _ => True) : Game Given (InReply C) Output := .on Sign.Inner.dist
  ((fun k => (k.given, (k, (.start, fun _ => none), .start), .start)) <$> sample (holders E))
  (keeping C (Sign.code C E m) (closer C E ideal) (·.pk)) fun o s => (· && decide (ok s.1.1.pk.A)) <$> ending (Sign.code C E m) (·.pk) o s
/-- The solver of the generator and the layer over the games on the centre, for any sizes. -/
def blocking := pointed (κ := Holder × GeneratorSeed) (Signer.toBlocks C E true) id (·.1.pk) fun o (s : State ..) n =>
  n.beaten ((marking C E (fun _ => call ()) s.1).hash s.2.1.2) s.1.1.pk o
def locking := pointed (κ := Holder) (Signer.toLock C E true) id (·.pk) fun o (s : State ..) n =>
  n.beaten ((Signer.picking C E s.1).hash s.2.1.2) s.1.pk o

/-! ## The hops -/
/-- The table becomes uniform at the price of the two plain problems. -/
def Rows : Prop := ∀ (L : Sign.Constants) (B : Caller), Premises caps engine L →
  (signed caps engine).chance B ≤ splitFactor * ((core caps engine).chance (Signer.tableless B) +
    (advantage openingLwe (Strong.toOpening.run B ()) + advantage circular (Strong.toCircular.run B ()) + L.eK))
/-- Blocks become fresh, and the solver of the generator asks for at most C.blocks samples. -/
def Hop12 : Prop := ∀ C (E : Engine) B, Sends (fun _ => false) ((blocking C E).run B) C.blocks ∧
  ∀ (v : Gains) (n : ℕ), Positive v → (past v 0).Bounds Call.isOra B → let w := past v n
    Common.Near ((core C E).chance B) ((tried C E .real false).chance ((Signer.toInner C).run B))
      (2 * w.freshX 1 (Sign.own C) C.blocks eTau + w.freshX 1 (Sign.own C) C.blocks eName)
      (2 * w.freshE 1 (Sign.own C) C.blocks eTau + w.freshE 1 (Sign.own C) C.blocks eName + gap (Sign.blocks E) ((blocking C E).run B ()))
end Graupel.Falls.Signer.Pointed
