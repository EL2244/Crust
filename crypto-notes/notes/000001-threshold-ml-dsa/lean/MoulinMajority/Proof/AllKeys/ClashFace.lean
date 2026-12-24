import MoulinMajority.Proof.AllKeys.ClashDefs
import MoulinMajority.Proof.AllKeys.ClashWire
import MoulinMajority.Proof.AllKeys.Plan
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open scoped ENNReal

def clashLast (o : Box.Output) (l : List KeyState) : X Bool := match o.forgery with
  | some (κ, m, σ) => match l[κ]? with
    | some { live := some (pk, _), tries := t, .. } => do
      let ok ← verify (fun y => call (Ora.h y)) pk m σ; let mu ← digest (fun y => call (Ora.h y)) pk m
      let tr ← take 64 <$> call (Ora.h pk.encode)
      pure (decide (ok ∧ mu ∉ t.mus) && !decide (ok ∧ mu ∉ musOf (l.map KeyState.tries) ∧ tr ∉ musOf (l.map KeyState.tries)))
    | _ => pure false
  | none => pure false
def pickPair (K : ℕ) : X Bool :=
  if h : 0 < K then
    have : NeZero K := ⟨Nat.pos_iff_ne_zero.1 h⟩
    .draw (unif (Fin K × Fin K)) fun ij => pairDraw (decide (ij.1 = ij.2))
  else pure false
def pickKey (K : ℕ) : X Bool :=
  if h : 0 < K then
    have : NeZero K := ⟨Nat.pos_iff_ne_zero.1 h⟩
    .draw (unif (Fin K)) fun _ => guardDraw
  else pure false
def finL (g : (z : Ora) → z.Ans) (last : Box.Output → List KeyState → X Bool) (fin : Bool → Hop.Seen Ora.Ans → Prop)
    (a : Box.Output) (s : Logged) : ℝ≥0∞ :=
  fixed g ((fun r => decide (fin r.1 r.2)) <$> (last a s.1).serve (logger Up.watched) s.2) true

def ClashEnd : Prop := ∀ (C : Caps) (g : (z : Ora) → z.Ans) (B : IdealSigner.Caller),
  Hop.val (hostG C g Plants.none) (finL g clashLast fun b l => b = true ∧ Apart Up.mark l) (B ()) ([], []) ≤
    (C.keys ^ 2 : ℝ≥0∞) * fixed g (pickPair C.keys) true
def GuardEnd : Prop := ∀ (C : Caps) (g : (z : Ora) → z.Ans) (B : IdealSigner.Caller),
  Hop.val (hostG C g Plants.none) (finL g (strict false) fun b _ => b = true) (B ()) ([], []) ≤
    Hop.val (hostG C g Plants.none) (finL g (strict true) fun b _ => b = true) (B ()) ([], []) +
      (C.keys : ℝ≥0∞) * fixed g (pickKey C.keys) true
end MoulinMajority.AllKeys
