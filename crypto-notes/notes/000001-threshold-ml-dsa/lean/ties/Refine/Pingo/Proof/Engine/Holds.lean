import Refine.Pingo.Proof.Engine.Check
import Refine.Pingo.Proof.Engine.Draw
import Refine.Pingo.Proof.Engine.Circuit
/-! # Which view an engine holds -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open Engine.Setting (last replies claim toward shownCoins points)
variable {Γ : Family} (R : Rig Γ) (L : R.G.Lay)

/-- The key, the layout and the count of attempts. -/
structure Ctx (p : Parts) (n : ℕ) : Prop where
  (words : Words64) (parts : IsParts p R) (lays : R.Lays L) (count : n = R.K.blocks * R.K.size) (pos : 0 < n)
abbrev wide (n : ℕ) : ℕ := (n + 63) / 64
def mine (v : R.G.View) : R.G.Inputs := points L R.K.j (R.table L) v.pid
def pointsOf (v : R.G.View) : Points Γ R.τ :=
  ⟨fun k => (mine R L v).x (.ofNat _ k), fun k => (mine R L v).μ (.ofNat _ k), fun k => replies v.seen (.ofNat _ k)⟩
def rowOf (I : Points Γ R.τ) (q : (Rig.circuit Γ).P) : Row R.τ := (((Rig.circuit Γ).prods q).map fun t => (I.wire t.1, I.wire t.2),
  fun k => (Rig.circuit Γ).linear (I.x k) (I.μ k) (I.e k) q + (Rig.circuit Γ).mask (I.μ k) q + up R.τ.E (I.e k q))
/-- The rows of drawn bits that the rounds below r use. offset counts the elements that the first i levels use. -/
def rowsBelow (Γ : Family) (r : ℕ) : ℕ := 94 + Γ.row.nE + ((maskedPlaces Γ).filter fun q => (Rig.circuit Γ).round q < r).length
def offset (Γ : Family) (n i : ℕ) : ℕ := ∑ k ∈ range i, shown Γ n (k + 1)
def drawnWords (Γ : Family) (n : ℕ) : ℕ := rowsBelow Γ 26 * wide n + 4 * (offset Γ n (Engine.levels (batch Γ n)) + 1)
/-- The fields that do not depend on the stage. -/
structure Frame (p : Parts) (n : ℕ) (e : Engine) (v : R.G.View) : Prop where
  layout : e.layout.blocks.val = R.K.blocks ∧ e.layout.attempts.val = R.K.size
  order : IsOrder R p e.order
  drawn : IsPlanes R e.drawn (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid)) (drawnWords Γ n)
  round : e.round.val = v.len + 1
  digest : bytes e.g.val = List.ofFn v.now
def Lines (n : ℕ) (v : R.G.View) (lines : List check.Line) (r : ℕ) : Prop := List.Forall₂ (IsLine R.τ (wide n) n) lines
  (((Rig.circuit Γ).order.filter fun q => (Rig.circuit Γ).round q ≤ r).map (rowOf R (pointsOf R L v)))
def Coins (e : Engine) (v : R.G.View) : Prop := nats e.masked.val = L.atts.map (shownCoins v.seen · |>.val)
def Checks (n : ℕ) (e : Engine) (v : R.G.View) (c : check.Claim) : Prop := 25 ≤ v.len ∧ v.len < last L ∧
  IsClaim R.τ c (Engine.size (batch Γ n) (v.len - 25)) (claim L v.seen (mine R L v) (v.len - 25)) ∧ (IsSmall c.y ↔ v.len = 25) ∧
  e.at.val = rowsBelow Γ 26 * wide n + 4 * offset Γ n (v.len - 25) ∧ Coins R L e v
def Holds (p : Parts) (n : ℕ) (e : Engine) (v : R.G.View) : Prop := Frame R p n e v ∧ match e.stage with
  | .Circuit c waiting lines => v.len < 25 ∧ Filled (wide n) n (pointsOf R L v) c (v.len + 1) 0 ∧
      List.Forall₂ (fun a q => IsOutput (wide n) n (pointsOf R L v) a.1 q ∧
        IsWire R.τ (wide n) n a.2 fun k => (Rig.circuit Γ).mask ((pointsOf R L v).μ k) q) waiting.val (sentIn Γ (v.len + 1)) ∧
      Lines R L n v lines.val v.len ∧ e.at.val = rowsBelow Γ (v.len + 2) * wide n
  | .Check c => Checks R L n e v c
  | .Verdict own => v.len = last L ∧ extVal R.τ own.val = toward L v (R.table L) R.K.j R.K.j ∧ Coins R L e v
  | .Spent => False

end Refine.Pingo.Eng
