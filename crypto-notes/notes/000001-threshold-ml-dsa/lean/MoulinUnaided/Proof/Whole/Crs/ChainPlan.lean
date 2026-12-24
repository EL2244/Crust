import Moulin.Proof.Engine.TossLaw
import Moulin.Proof.Majority.Link.ComCoinLoose
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Whole.Crs.Law
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (Tab Near avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
variable {G : Setup} {F : Face G} {α τ : Type}

structure Keeper (G : Setup) (τ : Type) where
  (read : Option Piece → τ → PMF (Block × τ)) (lead : Lead G → τ → PMF ((Piece × Bits) × τ)) (lost : τ → Bool)
variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G)
abbrev Base := World G × (K.σ × Tab K.V) × (Point G → Option (Val G))
def moved (s : Crs G) (y : Move (lower F (ComKeys G) Unit)) (b : Base K) : PMF (y.Reply × Base K) :=
  (lawU 0 (Toss.up K) (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y b.1) b.2.1).map fun r => (r.1.1, r.1.2, r.2, b.2.2)
def host (S : Keeper G τ) : (x : Tell F (ComKeys G) Unit) → Base K × τ → PMF (x.Reply × Base K × τ)
  | .move y, z => (moved K ρ noStr y z.1).map fun r => (r.1, r.2, z.2)
  | .start j t (.fixed _), z => (S.read none z.2).bind fun c => (moved K ρ (c.1.str c.1) (.start j t) z.1).map fun r => (r.1, r.2, c.2)
  | .start j t (.string s _), z => (S.read none z.2).bind fun c => (S.read (some s) c.2).bind fun b =>
    (moved K ρ (c.1.str b.1) (.start j t) z.1).map fun r => (r.1, r.2, b.2)
  | .ask p, z => (tab (V := fun _ => Val G) (fun _ => unif _) p z.1.2.2).map fun r => (r.1, (z.1.1, z.1.2.1, r.2), z.2)
  | .fix e d g, z => .pure ((), (z.1.1.fix e d g, z.1.2), z.2)
  | .last .., z => .pure ((), z)
  | .block s, z => (S.read s z.2).map fun r => (r.1, z.1, r.2)
  | .ring (.fixed b), z => (S.read none z.2).map fun r => ((r.1.keys b, r.1.keys b), z.1, r.2)
  | .ring (.string s _), z => (S.read (some s) z.2).map fun r => ((r.1.keys false, r.1.keys false), z.1, r.2)
  | .lead m, z => if m.Keys then (S.lead m z.2).map fun r => (r.1, z.1, r.2) else .pure (m.y, z)
def ending (S : Keeper G τ) (a : α) (z : Base K × τ) : ℝ≥0∞ := if S.lost z.2 then 0 else Toss.pay K a z.1.2.1
def worth (S : Keeper G τ) (μ : Drawing) (B : Prog (Act (upper F)) Reply α) (u : Book G (ComKeys G)) (z : Base K × τ) : ℝ≥0∞ :=
  val (host K ρ S) (fun r z => ending K S r.1 z) (B.serve (layer (X := Unit) D name gate ρ.nb μ) u) z
variable (A : F.I → Prog (Act (upper F)) Reply α)
def played (S : Keeper G τ) (μ : Drawing) (t : τ) : ℝ≥0∞ :=
  start K fun i w T => worth D name gate K ρ S μ (A i) .empty ((⟨[], [], [], []⟩, (w, T), fun _ => none), t)

def loosely (n : ℕ) : Drawing := fun h keying s count two four => if (h ∧ keying) ∧ count ≤ n then
    (oneLoose two).bind fun a => (pledges h keying s count two four).map (Function.update · 1 a) else pledges h keying s count two four
abbrev Blocks := Option Piece → Option Block
def asked (s : Option Piece) (T : Blocks) : PMF (Block × Blocks) := tab (V := fun _ => Block) (fun _ => unif _) s T
variable {D}
def keeper (anew : ℕ → Prop) (N : ℕ) (k : Supply D G) : Keeper G (Written × Blocks) where
  read s z := (z.1.1 s).elim ((asked s z.2).map fun r => (r.1, z.1, r.2)) fun b => .pure (b, z)
  lead m z := (if anew m.n then Maj.Com.late m.K m.made else .pure m.y).bind fun y =>
    (if m.n < N then k.write { m with y := y } z.1 else .pure z.1).map fun T => (y, T, z.2)
  lost z := z.1.2
def boxer (new : Bool) (n : ℕ) (k : Supply D G) : Keeper G (Written × (ℕ × Blocks) × Blocks) where
  read s z := (z.1.1 s).elim ((z.2.1.2 s).elim ((asked s z.2.2).map fun r => (r.1, z.1, z.2.1, r.2)) fun b => .pure (b, z))
    fun b => .pure (b, z)
  lead m z := if m.n = n then (Maj.Com.late m.K m.made).bind fun y => if z.2.1.1 < 1 then (unif Block).map fun b =>
      (y, z.1, (z.2.1.1 + 1, if new then Function.update z.2.1.2 (some (k.total { m with y := y })) (some b) else z.2.1.2), z.2.2)
      else .pure (y, z)
    else (if m.n < n then k.write m z.1 else .pure z.1).map fun T => (m.y, T, z.2)
  lost z := z.1.2
variable (n : ℕ)
def kept (anew : ℕ → Prop) (N : ℕ) (μ : Drawing) (k : Supply D G) : ℝ≥0∞ :=
  played D name gate K ρ A (keeper anew N k) μ (k.first, fun _ => none)
def boxed (new : Bool) (k : Supply D G) : ℝ≥0∞ :=
  played D name gate K ρ A (boxer new n k) (loosely n) (k.first, (0, fun _ => none), fun _ => none)
end MoulinUnaided.Whole.CrsLayer.Chain
