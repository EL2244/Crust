import Rime.Estimates.Proof.Guarded.Spec
import Rime.Estimates.Repair.Proof.Guarded.Signer
import Rime.Estimates.Repair.Proof.Statement
/-! # Suites 7 and 11: the bounds for the signer with checks against faults

The bounds of Proof.Statement, with the layer toLax after key generation and further terms in each run for a check
that fails on honest values. -/
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
export Rime.Estimates.Strict (plain)
/-- The layer toLax from the signer with checks against faults to the signer without them. -/
abbrev laxFlags (ρ : Row) (W : World ρ.n) :=
  toLax (Repair.Masked.signer ρ W) (Masked.Link ρ W × Dig) (⟨none, none⟩, 0) Masked.step
variable (p : Route)
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
def termsFlags (c : Win) (ld : Fin ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Bound.whole p (Masked.signer ρ W) (Rest.Share.work ρ) c C' ld A v N fun weak B v N =>
    masked C' x weak ((Shown.toShown C').run ((laxFlags ρ W).run B)) (v.under (max · 1) (8 * (N + 2))) N +
      plain v (Rest.Share.work ρ) N
def RowsFlags (ld : Fin ρ.n) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Rest.Share.work ρ; let D := p.S.toDealt T C' ld r; let Y := laxFlags ρ W
  let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  let F := Rest.Core.Many.frame ρ W x.tries; let k := p.width (Masked.setting ρ W)
  let own (n : ℕ) := atop p (Masked.setting ρ W) w 2 (2 * (16 + (ρ.n + 2) * (w + 3 * ((ρ.K + 1) * n))))
  (∀ weak, Solver (D.comp (Y.comp (X.comp (L.comp (J.comp (Rest.Core.toGrid F (.claim weak))))))) Call.isOra (fun _ => false)
    (fun A => (Rest.Core.toGrid F (.claim weak)).run (J.run (L.run (X.run (Y.run (D.run A))))))
    (fun s => (p.data T C' ld s.1.2.2, (), (), s.2.2.2.1.cells, (), s.2.2.2.2.2.g, s.2.2.2.2.2.set))
    (fun d => p.fits ld d.1 ∧ Bound.Cells W.qC d.2.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2.2) k (own (9 * (x.tries + 1))) True p.codes) ∧
  Solver (D.comp (Y.comp (X.comp (L.comp (J.comp (Rest.Core.toSis F)))))) Call.isOra (fun _ => true)
    (fun A => (Rest.Core.toSis F).run (J.run (L.run (X.run (Y.run (D.run A))))))
    (fun s => (p.data T C' ld s.1.2.2, (), (), s.2.2.2.1.cells, (), s.2.2.2.2.2.g, s.2.2.2.2.2.set))
    (fun d => p.fits ld d.1 ∧ Bound.Cells W.qC d.2.2.2.1 ∧ Written F.na d.2.2.2.2.2) k (own (16 * (x.tries + 1))) True p.codes ∧
  Msis p T w C' ld r
def UnderFlags (ld : Fin ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsFlags p C' x c ld A v N) ∧ (Recorded.game _ Recorded.Released).chance A ≤
    termsFlags p C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
end

def Bound : Prop :=
  EachFlags fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → UnderFlags p C' x ld A v N
def Counted : Prop := EachFlags fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  UnderFlags p C' x ld A (Gains.counted q) N
def Quantum : Prop := EachFlags fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h →
  Sends Call.isOra A.shadow N → UnderFlags p C' x ld A.shadow (Gains.quantum q d h) N
def Rows : Prop :=
  EachFlags fun ρ W C' ld x => ∀ r, RowsKey (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧ RowsFlags p C' x ld r
def Sides : Prop := EachFlags fun ρ W C' ld _ => ∀ r, AsksKey (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧
  FlatKey p (Masked.signer ρ W) C' ld r ∧ Flat (laxFlags ρ W).ν ∧ Flat (Shown.toShown C').ν ∧
  Flat (Rest.Share.toSums C').ν ∧ Flat (Rest.Core.Many.toIdeal C').ν
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Host ∧ Rows p ∧ Names ∧ Sides p
def Claims : Prop := Through Bound.tested
end Rime.Estimates.Repair.Strict
