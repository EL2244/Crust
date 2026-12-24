import Rime.Estimates.Repair.Proof.ExpandA.Spec
import Rime.Estimates.Repair.Proof.Guarded.Spec
/-! # Suites 7 and 11: both hashes, for the signer with checks against faults -/
open Rime.Estimates.Bound Rime.Estimates.Repair.Strict
noncomputable section
namespace Rime.Estimates.Repair.Join
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
variable (p : Wide.Route)
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
def restFlags (weak : Bool) (B : Dealt.Input (Masked.setting ρ W) →
    Prog (Dealt.Call (Strict.Masked.signer ρ W)) Dealt.Call.Reply Dealt.Output) (v : Gains) (N : ℕ) : ℝ :=
  Wide.restFlags C' x weak ((laxFlags ρ W).run B) v N + Strict.plain v (Rest.Share.work ρ) N
def termsFlags (ld : Fin ρ.n) := Wide.whole p (Strict.Masked.signer ρ W) (Rest.Share.work ρ) C' ld (restFlags C' x)
def RowsFlags (ld : Fin ρ.n) (r : ℕ) : Prop :=
  let T := Strict.Masked.signer ρ W; let w := Rest.Share.work ρ; let D := Wide.planted p T C' ld r; let Y := laxFlags ρ W
  let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  let F := Rest.Core.Many.frame ρ W x.tries; let k := p.width (Masked.setting ρ W)
  let own (n : ℕ) := Wide.atop p (Masked.setting ρ W) w 2 (2 * (16 + (ρ.n + 2) * (w + 3 * ((ρ.K + 1) * n))))
  (∀ weak, Solver (D.comp (Y.comp (X.comp (L.comp (J.comp (Rest.Core.toGrid F (.claim weak))))))) Wide.mark (fun _ => false)
    (fun A => (Rest.Core.toGrid F (.claim weak)).run (J.run (L.run (X.run (Y.run (D.run A))))))
    (fun s => (Wide.stored p s.1, (), (), s.2.2.2.1.cells, (), s.2.2.2.2.2.g, s.2.2.2.2.2.set))
    (fun d => p.fits ld d.1.1 ∧ Bound.Cells W.qC d.2.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2.2) k (own (9 * (x.tries + 1))) True p.codes) ∧
  Solver (D.comp (Y.comp (X.comp (L.comp (J.comp (Rest.Core.toSis F)))))) Wide.mark (fun _ => true)
    (fun A => (Rest.Core.toSis F).run (J.run (L.run (X.run (Y.run (D.run A))))))
    (fun s => (Wide.stored p s.1, (), (), s.2.2.2.1.cells, (), s.2.2.2.2.2.g, s.2.2.2.2.2.set))
    (fun d => p.fits ld d.1.1 ∧ Bound.Cells W.qC d.2.2.2.1 ∧ Written F.na d.2.2.2.2.2) k (own (16 * (x.tries + 1))) True p.codes ∧
  Wide.Msis p T w C' ld r
end

def again {G : Setting} {T : Signer G} {L : Type} {e : L} {st} (C : Whole.Coding T) : Whole.Coding (T.redo L e st) :=
  ⟨C.w, C.input, C.sized, C.read, C.pack, C.L⟩
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun ρ W C' ld x => ∀ w A v N, Whole.Wired w "rime/flags-65/" → P (Wide.Ask.isOra Whole.Ask.isOra) A v →
    Sends (Wide.Ask.isOra Whole.Ask.isOra) A N → Wide.UnderBoth (T := Strict.Masked.signer ρ W) (again (Whole.codeFlags w))
      (Rest.Share.work ρ) Recorded.Released (termsFlags p C' x ld) (Wide.zero ρ) A v N
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Rows : Prop := EachFlags fun ρ W C' ld x => Wide.Forger (Strict.Masked.signer ρ W) (Rest.Share.work ρ) ∧
  ∀ r, Wide.RowsKey (Strict.Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧ RowsFlags p C' x ld r
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Rows p ∧ Wide.Host ∧ Wide.Lifts ∧ Whole.Met
def Claims : Prop := Through Wide.tested
end Rime.Estimates.Repair.Join
