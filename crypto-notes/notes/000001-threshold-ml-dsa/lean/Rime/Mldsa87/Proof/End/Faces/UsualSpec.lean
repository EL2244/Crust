import Rime.Mldsa87.Proof.End.Faces.Spec
import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Rime.Statement.LiftTrees
open Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Usual
open Classical Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Bound
open Rime.Mldsa87.Wide (Bare planted stored toWide hashes)
def RowsAt {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Share.work ρ; let D := planted T C' ld r; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := Wide.atop (Masked.setting ρ W) w 2 (w + 3 * ((ρ.K + 1) * n))
  (∀ weak, Solver (D.comp (L.comp (J.comp (Core.toKey F (.claim weak))))) Wide.mark (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written (8 * F.na) d.2.2.2) k (own (9 * (x.tries + 1))) True) ∧
  Solver (D.comp (L.comp (J.comp (Core.toSis F)))) Wide.mark (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (D.run A)))) (fun s => (stored s.1, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written F.na d.2.2.2) k (own (16 * (x.tries + 1))) True ∧
  Solver (D.comp (Sess.toMsis T C')) Wide.mark (fun _ => true) (fun A => (Sess.toMsis T C').run (D.run A))
    (fun s => (stored s.1, ())) (·.1.1.Fits ld) k (Wide.atop (Masked.setting ρ W) w 1 w) True ∧
  SecondEnd F D L J Wide.mark stored (·.cells) (·.1.Fits ld) (Bound.Cells W.qC) k
    (Wide.atop (Masked.setting ρ W) w 2 (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5))))
def Rows : Prop := Each fun _ _ C' ld x => ∀ r, RowsAt C' ld x r
def Lifts : Prop := ∀ G (T : Signer G) (C : Whole.Coding T), ∃ (pt : Wide.Ask (Bare C) → Wide.Ask (Wide.Plain (T := T)))
    (m : (x : Wide.Ask (Bare C)) → (pt x).Reply Call.Reply → x.Reply Whole.Ask.Reply),
  (∀ A i, (toWide C false).run A i = _root_.Rime.Whole.moved pt m (A i)) ∧
  ∀ A : _root_.Quantum.Attacker (Party G → Option G.W.identity.VK) (Wide.Ask (Bare C)) (Wide.Ask.Reply Whole.Ask.Reply) (Forgery G),
  let A' : _root_.Quantum.Attacker _ (Wide.Ask (Wide.Plain (T := T))) (Wide.Ask.Reply Call.Reply) (Forgery G) :=
    ⟨A.S, A.start, fun i => _root_.Rime.Whole.movedTree pt m (A.tree i)⟩
  A'.shadow = (toWide C false).run A.shadow ∧ ∀ q d h, (A.Caps (hashes C) 1 q d h → A'.Caps Wide.mark 1 q d h) ∧
    ∀ enc (code : (β : Type) → β → A.S.V), (∀ y u a, enc (.send (.hash (.o y)) u) (C.fill (C.sort y) a 0) = code _ a) →
      (∀ p a, enc (.x p) a = code _ a) → A.Usual (hashes C) enc q d h →
      A'.Usual Wide.mark (fun x => code (x.Reply Call.Reply)) q d h
def Claims : Prop := Rows ∧ Lifts
end Rime.Mldsa87.MaskedForm.Usual
