import Rime.Mldsa87.Masked.Proof.HashBytes.Top
import Rime.Mldsa87.Proof.End.Faces.Adds
import Rime.Mldsa87.Proof.End.Faces.WideSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide Rime.Mldsa87.End
open Rime.Mldsa87.MaskedForm.Bound (Written Four)
variable {ρ : Row} {W : World ρ.n}
theorem behind_end (w : Wire (Masked.setting ρ W)) (whole : Bool) {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Bound.Choice) (r : ℕ) {I' Q' α' U : Type} {R' : Q' → Type}
    {X : Layer In End.Hash (Bytes × Sig) I' R' α'} {o' : Q' → Bool} {dX : X.σ → U} {fX : U → Prop} {cX : ℕ → ℕ} {wX : ℕ}
    (m : Bound.Made X (fun _ => true) o' dX fX cX wX 2 False) (c1 : cX 1 = 2) (hw : wX ≤ 5)
    {G : KeyOnly → I' → Prog Q' R' α'} (eG : ∀ D, X.run D = G D) :
    Behind (code w) whole ((planted (Masked.signer ρ W) C' ld r).comp ((Share.toSums C').comp ((Core.Many.toIdeal C').comp
      ((Core.toMu (Core.Many.frame ρ W x.tries)).comp X)))) o'
      (fun A => G ((Core.toMu (Core.Many.frame ρ W x.tries)).run ((Core.Many.toIdeal C').run ((Share.toSums C').run
        ((planted (Masked.signer ρ W) C' ld r).run A)))))
      (fun s => (stored s.1, s.2.1.cells, (), (s.2.2.2.1.g, s.2.2.2.1.set), dX s.2.2.2.2))
      (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written (Core.Many.frame ρ W x.tries).na d.2.2.2.1 ∧ fX d.2.2.2.2)
      (width (Masked.setting ρ W))
      (Wide.atop (Masked.setting ρ W) (Share.work ρ) 2 (2 * Share.work ρ + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))) := by
  have tl := tools; have ls := lasts
  have k := Bound.two_le_width (Masked.setting ρ W)
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have t := (Bound.Made.comp tl ls one_le_two (Bound.leads_mu (Core.Many.frame ρ W x.tries) 2) m).mono
    (w' := 32 * (x.tries + 1) + 5) (fits' := fun d => Written (Core.Many.frame ρ W x.tries).na d.1 ∧ fX d.2)
    (by rw [c1]; simp only [Core.Many.frame, show max 1 2 = 2 from rfl]; omega) fun _ d => d
  refine Wide.behind (code w) whole tl ls ((Shaped.comp' tl ls one_le_two (leads_planted tl h r 2) (made_over
      (.comp tl ls one_le_two (Bound.leads_sums C' le_rfl False) (.comp tl ls one_le_two (Bound.leads_many C' le_rfl False) t)))).mono
    ?_ fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) (fun A => ?_) ?_
  · simp only [Wide.atop, id, c1, max_self, show max 1 2 = 2 from rfl]
    rw [e]
    omega
  · have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tl.composes A B C D E F G H J R R' R''
    rw [← eG]
    simp only [c]
    exact ((c (Core.Many.toIdeal C') ((Core.toMu (Core.Many.frame ρ W x.tries)).comp X) _).trans
      (c (Core.toMu (Core.Many.frame ρ W x.tries)) X _)).symm
  · simp only [id, c1]; omega
theorem endAt (w : Wire (Masked.setting ρ W)) (whole : Bool) {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Bound.Choice) (r : ℕ) : EndAt w whole C' ld x r := by
  unfold EndAt Four
  have tl := tools; have ls := lasts
  have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tl.composes A B C D E F G H J R R' R''
  refine ⟨behind_end w whole hK h x r (Bound.leads_digest 2).made rfl (by omega) run_renamer,
    behind_end w whole hK h x r (G := fun D => fillLow (rename D)) ((Bound.Made.comp tl ls one_le_two (Bound.leads_digest 2)
      (Bound.leads_filling 2).made).mono le_rfl fun _ d => d.1) rfl (by simp) fun D => by rw [c, run_filling, run_renamer],
    behind_end w whole hK h x r (G := fun D => judge id (rename D)) ((Bound.Made.comp tl ls one_le_two (Bound.leads_digest 2)
      (Bound.made_judging id 2)).mono le_rfl fun _ d => d.1) rfl (by simp) fun D => by rw [c, run_judging, run_renamer],
    behind_end w whole hK h x r (G := fun D => judge shownHigh (fillLow (rename D))) ((Bound.Made.comp tl ls one_le_two
      (Bound.leads_digest 2) (.comp tl ls one_le_two (Bound.leads_filling 2) (Bound.made_judging shownHigh 2))).mono le_rfl
      fun _ d => d.1) rfl (by simp) fun D => by rw [c, c, run_judging, run_filling, run_renamer]⟩
theorem endRows : EndRows := fun ρ h _ _ _ x f _ w whole _ r =>
  endAt w whole (Bound.row_sizes ρ h).2.2 (Bound.fitMasked h f) x r
end Rime.Mldsa87.MaskedForm.Joined
