import Rime.Mldsa87.Masked.Proof.Box.OneJoinBase
import Rime.Mldsa87.Proof.End.Faces.Top
import Rime.Mldsa87.Proof.End.Faces.UsualSpec
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.WideShape
import Rime.Mldsa87.Proof.KeyGeneration.ShellInvEval
import Rime.Mldsa87.Proof.KeyGeneration.ShellRunGo
import Rime.Mldsa87.Proof.KeyGeneration.ShellText
import Rime.Proof.HashBytes.Lift
import Rime.Proof.Oracle.Lifted.Base
open Common.Hop Rime.Whole
noncomputable section
namespace Rime.Mldsa87.Wide
section
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Tool
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem planted_coded : Coded mark Dealt.Call.isOra (plantedAns (T := T) C' ld) (width G) := fun Γ _ code => by
  obtain ⟨i, s⟩ := Sort.coded' T C' ld le_rfl Γ code
  refine ⟨codes (fun _ => code Full) (Sort.sideCode code), fun u => fun
    | .inl _, v => v | .inr z, v => i (fun x => u (.send (.ora (.h x)) nofun) rfl) z v, fun t x e => ?_⟩
  · have k := width_two G
    cases x with
    | x p =>
      refine .inr ?_
      unfold plantedAns; dsimp only; split_ifs
      exacts [trivial, ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun _ => trivial⟩⟩]
    | send c u =>
      cases c
      case ora z =>
        rw [planted_send]
        rcases s t.1 (.ora z) rfl with ⟨y, m, a, b, c⟩ | b
        · exact .inl ⟨y, m, a, by rw [b]; rfl, c⟩
        · exact .inr (Shape.right_map _ _ ▸ Last.ends_right (a := fun _ => false) b)
      all_goals cases e
theorem adds_planted (tl : Tools) (h : Keygen.Fit T C' ld w) (r : ℕ) :
    MaskedForm.Bound.Leads (planted T C' ld r) mark Dealt.Call.isOra stored (·.1.Fits ld) (max · (width G))
      (56 * (work G w * (work G w + width G + 1) + 1)) 1 (width G) True := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Shape.profiled tl G T C' ld w r h
  have c' := planted_steps 1 (fun _ => le_rfl) (streamed_all _) c
  rw [show 1 * 56 + 56 * (work G w * (work G w + width G + 1)) = 56 * (work G w * (work G w + width G + 1) + 1) by ring] at c'
  refine ⟨_, (Inv ·.1), planted_reads a, c', planted_steps 0 (fun _ => le_rfl) (streamed_below _) d, fun s => b s.1,
    fun _ => ⟨planted_coded, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.send (.ora (.s x)) nofun, rfl, rfl⟩
  | f y => exact ⟨.send (.ora (.f y)) nofun, rfl, rfl⟩
  | _ => cases hy
end
section
open Classical Function Shared.Games Shared.GamesRime Common Quantum
open Rime.Whole (moved moved_shadow moved_caps moved_plain)
variable {G : Setting} {T : Signer G} (C : Whole.Coding T)
theorem sort_typed (y : Bytes) : Plain (T := T) (.ora (C.sort y)) := fun _ e => by
  unfold Whole.Coding.sort at e; split_ifs at e with h _
  · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
  all_goals cases e
def pointTo : Ask (Bare C) → Ask (Plain (T := T))
  | .x p => .x p | .send (.hash (.o y)) _ => .send (.ora (C.sort y)) (sort_typed C y)
  | .send (.hash (.a rho)) h => (h rho rfl).elim | .send (.send x h) _ => .send x fun _ e => by subst e; exact h
def backFrom : (x : Ask (Bare C)) → (pointTo C x).Reply Call.Reply → x.Reply Whole.Ask.Reply
  | .x _, a => a | .send (.hash (.o _)) _, a => C.fill _ a 0 | .send (.hash (.a rho)) h, _ => (h rho rfl).elim
  | .send (.send ..) _, a => a
theorem pointTo_ora (x : Ask (Bare C)) : mark (pointTo C x) = hashes C x := by
  rcases x with p | ⟨(y | rho) | ⟨x, ok⟩, h⟩
  · rfl
  · rfl
  · exact (h rho rfl).elim
  · cases x <;> first | rfl | exact ok.elim
theorem run_read (A : Both C) (i) : (toWide C false).run A i = Whole.moved (pointTo C) (backFrom C) (A i) := by
  have (p : Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) (U) : Prod.fst <$> (p.serve (toWide C false).host () >>= fun r =>
      (toWide C false).last r.1 r.2).serve (keeps (toWide C false).ν) U = Whole.moved (pointTo C) (backFrom C) p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask x k ih =>
      rcases x with p | ⟨(y | rho) | x, h⟩
      case send.hash.a => exact (h rho rfl).elim
      all_goals exact congrArg _ (funext fun r => ih _)
  exact this _ _
theorem lifts_read : MaskedForm.Usual.Lifts := fun G T C => ⟨pointTo C, backFrom C, run_read C, fun A =>
  ⟨funext fun i => (moved_shadow ..).trans (run_read C A.shadow i).symm, fun q d h => ⟨fun c => ⟨c.1, fun i =>
    moved_caps _ _ (pointTo_ora C) (fun f => moved_plain _ _ (pointTo_ora C) f) _ (c.2 i)⟩, fun enc code e e' c => ⟨c.1, fun i =>
    moved_caps _ _ (pointTo_ora C) (fun f ⟨x, o, hf⟩ => ⟨pointTo C x, (pointTo_ora C x).trans o, by
      subst hf
      rcases x with p | ⟨(y | rho) | x, u⟩
      · exact congrArg _ (funext fun a => congrArg _ (e' p a))
      · exact congrArg _ (funext fun a => congrArg _ (e y u a))
      · exact (u rho rfl).elim
      · cases o⟩) _ (c.2 i)⟩⟩⟩⟩
end
end Rime.Mldsa87.Wide

namespace Rime.Mldsa87.MaskedForm.Usual
open Classical Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Bound
theorem rowsAt {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) : RowsAt C' ld x r := by
  have tl := tools; have ls := lasts
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have D := Wide.adds_planted tl h r
  refine ⟨fun weak => ?_, ?_, ?_, ?_⟩
  · refine ((Made.comp tl ls k' D (.comp tl ls k' (leads_sums C' k True) (.comp tl ls k'
      (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [Wide.atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' D (.comp tl ls k' (leads_sums C' k True) (.comp tl ls k'
      (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [Wide.atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' D (made_msis ls _ C' k (fun g a x y l => (h.work g a x y l).1) True)).mono
      (le_of_eq rfl) fun _ d => d.1).solver tl ls (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ (fun _ => k)
      fun _ _ => rfl
    simp only [max_self]; omega
  · refine second_end_of k D (leads_sums C' k True) (leads_many C' k True) ?_ ?_ ?_
    · simp only [id, max_self]; omega
    · simp only [id]; omega
    · simp only [Wide.atop, id, max_self, e, Core.Many.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
theorem claims : Claims := ⟨fun ρ h _ _ _ x f _ r => rowsAt (row_sizes ρ h).2.2 (fitMasked h f) x r, Wide.lifts_read⟩
end Rime.Mldsa87.MaskedForm.Usual
