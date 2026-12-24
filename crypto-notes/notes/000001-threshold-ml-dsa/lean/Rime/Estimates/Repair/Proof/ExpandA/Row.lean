import Rime.Estimates.Repair.Proof.Bound.RowLead
import Rime.Estimates.Repair.Proof.ExpandA.Shape
import Rime.Estimates.Repair.Proof.HashBytes.Row
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable (tl : Tools) (ls : Hop.Lasts)
theorem leads_mat {G : Setting} (T : Signer G) (j : ℕ) {ok} :
    Leads (toMat T) mark Call.isOra (fun _ => ()) (fun _ => True) (· + 1) 1 1 j False ok :=
  ⟨_, _, narrow_reads fun _ => rfl, narrow_steps _ _ fun _ _ => Bool.toNat_le _, narrow_steps _ _ fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩
include tl ls
theorem rowsKey (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G}
    {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c i j => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := euf G T C' ld w h
    refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (leads_mat T 2) (Made.comp tl ls one_le_two
      (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i 2))).mono (by simp; omega)
      fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim
    rw [tl.composes, tl.composes]
  · have b := (last G T c C' ld w (fun _ => true) h).2.1
    refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (leads_mat T 2) (Made.comp tl ls one_le_two
      (fits := fun _ => True) ⟨_, _, (last G T c C' ld w _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
      (made_last G.W.kem _ _ Caps.keys Caps.perKey i j 2))).mono ?_ fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim
    · have h3 : 3 ≤ work G w := by
        unfold Keygen.work Still.Keygen.work; have := Nat.one_le_pow 2 (G.width + 1) (by omega); omega
      have := Nat.mul_le_mul h3 (le_refl (work G w + 2))
      simp only [max_self]; omega
    · rw [tl.composes, tl.composes]
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (leads_mat T 2) (Made.comp tl ls one_le_two
      (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
      (made_pair G.W.kem _ j i 2))).mono (by simp; omega) fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim
    rw [Keygen.upper]; repeat rw [tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (leads_mat T 2) (Made.comp tl ls one_le_two
      (fits := (·.Fits ld)) ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, f, False.elim⟩
      (made_prf G.W.prf i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
      fun _ d => d.2.1).solver tl (fun A => ?_) rfl False.elim
    rw [Keygen.upper]; repeat rw [tl.composes]
theorem forger {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) : Forger T w := fun i => by
  refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (leads_mat T 2)
    (Whole.made_forger tl ls h i one_le_two)).mono (by simp; omega) fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim
  repeat rw [tl.composes]
variable {p : Route} (hp : p.Holds)
include hp
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis p T w C' ld r := by
  have k := hp.top.two G
  refine ((Made.comp tl ls (by omega) (leads_planted hp h r) (made_msis ls T C' k fun g a x y l => (h.work g a x y l).1)).mono
    (le_of_eq rfl) fun _ d => d.1).solver tl (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ fun _ => k
  simp only [max_self]; omega
theorem rowsFlags (sh : Shapes) {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Rest.Share.work ρ)) (x : Choice) (r : ℕ) : RowsFlags p C' ld x r := by
  have k := hp.top.two (Masked.setting ρ W); have k' : 1 ≤ p.width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls hp h r⟩
  · refine ((Made.comp tl ls k' (leads_planted hp h r) (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k' (leads_sums C' k)
      (.comp tl ls k' (leads_many sh C' k) (made_grid ls sh (Rest.Core.Many.frame ρ W x.tries) (.claim weak) k))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' (leads_planted hp h r) (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k' (leads_sums C' k)
      (.comp tl ls k' (leads_many sh C' k) (made_sis ls sh (Rest.Core.Many.frame ρ W x.tries) k))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem rows_of (sh : Shapes) (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape)
    (prf : PrfShape) : Rows p :=
  fun ρ h _ _ _ x f _ => ⟨forger tl ls (fitFlags h f), fun r =>
    ⟨rowsKey tl ls euf last kem prf (fitFlags h f) r, rowsFlags tl ls hp sh (row_sizes ρ h).2.2 (fitFlags h f) x r⟩⟩
end Rime.Estimates.Repair.Wide
