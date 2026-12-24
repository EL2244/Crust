import Rime.Proof.Costs.Join
import Rime.Proof.Costs.Key
import Rime.Proof.Costs.SessLate
import Rime.Proof.Costs.StepMask
import Rime.Proof.Costs.StepOpen
import Rime.Proof.Costs.Sums
import Rime.Proof.End.Faces.CountSpec
import Rime.Proof.End.Mu
open Rime.Constants
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound Rime.End
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem Covered.compAt {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c' n n'} (k : ℕ)
    (h : Covered L o o' c n) (h' : Covered L' o' o'' c' n') (hk : c' 1 ≤ k) (one : 1 ≤ k) :
    Covered (L.comp L') o o'' (fun j => c (c' j)) (k * n + n') :=
  ⟨profile_comp h.1 h'.1, (free_comp h.2 (rate_of h'.1 hk one) (by rw [low_every]; exact h'.2)).mono le_rfl⟩
theorem Covered.mono {L : Layer I R α I' R' α'} {o o' c n n'} (h : Covered L o o' c n) (l : n ≤ n') : Covered L o o' c n' :=
  ⟨h.1, h.2.mono l⟩
theorem paid_mu (F : Core.Frame) :
    Covered (Core.toMu F) Core.Call.isOra (fun _ => true) id (16 * ((F.tries + 1) * F.na) + 16) := by
  refine ⟨profile_of (Core.reads_mu F), fun _ => True, left F (16 * (F.tries + 1)), fun i => ⟨trivial, ?_⟩, fun x s m h _ => ?_,
    fun a s _ => Law.calls_mono (Core.last_mu F a s) (by unfold left; omega)⟩
  · simp [left, Nat.mul_assoc]
  · exact spends_through _ (fun _ => Hop.calls_one _) (fun _ _ _ u v => ⟨trivial, u.2.trans v⟩)
      ((answer_left F .called _ (by simp only [Core.Write.cost]; omega) x s m h).imp fun _ _ u => ⟨trivial, u⟩)
theorem paid_renamer : Covered renamer (fun _ => true) (fun _ => true) (2 * ·) 1 :=
  ⟨profile_of reads_renamer, fun _ => True, fun _ => 0, fun _ => ⟨le_rfl, fun _ => ⟨trivial, Nat.zero_le _⟩⟩,
    fun _ _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩
theorem paid_filling : Covered filling (fun _ => true) (fun _ => true) id 0 :=
  ⟨profile_of reads_filling, free_of_steps (steps_filling _)⟩
theorem paid_judging (f) : Covered (judging f) (fun _ => true) (fun _ => false) (fun _ => 1) 4 :=
  ⟨profile_of (reads_judging f), fun _ => True, fun _ => 4, fun _ _ _ => ⟨trivial, le_rfl⟩, fun _ _ _ h => (h rfl).elim,
    fun a s _ => (steps_judging f _).last a s trivial⟩
theorem endSpent_of {G : Setting} {T : Signer G} {C' ld w r} {cost : T.Req → ℕ} (fit : Keygen.Fit T C' ld w)
    (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x)) (F : Core.Frame)
    {L : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output I' R' α'}
    {J : Layer I' R' α' (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)} {o v}
    (hL : Covered L Dealt.Call.isOra o (max · 2) (G.W.qOff + 3 * v * G.W.qC)) (hJ : Covered J o Core.Call.isOra id 0) :
    EndSpent C' ld r cost F L J (total G 2 2 (2 * v) (32 * ((F.tries + 1) * F.na) + 21)) := by
  have e : 2 * (G.W.qOff + 3 * v * G.W.qC) + (2 * 0 + (2 * (16 * ((F.tries + 1) * F.na) + 16) + 5)) ≤
      2 * G.W.qOff + 3 * (2 * v) * G.W.qC + (32 * ((F.tries + 1) * F.na) + 21) + 16 := le_of_eq (by ring)
  have u {A B C : Type} {S : B → Type} {X : Layer In Hash (Bytes × Sig) A S C} {o' c} (h : Covered X (fun _ => true) o' c 5)
      (two : c 1 = 2) : Spent C' ld r cost ((toDealt T C' ld r).comp (L.comp (J.comp ((Core.toMu F).comp X)))) o'
        (total G 2 2 (2 * v) (32 * ((F.tries + 1) * F.na) + 21)) :=
    spent keyOwn fit hc (hL.compAt 2 (hJ.compAt 2 ((paid_mu F).compAt 2 h two.le one_le_two) two.le one_le_two) two.le one_le_two)
      (max_le two.le le_rfl) one_le_two e
  exact ⟨u (paid_renamer.mono (by omega)) rfl, u ((paid_renamer.comp paid_filling le_rfl).mono (by omega)) rfl,
    u (paid_renamer.comp (paid_judging id) le_rfl) rfl,
    u (paid_renamer.comp (paid_filling.comp (paid_judging shownHigh) le_rfl) le_rfl) rfl⟩
theorem endOwnOpen : EndOwnOpen := fun ℓ h W C' _ x f _ _ =>
  have J : Covered (Core.Single.toIdeal ℓ W mark) _ _ id 0 := ⟨profile_of (Core.passing.1 ℓ W mark).1, boxFree.1 ℓ W mark⟩
  have hc g a room y l := (openSettles ℓ W g a room y l).1
  ⟨endSpent_of (fitOpen h f) hc (Core.Single.frame ℓ W (leastM ℓ) x.tries) ⟨profile_of (Sess.triesShape ℓ W C').1, (triesFree ℓ W C').1⟩ J,
    endSpent_of (fitOpen h f) hc (Core.Single.frame ℓ W (leastM ℓ) x.tries) ⟨profile_of (Lists.shape ℓ W C').1, (triesFree ℓ W C').2⟩ J⟩
theorem endOwnMasked : EndOwnMasked := fun ρ h W C' _ x f _ _ =>
  endSpent_of (fitMasked h f) (fun g a room y l => (maskedSettles ρ W g a room y l).1) (Core.Many.frame ρ W x.tries)
    ⟨profile_of (Share.shape ρ W C').1, sumsFree ρ W C'⟩ ⟨profile_of (Core.passing.2 ρ W C').1, boxFree.2.1 ρ W C'⟩
theorem endSizes : EndSizes := by
  have l : ∀ ℓ ∈ lines, ℓ.n + ℓ.n.choose (ℓ.t - 1) ≤ 15 ∧ ℓ.K ≤ 125 ∧ ℓ.n ≤ 5 := by decide
  have r : ∀ ρ ∈ allowed, ρ.n + ρ.n.choose (ρ.t - 1) ≤ 15 ∧ ρ.K ≤ 250 ∧ ρ.n ≤ 5 := by decide +kernel
  refine ⟨fun ℓ h W a b c => ?_, fun ρ h W a b c => ?_⟩
  · obtain ⟨x, y, z⟩ := l ℓ h
    have k := keyed_le (Open.setting ℓ W) x
    simp only [total, a, b, c, Sess.work]; omega
  · obtain ⟨x, y, z⟩ := r ρ h
    have k := keyed_le (Masked.setting ρ W) x
    have w : Share.work ρ ≤ 34 * 251 := Nat.mul_le_mul (by omega) (by omega)
    simp only [total, a, b, c]; omega
theorem endNeeded : EndNeeded := fun tr y h e => by
  have : Law.Calls (fun _ => true) (End.up (renamed tr y)) 1 := Law.calls_map.1 e
  rw [renamed, if_pos h] at this
  exact absurd (this.2 0).1 (by simp)
theorem endClaims : EndClaims := ⟨endOwnOpen, endOwnMasked, endSizes, endNeeded⟩
end Rime.Costs
