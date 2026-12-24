import Rime.Estimates.Proof.Costs.Sums
import Rime.Estimates.Repair.Proof.Costs.Join
import Rime.Estimates.Repair.Proof.Costs.KeyOwn
import Rime.Estimates.Repair.Proof.Costs.Shown
import Rime.Estimates.Repair.Proof.Costs.StepMask
import Rime.Estimates.Repair.Proof.End.Spec
import Rime.Estimates.Repair.Proof.Stock.ForgeMu
open Common.Hop Rime.Estimates.Costs Rime.Estimates.Repair.Costs
noncomputable section
namespace Rime.Estimates.Repair.End
open Rime.Estimates.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.End Rime.Tool
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem compAt {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c' n n'} (k : ℕ)
    (h : Costs.Covered L o o' c n) (h' : Costs.Covered L' o' o'' c' n') (hk : c' 1 ≤ k) (one : 1 ≤ k) :
    Costs.Covered (L.comp L') o o'' (fun j => c (c' j)) (k * n + n') :=
  ⟨profile_comp h.1 h'.1, (free_comp h.2 (rate_of h'.1 hk one) (by rw [low_every]; exact h'.2)).mono le_rfl⟩
theorem rich_two {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {g n n'}
    (f : Rich L o a g n) (rt : Rate L' o' a c 2) (f' : Free L' o' (Costs.low c) n') : Rich (L.comp L') o c g (2 * n + n') := by
  obtain ⟨Inv, Φ, u, w⟩ := f; obtain ⟨Inv', Φ', u'⟩ := f'
  have h x s m (hx : ¬ o x) (hs : Inv s.1 ∧ Inv' s.2) : Law.Spends c ((L.comp L').host x s) (2 * Φ s.1 + Φ' s.2 + m) fun y r =>
      (Inv y.2.1 ∧ Inv' y.2.2) ∧ 2 * Φ y.2.1 + Φ' y.2.2 + g x y.1 + m ≤ r :=
    Law.spends_map.2 ((spends_inner (d := m) rt u' (w x s.1 0 hx hs.1) hs.2 (by simp)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := v.2; dsimp only; omega⟩)
  refine ⟨fun s => Inv s.1 ∧ Inv' s.2, fun s => 2 * Φ s.1 + Φ' s.2, ⟨fun i => ?_, fun x s m hx hs => (h x s m hx hs).imp fun _ _ e =>
    ⟨e.1, by have := e.2; omega⟩, fun b s hs => ?_⟩, h⟩
  · refine Law.spends_bind.2 (spends_right (Pass.spends_up (u'.first i) (Nat.le_add_left ..) fun y m m' h e => ?_))
    exact Law.spends_map.2 ((spends_inner (d := 0) rt u' (u.first y.1) h.1 (by omega)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := v.2; dsimp only; omega⟩)
  · exact Law.calls_bind.2 ((spends_inner (d := 0) rt u' (Law.calls_iff.1 (u.last b s.1 hs.1)) hs.2 (by simp)).imp
      fun r m ⟨j, _, h, e⟩ => Made.calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (u'.last r.1 r.2 h) (by omega)))))
theorem paid_mu (F : Rest.Core.Frame) :
    Costs.Covered (Rest.Core.toMu F) Rest.Core.Call.isOra (fun _ => true) id (16 * ((F.tries + 1) * F.na) + 16) := by
  refine ⟨profile_of (Rest.Core.reads_mu F), fun _ => True, Costs.left F (16 * (F.tries + 1)), fun i _ _ => ⟨trivial, ?_⟩, fun x s m h _ => ?_,
    fun a s _ => Law.calls_mono (Rest.Core.last_mu F a s) (by unfold Costs.left; omega)⟩
  · simp [Costs.left, Nat.mul_assoc]
  · exact spends_through _ (fun _ => calls_one _) (fun _ _ _ u v => ⟨trivial, u.2.trans v⟩)
      ((answer_left F .called _ (by simp only [Rest.Core.Write.cost]; omega) x s m h).imp fun _ _ u => ⟨trivial, u⟩)
theorem paid_renamer : Costs.Covered renamer (fun _ => true) (fun _ => true) (2 * ·) 1 :=
  ⟨profile_of reads_renamer, fun _ => True, fun _ => 0, fun _ => ⟨le_rfl, fun _ => ⟨trivial, Nat.zero_le _⟩⟩,
    fun _ _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩
theorem paid_filling : Costs.Covered filling (fun _ => true) (fun _ => true) id 0 :=
  ⟨profile_of reads_filling, free_of_steps (steps_filling _)⟩
theorem paid_judging (f) : Costs.Covered (judging f) (fun _ => true) (fun _ => false) (fun _ => 1) 4 :=
  ⟨profile_of (reads_judging f), fun _ => True, fun _ => 4, fun _ _ _ => ⟨trivial, le_rfl⟩, fun _ _ _ h => (h rfl).elim,
    fun a s _ => (steps_judging f _).last a s trivial⟩
variable [Caps]
theorem own {π : Bound.Route} (wd : Weighed π) : Own π := fun ρ h W C' ld x f _ r => by
  intro G v F
  have J : Costs.Covered (Rest.Core.Many.toIdeal C') _ _ id 0 := ⟨profile_of (Rest.Core.passing ρ W C').1, boxFree.1 ρ W C'⟩
  have u {A B C : Type} {S : B → Type} {X : Layer In Hash (Bytes × Sig) A S C} {o' c n} (h : Costs.Covered X (fun _ => true) o' c n)
      (two : c 1 = 2) (five : n ≤ 5) : Spent π C' ld r costFlags ((π.S.toDealt (Masked.signer ρ W) C' ld r).comp
        ((Shown.toShown C').comp ((Rest.Share.toSums C').comp ((Rest.Core.Many.toIdeal C').comp ((Rest.Core.toMu F).comp X))))) o'
        (total G 2 (2 * v) (W.qOff + 32 * ((x.tries + 1) * F.na) + 39)) := by
    have b := compAt 2 J (compAt 2 (paid_mu F) h two.le one_le_two) two.le one_le_two
    have e := profile_comp (profile_of (Rest.Share.shape ρ W C').1) b.1
    obtain ⟨Inv, Φ, a⟩ := shownAided ρ W C'
    refine spent (keyOwn wd) (stepsFlags ρ W) ⟨profile_comp (profile_of (Shown.reads C')) e,
      aided_comp a (rate_of e (by simp only [id, two]; omega) one_le_two) (fun x r hx => ?_) ((low_every o').symm ▸
        rich_two (sumsRich ρ W C') (rate_of b.1 two.le one_le_two) ((low_every o').symm ▸ b.2))⟩
      (by simp only [id, two]; omega) one_le_two ?_
    · cases x <;> first | rfl | cases hx
    · change _ ≤ W.qOff + 2 * v * W.qC + _
      simp only [F, v, Rest.Core.Many.frame]; nlinarith
  exact ⟨u paid_renamer rfl (by omega), u (paid_renamer.comp paid_filling le_rfl) rfl (by omega),
    u (paid_renamer.comp (paid_judging id) le_rfl) rfl le_rfl,
    u (paid_renamer.comp (paid_filling.comp (paid_judging shownHigh) le_rfl) le_rfl) rfl le_rfl⟩
omit [Caps] in
theorem sizes : Sizes := fun ρ ⟨x, y, z⟩ W a b c => by
  have wd : (Masked.setting ρ W).width ≤ 220 := by
    have := parts_length (Masked.setting ρ W); unfold Setting.width; simp only [Masked.setting] at this ⊢; omega
  have k := keyed_le (Masked.setting ρ W) wd
  have w : Rest.Share.work ρ ≤ 44 * 1001 := Nat.mul_le_mul (by omega) (by omega)
  simp only [total, a, b, c]; omega
end Rime.Estimates.Repair.End
