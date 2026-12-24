import Rime.Estimates.Repair.Proof.KeyGeneration.CountRun
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem cost_alone {Q α : Type} {R : Q → Type} {p : Prog Q R α} {n : ℕ} (h : Cost p n) : Cost (alone p) n :=
  (cost_via (k := 1) h fun z => cost_call (Sum.inl z : Q ⊕ Empty)).le (by omega)
theorem le_work {a : ℕ} (h : a ≤ 200 * (G.width + 1) ^ 2) : a ≤ work G w := h.trans (Nat.le_add_right _ _)
theorem cost_serve (fit : Fit T C' ld w) (r : ℕ) (x : Call T) (s : Up T) : Cost (serve C' ld r x s) (work G w) := by
  have z := Nat.zero_le (work G w)
  cases x with
  | ora z => exact (cost_map _ (cost_call _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  | name p => exact (cost_pure _).le z
  | start i =>
    rw [serve]; split
    · exact (cost_ite (cost_map _ (cost_upStart ..)) (cost_pure _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
    · exact (cost_pure _).le z
  | step m r =>
    rw [serve]; split
    · exact (cost_bind (cost_run (cost_upStep ..)) fun o => cost_map _ (cost_elim (cost_run (cost_upSpill ..)) fun _ => cost_pure _)).le
        (le_work (by simp only [Nat.max_zero, sq]; nlinarith [G.width.zero_le]))
    · exact (cost_pure _).le z
  | recover i r =>
    rw [serve]; split
    · exact (cost_ite (cost_bind (cost_run (cost_upRecover ..)) fun o => cost_map _ (cost_elim (cost_run (cost_text (cost_opened ..))) fun _ => cost_pure _))
        (cost_pure _)).le (le_work (by simp only [Nat.max_zero, sq]; nlinarith [G.width.zero_le]))
    · exact (cost_pure _).le z
  | request n l x =>
    rw [serve]; split
    · exact (cost_map _ (cost_via (k := 1) (n := 1 * w) (cost_via (fit.work ..).1 (cost_held _)) fun _ => cost_call (Op.pub _))).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
    · exact (cost_map _ (cost_call _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
    · exact (cost_pure _).le z
  | away i x => exact (cost_ite (cost_map _ (cost_text (cost_away ..))) (cost_pure _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  | spare n o q => exact (cost_pure _).le z
  | adopt r' q l =>
    rw [serve]; split
    · split
      · next h =>
        exact (cost_map _ (cost_run (cost_adopt _ _ _ _ (h.2.trans (Nat.mul_le_mul_right _ n_le))))).le
          (le_work (by simp only [sq]; nlinarith [G.width.zero_le]))
      · exact (cost_pure _).le z
    · exact (cost_pure _).le z
theorem upper_profile (r : ℕ) : (upper C' ld T r).Profile Call.isOra Op.isOra id := by
  intro x s o
  cases x
  case ora z => exact ⟨call (Sum.inl (Op.pub z)), rfl, fun _ => weigh_below rfl le_rfl⟩
  all_goals cases o
theorem upper_steps (fit : Fit T C' ld w) (r : ℕ) :
    (upper C' ld T r).Steps Call.isOra (fun _ => true) (fun _ => True) (work G w) := by
  refine ⟨fun _ => spends_of (cost_alone ?_) (leaves_true _), fun x s _ _ => spends_of (cost_alone (cost_serve fit r x s)) (leaves_true _),
    fun a (s : Up T) _ => cost_alone ?_⟩
  · refine (cost_bind (cost_each fun _ => cost_ite (cost_run (cost_text (cost_H _))) (cost_pure _)) fun _ => cost_pure _).le ?_
    have := n_le (G := G); exact le_work (by simp only [Nat.max_zero]; nlinarith)
  · apply cost_run; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece .. | exact cost_seedId ..
        | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
        | exact cost_claim .. | exact cost_pure _ | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
        | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
        | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
        | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_text | apply costO_mapM
        | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
        | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
      | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
      | intro _ | dsimp only | split
    first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega)
theorem counts : Counts := fun _ _ _ _ _ r fit => ⟨upper_profile r, upper_steps fit r⟩
end Rime.Estimates.Repair.Still.Keygen
