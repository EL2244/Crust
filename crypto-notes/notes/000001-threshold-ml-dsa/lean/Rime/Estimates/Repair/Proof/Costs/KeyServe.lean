import Rime.Estimates.Repair.Proof.Costs.KeyLight
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Still.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {cost : T.Req → ℕ} {α : Type} {wd : ℕ}
def still (wd : ℕ) (cost : T.Req → ℕ) : Still.Call T → ℕ
  | .ora _ => wd | .name _ | .spare .. => 0 | .start _ | .step .. => keyed G
  | .recover .. => (70 * G.width + 23) * wd | .request _ _ y => cost y | .away .. => 7 * wd
  | .adopt _ _ l => (min l.length (G.n * G.width) + 68 * G.width + 11) * wd
theorem weighs_keyed (hw : 1 ≤ wd ∧ wd ≤ G.width + 2) {p : Mid T α} {n : ℕ} (h : Cost p n)
    (l : n ≤ 7 * G.width ^ 2 + 94 * G.width + 39) : Weighs (weight wd) p (keyed G) :=
  (weighs_of_calls h (weight_le (by omega))).mono (by rw [keyed, Nat.mul_comm]; exact Nat.mul_le_mul_right _ l)
theorem weighs_step (a : Held G) {p : Prog (Ask G T.P) (Ask.Reply T.A) α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Weighs (weight wd) ((p.via (a.answer (T := T))).via pub) n := by
  have u : Weighs (fun _ => 1) p n := by simpa using weighs_of_calls (k := 1) h fun _ => le_rfl
  refine (u.via (ω' := fun z : Ora T => weight wd (.pub z)) fun x => ?_).via fun z => weighs_call _ le_rfl
  cases x
  exacts [weighs_call _ le_rfl, weighs_call _ le_rfl, trivial, trivial]
theorem weighs_serve (hw : 1 ≤ wd ∧ wd ≤ G.width + 2) (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
    (x : Still.Call T) (s : Up T) : Weighs (weight wd) (serve C' ld r x s) (still wd cost x) := by
  cases x with
  | ora z => exact Weighs.map _ (weighs_call _ (by cases z <;> simp only [weight, still] <;> omega))
  | name p => trivial
  | start i =>
    rw [serve]; split
    · exact weighs_keyed hw (cost_ite (cost_map _ (cost_upStart ..)) (cost_pure _)) (by rw [Nat.max_zero]; nlinarith [Nat.zero_le G.width])
    · trivial
  | step m x =>
    rw [serve]; split
    · exact weighs_keyed hw (cost_bind (cost_run (cost_upStep ..)) fun o => cost_map _ (cost_elim (cost_run (cost_upSpill ..)) fun _ => cost_pure _))
        (by simp only [Nat.max_zero, sq]; nlinarith [Nat.zero_le G.width])
    · trivial
  | recover i x =>
    rw [serve]; split
    · split_ifs
      · refine (Weighs.bind (m := (G.width + 6) * wd) (weighs_light hw.1 (cost_upRecover ..) (light_upRecover ..))
          fun o => Weighs.map _ ?_).mono (le_of_eq (by simp only [still]; ring))
        cases o
        · exact weighs_light hw.1 (cost_text (cost_opened ..)) (light_text (light_unboxed ..))
        · trivial
      · trivial
    · trivial
  | request n l y =>
    rw [serve]; split
    · rename_i g a h
      exact (weighs_step a (hc ..)).map _
    · exact Weighs.map _ (weighs_call _ (Nat.zero_le _))
    · trivial
  | away i x =>
    rw [serve]; split_ifs
    · exact (weighs_light hw.1 (cost_text (cost_away ..)) (light_text (light_away ..))).map _
    · trivial
  | spare n o q => trivial
  | adopt r' q l =>
    rw [serve]; split
    · split
      · next h => exact (weighs_light hw.1 (cost_run (cost_adopt _ _ _ _ (le_min le_rfl h.2))) (light_upAdopt ..)).map _
      · trivial
    · trivial
end Rime.Estimates.Repair.Costs
