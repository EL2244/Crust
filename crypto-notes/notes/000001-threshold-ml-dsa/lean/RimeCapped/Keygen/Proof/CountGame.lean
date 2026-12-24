import RimeCapped.Keygen.Proof.CountText
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {Q : Type} {R : Q → Type}
theorem cost_inst (p : Description G) (x : Key) (i : Party G) (a : Keygen.Run G) (r : Reply G) :
    CostO (a.step (T := T) p x i r) (G.width * G.width + 160 * G.width + 20) := by
  cases a <;> cases r <;> first | exact costO_failure.le (Nat.zero_le _) | skip
  all_goals
    rw [Run.step]; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
        | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
        | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _
        | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim
        | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite
        | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all
        | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
        | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
      | exact costO_failure.le (Nat.zero_le _) | intro _ | dsimp only | split
    first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_spill (i : Party G) (a : Keygen.Run G) (r : Reply G) : CostO (a.spill (T := T) i r) (4 * G.width + 8) := by
  cases a <;> cases r <;> first | exact (costO_pure _).le (Nat.zero_le _) | skip
  all_goals
    rw [Run.spill]; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
        | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact costO_pure _ | exact costO_failure
        | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
        | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
        | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
        | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
        | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
        | apply len_zip | apply len_filter
      | intro _ | dsimp only | split
    first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_opened (p : Description G) (x : Key) (i : Party G) (r : RecoveryData G) : CostO (unboxed (T := T) p x i r) (G.width + 6) := by
  unfold unboxed; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_pointOf {hash : Bytes → Prog Q R Out} (h : ∀ y, Cost (hash y) 1) (k : PK) (msg y : Bytes) :
    Cost (pointOf hash k msg y) 7 := by
  unfold pointOf verify recompute digest; apply Cost.le
  repeat' first
    | with_reducible first
      | exact h _ | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM
      | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
      | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_verdict {hash : Bytes → Prog Q R Out} (h : ∀ y, Cost (hash y) 1) (c : Win T) (k : PK) (l : Party G → T.Record)
    (ctx M a : Bytes) : Cost (verdict T c hash k l ctx M a) 14 :=
  (cost_bind (cost_pointOf h ..) fun _ => cost_pure _).le (by omega)
theorem cost_held (a : Held G) (x : Ask G T.P) : Cost (a.answer (T := T) x) 1 := by
  cases x <;> first | exact cost_call _ | exact (cost_pure _).le (Nat.zero_le _)
theorem cost_answer (fit : Fit T C' ld w) (x : Call T) (s : State T) :
    Cost (Keygen.answer x s) (100 * (G.width + 1) ^ 2 + w) := by
  have z : 0 ≤ 100 * (G.width + 1) ^ 2 + w := Nat.zero_le _
  cases x with
  | ora z => exact (cost_map _ (cost_call _)).le (by simp only [sq]; nlinarith)
  | name p => exact (cost_pure _).le z
  | start i =>
    rw [Keygen.answer]; split
    · exact (cost_ite (cost_map _ (cost_start ..)) (cost_pure _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega))
    · exact (cost_pure _).le z
  | step m r =>
    rw [Keygen.answer]; split
    · exact (cost_bind (cost_run (cost_inst ..)) fun o => cost_map _ (cost_elim (cost_run (cost_spill ..)) fun _ => cost_pure _)).le
        (by simp only [Nat.max_zero, sq]; nlinarith [G.width.zero_le, w.zero_le])
    · exact (cost_pure _).le z
  | recover i r =>
    rw [Keygen.answer]; split
    · exact (cost_ite (cost_bind (cost_run (cost_recover ..)) fun o => cost_map _ (cost_elim (cost_run (cost_opened ..)) fun _ => cost_pure _))
        (cost_pure _)).le (by simp only [Nat.max_zero, sq]; nlinarith [G.width.zero_le, w.zero_le])
    · exact (cost_pure _).le z
  | request n x =>
    rw [Keygen.answer]; split
    · exact (cost_map _ (cost_via (fit.work ..).1 (cost_held _))).le (by omega)
    · exact (cost_pure _).le z
  | away i x => exact (cost_ite (cost_map _ (cost_away ..)) (cost_pure _)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega))
def ending (T : Signer G) (c : Win T) (f : Forgery G) (s : State T) : X T Bool := s.description.elim (pure false) fun p => do
  (← (check p f.recoveryData).run).elim (pure false) fun g =>
    verdict T c (fun y => call (Ora.f y)) g.pk (under s.records g.gid) f.ctx f.msg f.sig
theorem game_last (c : Win T) (f : Forgery G) (s : State T) : (game T c).last f s = Hop.lower (ending T c f s) := rfl
theorem cost_ending (c : Win T) (f : Forgery G) (s : State T) : Cost (ending T c f s) (G.width + 18) :=
  (cost_elim (cost_pure _) fun _ => cost_bind (cost_check ..) fun _ =>
    cost_elim (cost_pure _) fun _ => cost_verdict (fun _ => cost_call _) ..).le (by omega)
end RimeCapped.Keygen.Hops
