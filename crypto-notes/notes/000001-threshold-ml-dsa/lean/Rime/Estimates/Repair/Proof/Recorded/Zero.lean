import Rime.Estimates.Proof.Recorded.Zero
import Rime.Estimates.Repair.Proof.Recorded.Dry
import Rime.Estimates.Repair.Proof.Recorded.Last
import Rime.Estimates.Repair.Proof.Work
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Masked (no_then no_each)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {Q α β : Type} {c : Q → Bool}

export Rime.Estimates.Recorded (step_le calls_digest calls_recompute calls_pointOf askF)
theorem calls_masked {ρ : Row} {W : World ρ.n} (g a room x l) :
    Law.Calls askF (Masked.step (ρ := ρ) (W := W) g a room x l) (16 * ρ.K + 12) :=
  Law.calls_mono (Masked.spared_step (e := 1) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ => calls_one _) g room x l) (by omega)
theorem calls_answer {w : ℕ} (h : ∀ g a room x l, Law.Calls askF (T.step g a room x l) w) (x : Call T) (s : State T)
    (hx : ¬ x.isOra) : Law.Calls isF (answer x s) w := by
  have dry {β γ : Type} {p : Y T β} (d : Dry p) (f : Option β → γ) : Law.Calls isF (f <$> p.run) w :=
    Law.calls_map.2 (Law.calls_mono d (Nat.zero_le _))
  have both {β γ δ : Type} {p : Y T β} {p' : Y T γ} (d : Dry p) (d' : Dry p') (e : β → Option γ) (f : Option β → Option γ → δ) :
      Law.Calls isF (p.run >>= fun o => f o <$> o.elim p'.run fun x => pure (e x)) w :=
    Law.calls_mono (calls_add (n := 0) (m := 0) d fun o => Law.calls_map.2 (by cases o; exacts [d', calls_pure _])) (Nat.zero_le _)
  cases x with
  | ora z => exact absurd rfl hx
  | name p => rw [answer.eq_def]; dsimp only; exact calls_pure _
  | start i => rw [answer.eq_def]; dsimp only; split; exacts [calls_ite (dry (dry_start ..) _) (calls_pure _), calls_pure _]
  | step m r => rw [answer.eq_def]; dsimp only; split; exacts [both (dry_step ..) (dry_spill ..) _ _, calls_pure _]
  | recover i r => rw [answer.eq_def]; dsimp only; split; exacts [calls_ite (both (dry_recover ..) (dry_unboxed ..) _ _) (calls_pure _), calls_pure _]
  | away i x => rw [answer.eq_def]; dsimp only; exact calls_ite (dry (dry_away ..) _) (calls_pure _)
  | request n l x =>
    rw [answer.eq_def]; dsimp only
    split
    · refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (h ..) fun y => ?_) (one_mul w).le)
      cases y <;> first | exact calls_pure _ | exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_pure _
  | publish k r q =>
    rw [answer.eq_def]; dsimp only; refine dry ?_ _
    repeat' first
      | with_reducible first
        | exact dry_check .. | exact dry_seatKem ..
        | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
        | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
      | intro _ | dsimp only | split
  | give n q ek =>
    rw [answer.eq_def]; dsimp only; split
    · split; exacts [dry (dry_give ..) _, calls_pure _]
    · exact calls_pure _
  | take k r q l =>
    rw [answer.eq_def]; dsimp only; refine dry ?_ _
    repeat' first
      | with_reducible first
        | exact dry_check .. | exact dry_seatKem .. | exact dry_offered .. | exact dry_tested .. | exact dry_lift_map _ (dry_rebox ..)
        | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
        | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
      | intro _ | dsimp only | split
  | reload k r q b =>
    rw [answer.eq_def]; dsimp only; refine dry ?_ _
    repeat' first
      | with_reducible first
        | exact dry_reopen .. | exact dry_lift_map _ (dry_load ..)
        | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
        | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
      | intro _ | dsimp only | split
  | other h w x => rw [answer.eq_def]; dsimp only; exact calls_ite (dry (dry_bind (dry_abroad _) fun _ => dry_work ..) _) (calls_pure _)
  | bare k x => rw [answer.eq_def]; dsimp only; exact Law.calls_map.2 (calls_ite (Law.calls_mono (dry_bare ..) (Nat.zero_le _)) (calls_pure _))
export Rime.Estimates.Recorded (calls_lower)

def naught (T : Signer G) (g : Group G) (_ : Log G) (f : Forgery G) : X T Bool := do
  (← pointOf fips g.pk (format f.ctx f.msg) f.first).elim (pure false) fun x => (fun o => decide (take 48 o = zero)) <$> fips x
theorem n_naught (g l f) : NoDraw (naught T g l f) :=
  noDraw_bind (noDraw_pointOf fips_noDraw ..) fun | none => noDraw_pure _ | some _ => noDraw_map _ (fips_noDraw _)
theorem eval_naught (τ : (z : Ora T) → z.Ans) {g l f} : Hop.eval τ (naught T g l f) = true ↔
    ∃ x ∈ Hop.eval τ (pointOf fips g.pk (format f.ctx f.msg) f.first), take 48 (τ (.f x)) = zero := by
  rw [naught, eval_bind]
  cases Hop.eval τ (pointOf fips g.pk (format f.ctx f.msg) f.first)
  · simp
  · simp only [fips, Option.elim, eval_map, eval_call, Option.mem_def, Option.some.injEq, exists_eq_left']; exact decide_eq_true_iff
def rare : (z : Ora T) → Set z.Ans | .f _ => {o | take 48 o = zero} | _ => ∅
theorem rare_le (z : Ora T) (h : isF z) : z.law.toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 384) := by
  cases z <;> try cases h
  have := mean_take_set 48 (by norm_num) {zero} 1 (by simp)
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (le_of_eq (tsum_congr fun o => ?_)) (this.trans (by simp))
  by_cases e : take 48 o = zero <;> simp [Set.indicator, rare, e, Ora.law]
theorem asked_ending (τ : (z : Ora T) → z.Ans) {f s} (e : Hop.eval τ (ending (naught T) f s) = true) :
    ∃ x, .f x ∈ asked τ (ending (naught T) f s) ∧ take 48 (τ (.f x)) = zero := by
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨x, hx, e⟩ := (eval_naught τ).1 e
  refine ⟨x, ?_, e⟩
  rw [ending, Option.mem_def.1 hp, Option.elim, asked_bind, Option.mem_def.1 hg, Option.elim, naught, asked_bind, Option.mem_def.1 hx]
  simp [fips]
theorem naught_le [∀ x, Countable (T.A x)] {w : ℕ} (h : ∀ g a room x l, Law.Calls askF (T.step g a room x l) w) (hw : 8 ≤ w)
    (A : Attacker T) (v : Gains) (N : ℕ) (b : v.Bounds Call.isOra A) (m : Sends Call.isOra A N) :
    (by' (naught T)).chance A ≤ max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 384)) := by
  have C := tools.collides _ _ _ _ (by' (naught T)) Call.isOra isF A
  have own : (by' (naught T)).Own Call.isOra (onSide isF) A (w * (N + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ _ _ _ A N m).1 (fun _ => True) w
      ⟨fun _ => spends_of (calls_lower (no_then (calls_sample _) fun _ => no_then (calls_sample _) fun _ =>
        no_then (no_each fun _ => calls_ite (dry_H _) (calls_pure _)) fun _ => calls_pure _)) (leaves_true _), fun x s hx _ => spends_of (calls_lower (calls_answer h x s hx)) (leaves_true _),
      fun f s _ => calls_lower (by
        unfold ending
        cases s.description with
        | none => exact calls_pure _
        | some p => exact no_then (dry_check ..) fun
          | none => calls_pure _
          | some _ => step_le (calls_pointOf (fun _ => calls_one _) ..) (by omega) fun
            | none => calls_pure _
            | some _ => Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega)))⟩
  have fit : (by' (naught T)).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    exact ⟨lower (call _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine C.1.symm.trans_le (le_trans ?_ ((C.2 v 1 _ fit b).2 rare _ (by positivity) rare_le own))
  have n (f) (s : State T × Seen (Ora.Ans (T := T))) : NoDraw ((raise (lower (ending (naught T) f s.1))).serve (logger isF) s.2) :=
    noDraw_serve (by rw [raise_lower]; exact noDraw_ending n_naught ..) (fun z l => show NoDraw (logger isF z l) from fun _ => trivial) _
  refine last_le₂ _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun f s => noDraw_map _ (n f s))
    (fun f s => noDraw_map _ (n f s)) (fun τ f s _ e => ?_) A
  have key (φ : Bool × Seen (Ora.Ans (T := T)) → Bool) (s : State T × Seen Ora.Ans) (τ : (z : Ora T) → z.Ans) :
      Hop.eval τ (φ <$> (raise (lower (ending (naught T) f s.1))).serve (logger isF) s.2) = φ (Hop.eval τ (ending (naught T) f s.1),
        ((asked τ (ending (naught T) f s.1)).filter isF).map (fun z => ⟨z, τ z⟩) ++ s.2) := by
    rw [eval_map, raise_lower, eval_logger]
  obtain ⟨x, hx, z⟩ := asked_ending τ (@of_decide_eq_true _ (propDecidable _) ((key _ s τ).symm.trans e))
  exact (key _ s τ).trans (@decide_eq_true _ (propDecidable _)
    ⟨⟨.f x, τ (.f x)⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, rfl⟩, rfl⟩), z⟩)
theorem masked : Masked := fun ρ W A v N b m => by
  have k (x) : Countable ((Masked.signer ρ W).A x) := by cases x <;> infer_instance
  have (z : Ora (Masked.signer ρ W)) : Countable z.Ans := countable_ora k z
  refine le_trans ?_ (add_le_add le_rfl (naught_le calls_masked (by omega) A v N b m))
  rw [old_eq, new_eq]
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun τ f s _ =>
    true_le (noDraw_ending (n_new _) ..) (noDraw_ending (n_old _) ..) (noDraw_ending n_naught ..) fun e => ?_) A
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨c, v, w⟩ := (eval_new τ).1 e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 v
  by_cases z : f.first.take 48 = zero
  · exact .inr ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_naught τ).2 ⟨x, hx, (head_point τ hx).symm.trans z⟩⟩)
  · refine .inl ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_old τ).2 ⟨c, x, hx, fun ⟨S, ct, k, b, all⟩ => w ⟨z, S, ct, k, b, fun j hj o => ?_⟩⟩⟩)
    obtain ⟨pts, hg', hk⟩ := all j hj o
    exact ⟨pts, x, hg', hk, (mem_heads τ).2 ⟨mem_points hg' hk, head_point τ hx⟩⟩
theorem claims : Claims := ⟨masked, order⟩
end Rime.Estimates.Repair.Recorded
