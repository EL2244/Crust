import Rime.Estimates.Repair.Proof.KeyGeneration.CountGame
import Rime.Estimates.Repair.Proof.MoveSeedHidden
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cost CostO cost_pure cost_call cost_bind cost_map cost_ite cost_elim cost_via cost_run costO_lift costO_pure costO_failure costO_bind costO_map costO_discard costO_ite costO_elim costO_mapM cost_H cost_expand cost_test cost_need cost_check cost_load cost_unbox cost_seedId cost_tested cost_start cost_inst cost_spill cost_recover cost_opened cost_away cost_held cost_verdict n_le len_held len_filter Fit)
variable {G : Setting} {T : Signer G} {Q : Type} {R : Q → Type} {α β ι : Type} {n m k : ℕ}

theorem calls_bind_on {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} (h : Law.Calls o p n)
    (l : Leaves P p) (h' : ∀ a, P a → Law.Calls o (f a) m) : Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (h' a l) (Nat.le_add_left _ _)
  | draw q c ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x c ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h.2 r) (l r)
    show Law.Calls o (c r >>= f) (n + m - (o x).toNat)
    rw [Nat.sub_add_comm h.1]; exact this
theorem costO_bind_on {p : Y T α} {f : α → Y T β} {P : α → Prop} (h : CostO p n)
    (l : Leaves (fun o => ∀ a, o = some a → P a) p.run) (h' : ∀ a, P a → CostO (f a) m) : CostO (p >>= f) (n + m) :=
  calls_bind_on (p := p.run) h l fun | some a, e => h' a (e a rfl) | none, _ => trivial
theorem costO_test {c : Prop} {f : Unit → Y T β} (h : c → CostO (f ()) m) : CostO (test c >>= f) m := by
  unfold test; split_ifs with hc
  · exact h hc
  · exact trivial
theorem leaves_mapM {L : List ι} {g : ι → Y T α} {P : α → Prop} (h : ∀ b, Leaves (fun o => ∀ y, o = some y → P y) (g b).run) :
    Leaves (fun o => ∀ ys, o = some ys → ys.length = L.length ∧ ∀ y ∈ ys, P y) (L.mapM g).run := by
  induction L with
  | nil => intro ys e; cases e; simp
  | cons b L ih =>
    rw [List.mapM_cons]
    refine leaves_bind (p := (g b).run) (h b) fun o ho => ?_
    rcases o with _ | y
    · intro ys e; cases e
    refine leaves_bind (p := (L.mapM g).run) ih fun o' ho' => ?_
    rcases o' with _ | ys
    · intro ys e; cases e
    intro zs e; cases e
    obtain ⟨l, a⟩ := ho' ys rfl
    exact ⟨by simp [l], by simpa [ho y rfl] using a⟩

theorem cost_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) :
    CostO (stream (T := T) gid q key j ct) 2 := by
  unfold stream; exact (costO_bind (cost_H _) fun y => cost_H (.pad y)).le (by norm_num)
theorem cost_offered (gid : Dig) (q : Party G) (dk : G.W.kem.DK) {l : List (Party G × Parcel G)} (hl : l.length ≤ k) :
    CostO (offered (T := T) gid q dk l) (k * 2) := by
  unfold offered
  exact costO_map _ (costO_mapM (len_filter hl) fun b => costO_bind (cost_stream ..) fun _ => costO_pure _)
theorem offered_len (gid : Dig) (q : Party G) (dk : G.W.kem.DK) {l : List (Party G × Parcel G)} (hl : l.length ≤ k) :
    Leaves (fun o => ∀ x, o = some x → x.length ≤ k * G.width) (offered (T := T) gid q dk l).run := by
  unfold offered
  refine leaves_bind (leaves_mapM (P := fun y : List (PieceSet G × Key) => y.length ≤ G.width) fun b => ?_) fun o ho => ?_
  · refine leaves_bind (leaves_true _) fun o _ => ?_
    rcases o with _ | y
    · intro y e; cases e
    intro z e; cases e
    rw [List.length_zip]; exact (min_le_left _ _).trans ((List.length_filter_le _ _).trans (len_held _))
  · rcases o with _ | ys
    · intro x e; cases e
    intro x e; cases e
    obtain ⟨l', a⟩ := ho ys rfl
    rw [List.length_flatten]
    calc (ys.map List.length).sum ≤ ys.length * G.width := by
          simpa using List.sum_le_card_nsmul (ys.map List.length) G.width (by simpa using a)
      _ ≤ k * G.width := Nat.mul_le_mul_right _ (l'.le.trans ((List.length_filter_le _ _).trans hl))

theorem cost_seatKem (x : Key) (gid : Dig) (q : Party G) : CostO (repairKem (T := T) x gid q) 1 := costO_map _ (cost_H _)
theorem cost_give (x : Key) (gid : Dig) (q : Party G) (a : Held G) (ek : G.W.kem.EK) :
    CostO (Repair.give (T := T) x gid q a ek) 3 := by
  unfold Repair.give; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_check ..
      | exact cost_load .. | exact cost_unbox .. | exact cost_seedId .. | exact cost_stream ..
      | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
    | intro _ | dsimp only | split
  all_goals omega
theorem cost_rebox (x : Key) (gid : Dig) (q : Party G) (P : Public G) (y : List Key) :
    CostO (rebox (T := T) x gid q P y) (67 * G.width + 10) := by
  unfold rebox; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_check ..
      | exact cost_load .. | exact cost_unbox .. | exact cost_seedId ..
      | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
    | intro _ | dsimp only | split
  all_goals omega
theorem cost_reopen (p : Description G) (x : Key) (q : Party G) (r : RecoveryData G) (b : Box) :
    CostO (reopen (T := T) p x q r b) (G.width + 6) := by
  unfold reopen; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_check ..
      | exact cost_load .. | exact cost_unbox .. | exact cost_seedId ..
      | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
    | intro _ | dsimp only | split
  all_goals omega
theorem cost_work (x : Key) (gid : Dig) (a : Work G) : CostO (a.answer (T := T) x gid) 2 := by
  cases a <;> unfold Work.answer <;> apply CostO.le
  all_goals
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_check ..
        | exact cost_load .. | exact cost_unbox .. | exact cost_seedId ..
        | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _ | apply costO_bind
        | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_lift | apply cost_bind
        | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
      | intro _ | dsimp only | split
  all_goals omega
theorem cost_abroad (w : Abroad G) : CostO (w.gid (T := T)) 2 := by
  cases w <;> unfold Abroad.gid <;> apply CostO.le
  all_goals
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_check ..
        | exact cost_load .. | exact cost_unbox .. | exact cost_seedId .. | exact Still.Keygen.cost_root _
        | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _ | apply costO_bind
        | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_lift | apply cost_bind
        | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
      | intro _ | dsimp only | split
  all_goals omega
theorem cost_bare (x : Key) (a : Bare) : CostO (a.answer (T := T) x) 1 := by cases a <;> exact cost_H _
variable [M : Caps]
theorem cost_answer {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Fit T C' ld w) (x : Call T) (s : State T) :
    Cost (answer x s) (100 * (G.width + 1) ^ 2 + w) := by
  have z : 0 ≤ 100 * (G.width + 1) ^ 2 + w := Nat.zero_le _
  have nw := n_le (G := G)
  have nw' := Nat.mul_le_mul_right G.width nw
  cases x with
  | ora z => exact (cost_map _ (cost_call _)).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
  | name p => exact (cost_pure _).le z
  | start i =>
    dsimp only [answer]; split
    · exact (cost_ite (cost_map _ (cost_start ..)) (cost_pure _)).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
    · exact (cost_pure _).le z
  | step m r =>
    dsimp only [answer]; split
    · exact (cost_bind (cost_run (cost_inst ..)) fun o => cost_map _ (cost_elim (cost_run (cost_spill ..)) fun _ => cost_pure _)).le
        (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
    · exact (cost_pure _).le z
  | recover i r =>
    dsimp only [answer]; split
    · exact (cost_ite (cost_bind (cost_run (cost_recover ..)) fun o => cost_map _ (cost_elim (cost_run (cost_opened ..)) fun _ => cost_pure _))
        (cost_pure _)).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
    · exact (cost_pure _).le z
  | request n l x =>
    dsimp only [answer]; split
    · exact (cost_map _ (cost_via (fit.work ..).1 (cost_held _))).le (by omega)
    · exact (cost_pure _).le z
  | away i x => exact (cost_ite (cost_map _ (cost_away ..)) (cost_pure _)).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
  | publish k r q =>
    refine Still.Keygen.Cost.le (n := ?np) (cost_map _ (cost_run ?cp)) ?lp
    case cp => exact costO_bind (cost_need _) fun _ => costO_bind (cost_test _) fun _ => costO_bind (cost_check ..) fun _ =>
      costO_bind (cost_need _) fun _ => costO_bind (cost_seatKem ..) fun _ => costO_pure _
    case lp => first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw'])
  | give n q ek =>
    dsimp only [answer]; split
    · split
      · exact (cost_map _ (cost_run (cost_give ..))).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
      · exact (cost_pure _).le z
    · exact (cost_pure _).le z
  | take k r q l =>
    refine Still.Keygen.Cost.le (n := ?nt) (cost_map _ (cost_run ?ct)) ?lt
    case ct =>
      show CostO _ (0 + (0 + (G.width + 4 + (0 + (1 + (G.n * 2 + (G.n * G.width + (67 * G.width + 10))))))))
      refine costO_bind (cost_need _) fun _ => ?_
      refine costO_bind (cost_test _) fun _ => ?_
      refine costO_bind (cost_check ..) fun _ => ?_
      refine costO_test fun h => ?_
      refine costO_bind (cost_need _) fun _ => ?_
      refine costO_bind (cost_seatKem ..) fun _ => ?_
      refine costO_bind_on (cost_offered _ _ _ h.1) (offered_len _ _ _ h.1) fun x hx => ?_
      refine costO_bind (cost_tested _ hx) fun _ => ?_
      split
      · exact costO_lift (cost_map _ (cost_rebox ..))
      · exact (costO_pure _).le (Nat.zero_le _)
    case lt => first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw'])
  | reload k r q b =>
    refine Still.Keygen.Cost.le (n := ?nr) (cost_map _ (cost_run ?cr)) ?lr
    case cr => exact costO_bind (cost_need _) fun _ => costO_bind (cost_test _) fun _ => costO_bind (cost_reopen ..) fun _ =>
      costO_lift (cost_map _ (cost_load ..))
    case lr => first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw'])
  | other h w' x =>
    dsimp only [answer]
    exact (cost_ite (cost_map _ (cost_run (costO_bind (cost_abroad w') fun _ => cost_work ..))) (cost_pure _)).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
  | bare k x =>
    dsimp only [answer]
    exact (cost_map _ (cost_ite (cost_run (cost_bare ..)) (cost_pure _))).le (by first | omega | (simp only [Nat.max_zero, Nat.zero_max, sq] at *; nlinarith [G.width.zero_le, w.zero_le, nw, nw']))
omit M in
theorem cost_ending (c : Win) (f : Forgery G) (s : State T) : Cost (ending T c f s) (G.width + 18) :=
  (cost_elim (cost_pure _) fun _ => cost_bind (cost_check ..) fun _ =>
    cost_elim (cost_pure _) fun _ => cost_verdict (fun _ => cost_call _) ..).le (by omega)
end Rime.Estimates.Repair.Moves.Seed
