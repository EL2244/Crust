import Model.AX.Game
import Model.SK.All
/-! Only the reply to round 1 adds a run; the cap on runs; starts and disputes read the committees that they name. -/
namespace Threshold.Moulin.Br
open Skel E2E E2E.RO E2E.SK Fields MM Classical
variable {K : Kem1} {U U' : Setup} {cap cap' : Caps} {E : Env}
abbrev Keeps (s : RWorld K) (T : RP K) : Prop := All (fun r => r.2.rids = s.rids) T

theorem emit_r {s t : RWorld K} {h P rid m hs} (e : t.rids = s.rids := by rfl) : Keeps s (emit U t h P rid m hs) := All.bind' _ fun _ => All.bind' _ fun _ => e
theorem write_r (s : RWorld K) (h P rid k d) : Keeps s (rwrite U s h P rid k d) := All.bind' _ fun _ => emit_r
theorem recv_r (s : RWorld K) (h P x sum rc) {k} (hk : ∀ c th, Keeps s (k c th)) : Keeps s (receive U s h P x sum rc k) := by
  refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
  split
  · exact rfl
  · exact All.bind' _ fun _ => hk _ _
theorem ok_r (s : RWorld K) (h P v) {k} (hk : ∀ e, Keeps s (k e)) : Keeps s (ronOk s h P v k) := by
  cases v <;> first | exact rfl | exact hk _
theorem echo_r (s : RWorld K) (h P th nm sent len x) {k} (hk : ∀ e, Keeps s (k e)) : Keeps s (echoIn U s h P th nm sent len x k) := by
  refine All.bind' _ fun _ => ?_
  split
  · exact rfl
  · exact ok_r _ _ _ _ hk
theorem spread_r (s : RWorld K) (h P th nm sent x) {k} (hk : ∀ e, Keeps s (k e)) : Keeps s (spreadIn U s h P th nm sent x k) := by
  refine All.bind' _ fun _ => ?_
  split
  · exact rfl
  · exact ok_r _ _ _ _ hk
theorem passed_r (s : RWorld K) (h P rid cs f) : Keeps s (rpassed U cap E s h P rid cs f) := by
  unfold rpassed
  split <;> split
  · exact All.fail _
  · exact emit_r
  · exact All.fail _
  · exact All.bind' _ fun _ => emit_r
  · exact write_r ..
  · exact All.fail _
theorem last_r (s : RWorld K) (h P x sum rc) : Keeps s (rlast U s h P x sum rc) :=
  recv_r _ _ _ _ _ _ fun _ _ => echo_r _ _ _ _ _ _ _ _ fun _ => by
    split
    · exact rfl
    · exact All.fail _
theorem ite_r {s : RWorld K} {c : Prop} [Decidable c] {a b : RP K} (ha : Keeps s a) (hb : Keeps s b) : Keeps s (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem keygen_r (s : RWorld K) (h P rid cs x sum rc) : Keeps s (rkeygen U E s h P rid cs x sum rc) :=
  ite_r (last_r _ _ _ _ _ _) (recv_r _ _ _ _ _ _ fun _ _ => ite_r (ite_r rfl (All.bind' _ fun _ => emit_r))
    (ite_r (echo_r _ _ _ _ _ _ _ _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => emit_r)
      (ite_r (spread_r _ _ _ _ _ _ _ fun _ => All.bind' _ fun _ => emit_r) (echo_r _ _ _ _ _ _ _ _ fun _ => ite_r rfl (write_r ..)))))
theorem batch_r (s : RWorld K) (h P rid cs x sum rc) : Keeps s (rbatch U s h P rid cs x sum rc) :=
  ite_r rfl (recv_r _ _ _ _ _ _ fun _ _ => ite_r (spread_r _ _ _ _ _ _ _ fun _ => All.bind' _ fun _ => emit_r)
    (echo_r _ _ _ _ _ _ _ _ fun _ => rfl))
theorem run_r (s : RWorld K) (h P rid x sum rc) : Keeps s (rrun U cap E s h P rid x sum rc) :=
  ite_r rfl (recv_r _ _ _ _ _ _ fun _ _ => ite_r rfl (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => by
    dsimp only
    split
    · exact All.bind' _ fun _ => emit_r
    · exact passed_r ..
    · exact rfl
    · exact rfl))
theorem phase_r (s : RWorld K) (h t) {f} (hf : ∀ P a b c d, Keeps s (f P a b c d)) : Keeps s (inPhase s h t f) := by
  unfold inPhase
  split
  · split
    · exact ite_r rfl (hf ..)
    · exact rfl
  · exact rfl
theorem online_r (s : RWorld K) (h P cs k t φ x sum lk) : Keeps s (ronline U E s h P cs k t φ x sum lk) :=
  ite_r (All.bind' _ fun _ => ite_r rfl (All.bind' _ fun _ => ite_r rfl (All.bind' _ fun o => by
      cases o
      · exact rfl
      · exact All.bind' _ fun _ => All.bind' _ fun _ => rfl)))
    (ite_r (All.bind' _ fun _ => ite_r rfl (All.bind' _ fun _ => rfl)) rfl)
theorem hello_r {s t : RWorld K} {p hd name per seed} (e : t.rids = s.rids := by rfl) : Keeps s (rhello U t p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => e
def isFirst : RCmd K → Nat | .first .. => 1 | _ => 0
theorem step_r (np named) (s : RWorld K) (q : RCmd K) (hq : isFirst q = 0) : Keeps s (rstep U cap E np named s q) := by
  cases q with
  | first => cases hq
  | hash | ro | ek | hear => exact All.bind' _ fun _ => rfl
  | setEk => show _ = _; split <;> rfl
  | okRun | withdraw => exact rfl
  | approve => exact ite_r rfl rfl
  | task =>
    refine ite_r rfl (ite_r (All.fail _) (ite_r hello_r ?_))
    split
    · exact hello_r
    · exact rfl
  | drop => unfold rstep; dsimp only; split <;> exact rfl
  | copy => unfold rstep; dsimp only; split; exact ite_r (All.fail _) rfl; exact rfl
  | fin =>
    unfold rstep; dsimp only; split
    · split
      · exact ite_r rfl (All.bind' _ fun _ => All.bind' _ fun _ => rfl)
      · exact rfl
    · exact rfl
  | handed => unfold rstep; dsimp only; split; exact ite_r rfl (ite_r rfl (All.bind' _ fun _ => rfl)); exact rfl
  | reply =>
    unfold rstep; dsimp only; split
    · split
      · exact run_r ..
      · split
        · exact keygen_r ..
        · exact batch_r ..
        · exact last_r _ _ _ _ _ _
      · exact rfl
    · exact rfl
  | request =>
    unfold rstep; dsimp only; split
    · split
      · exact ite_r rfl (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
          All.bind' _ fun _ => All.bind' _ fun _ => rfl)
      · exact rfl
    · exact rfl
  | «unseal» => exact phase_r _ _ _ fun _ _ _ _ _ => ite_r rfl (All.bind' _ fun _ => ite_r rfl (All.bind' _ fun _ => rfl))
  | phase => exact phase_r _ _ _ fun _ _ _ _ _ => online_r ..
  | check => exact phase_r _ _ _ fun _ _ _ _ _ => ite_r rfl (All.bind' _ fun _ => rfl)
  | free => exact phase_r _ _ _ fun _ _ _ _ _ => ite_r rfl (ite_r rfl (ite_r (All.bind' _ fun _ => rfl) rfl))
theorem wake_rids (s : RWorld K) (q : RCmd K) : (s.wake q).rids = s.rids := by cases q <;> rfl
theorem ctrl_rids (np named) (s : RWorld K) (q : RCmd K) : All (fun r => r.2.rids.length ≤ s.rids.length + isFirst q) (rctrl U cap E np named s q) := by
  by_cases hq : isFirst q = 0
  · exact (step_r np named (s.wake q) q hq).mono fun r e => by rw [e, wake_rids]; exact Nat.le_add_right ..
  cases q <;> try exact absurd rfl hq
  unfold rctrl rstep
  dsimp only
  split
  · split
    · exact Nat.le_add_right ..
    · refine All.bind' _ fun u => ?_
      split
      · exact Nat.le_add_right ..
      · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
        dsimp only
        split
        · show List.length (if _ then _ else _) ≤ _
          split
          · exact Nat.le_add_right ..
          · exact Nat.le_of_eq List.length_append
        · exact All.fail _
  · exact Nat.le_add_right ..

theorem ctrl_cap {a a' g n : Nat} (np named) (s : RWorld K) (q : RCmd K) (h : s.rids.length + isFirst q ≤ a) (h' : s.rids.length + isFirst q ≤ a') :
    rctrl U ⟨a, g, n⟩ E np named s q = rctrl U ⟨a', g, n⟩ E np named s q := by
  cases q with
  | first j ns cts rc =>
    have e : ∀ P, keysUp U ⟨a, g, n⟩ (s.wake (.first j ns cts rc)) P ns cts rc = keysUp U ⟨a', g, n⟩ (s.wake (.first j ns cts rc)) P ns cts rc := fun P => by
      have b : ¬ a ≤ (s.wake (.first j ns cts rc)).rids.length := by rw [wake_rids]; exact Nat.not_le.2 h
      have b' : ¬ a' ≤ (s.wake (.first j ns cts rc)).rids.length := by rw [wake_rids]; exact Nat.not_le.2 h'
      simp only [keysUp, b, b']
    simp only [rctrl, rstep, rfirst, e]
  | _ => rfl
theorem par_congr {hd : E2E.Head} (a : U.com hd.desc = U'.com hd.desc) (b : U.com hd.newDesc = U'.com hd.newDesc) : U.par hd = U'.par hd := by
  simp only [Setup.par, a, b]
theorem task_congr (np named) (s : RWorld K) {p : Party} {hd : E2E.Head} (name per seed) (a : U.com hd.desc = U'.com hd.desc)
    (b : U.com hd.newDesc = U'.com hd.newDesc) (c : U.com p.1 = U'.com p.1) :
    rctrl U cap E np named s (.task p hd name per seed) = rctrl U' cap E np named s (.task p hd name per seed) := by
  have r : ∀ t : RWorld K, RAdmit U t p hd name = RAdmit U' t p hd name := fun t => by simp only [RAdmit, a, b]
  simp only [rctrl, rstep, rhello, r, c, par_congr a b]
theorem hear_congr (np named) (s : RWorld K) {p : Party} (name x) {c h} (a : c p.1 p.2 = (U.com p.1).cor p.2) :
    rctrl (U.recor c h) cap E np named s (.hear p name x) = rctrl U cap E np named s (.hear p name x) := by
  have e : ((U.recor c h).com p.1).cor p.2 = (U.com p.1).cor p.2 := a
  simp only [rctrl, rstep, rhear, rhearBy, e]
  rfl
end Threshold.Moulin.Br
