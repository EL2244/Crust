import Potluck.Unmodified.RomCount
import Faest.Proof.NoCounter
/-! The probability that a run of direct signing finds no counter. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {G : Group} (corrupt : List G.Party)

theorem touch_signWith (k pk mu t) : Touch (signWith C k pk mu t) 1 := by
  unfold signWith
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq, grind_eq]
  refine .skip (atMost_hash ..) fun _ => .skip (atMost_uhash _) fun _ => .skip (atMost_hashComs _) fun _ => .skip ?_ fun _ =>
    .skip (atMost_hash ..) fun _ => .skip (atMost_hash ..) fun _ => Touch.bind (n' := 0) (touch_search _ _ _) fun _ => touch_pure _ _
  exact atMost_mapList (n := 0) fun _ _ => AtMost.bind0 (atMost_hash ..) fun _ => (atMost_hash ..).map _

theorem signWith_jams (k pk mu t c) :
    All (fun r => r.1.2 = none → C.Jammed (10 * C.P.lam + 64) r.2) (run (signWith C k pk mu t) c) := by
  refine (run_evalIn (nc_signWith k pk mu t) c).mono fun ⟨o, c⟩ h e => ?_
  have key := @jammed_of_grind C c
  unfold signWith at h
  generalize 2 ^ 32 = fuel at h key
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, g, hg, h⟩ := h
  rw [← h] at e
  rw [Option.map_eq_none_iff.1 e] at hg
  exact key hg

theorem play_jams (A : Forger G) :
    All (fun r => r.1.2.2.stuck = true → G.C.Jammed (10 * G.C.P.lam + 64) r.2) (run (play corrupt A) []) := by
  simp only [play, bind_eq, pure_eq]
  refine after fun kp _ => after fun a _ => all_run_bind.2
    (jammed_simulate (bad := fun s : State => s.stuck = true) (fun q s c => ?_) _ nofun)
  cases q with
  | ro q => exact after fun _ _ => .inl
  | sign m => exact after fun _ _ => .inl
  | run Q m x =>
    simp only [oracles, bind_eq, pure_eq]
    refine after fun mu c => ?_
    split
    · exact .inl
    simp only [box, bind_eq, pure_eq, bind_assoc', ite_bind, pure_bind']
    refine after fun _ c => ?_
    split
    · exact after fun _ _ h => .inl (by simpa [Outcome.stuck] using h)
    · refine after fun _ c => all_run_bind.2 ((signWith_jams _ _ _ _ c).mono fun r hr h => ?_)
      simp only [Outcome.stuck, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      exact h.imp id hr

theorem play_touch {A : Forger G} {Q qs} (hA : Bounded A Q qs) : Touch (play corrupt A) (Q + qs) := by
  simp only [play, bind_eq, pure_eq]
  refine .skip (atMost_keyGen _ _) fun kp => .skip (atMost_deal _) fun a => Touch.bind (n' := 0)
    (touch_simulate (fun q s => ?_) ((hA _ _).1 .H23) (hA _ _).2 _) fun _ => touch_pure _ _
  cases q with
  | ro q => exact ((touch_ask q).bind (n' := 0) fun _ => touch_pure _ _).mono (by simp [Call.isRO, Call.isRunOrSign])
  | sign m =>
    simp only [oracles, signBits, pickRho, bind_eq, pure_eq, Bool.false_eq_true, ite_false, bind_assoc']
    exact .skip (atMost_bits _ _) fun _ => (touch_sign _ _ _ _).bind (n' := 0) fun _ => touch_pure _ _
  | run Q m x =>
    simp only [oracles, bind_eq, pure_eq]
    refine .skip ((atMost_agreed corrupt .H23 kp.2 Q m).mono (by simp [tg])) fun mu => ?_
    split
    · exact touch_pure _ _
    simp only [box, bind_eq, pure_eq, bind_assoc', ite_bind, pure_bind']
    refine .skip atMost_random fun _ => ?_
    split
    · exact .skip (atMost_bits _ _) fun _ => touch_pure _ _
    · exact .skip (atMost_bits _ _) fun _ => (touch_signWith _ _ _ _).bind (n' := 0) fun _ => touch_pure _ _

theorem directStuck : DirectStuck := by
  intro s T b n t _ G _ corrupt _ _ A
  have h := fails_le (bad := fun r : _ × _ × State => r.2.2.stuck) (play_jams corrupt A)
  simp only [getsStuck, bind_eq, pure_eq]
  exact ⟨fun _ _ hA => h.2 _ (play_touch corrupt hA).start, Rat.le_trans h.1 (stems_epsNone_le s T b)⟩

end Faest.Unmodified
