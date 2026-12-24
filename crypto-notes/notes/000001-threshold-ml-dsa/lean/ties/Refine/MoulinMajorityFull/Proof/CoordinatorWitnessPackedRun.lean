import Refine.MoulinMajorityFull.Proof.CoordinatorBothCommit
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessRun
open MoulinMajority
open Refine.MoulinMajorityFull.Coordinator.Early
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Wt
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Coordinator.Early (keyAt first job_batch stepsFrom lively_eq)
open Refine.MoulinMajorityFull.Coordinator.Both
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {a : ByteBlame.CorruptReply G} {log : List Point} {k : Kit G} {files : Bytes × Bytes}

theorem opens_packed (S : List (Party G)) (i) (K kk ww : ℕ) (ok : Sited k (.batch S.toFinset a.key ⟨K, kk + 1, ww⟩) i)
    (hS : (Task.batch S.toFinset a.key ⟨K, kk + 1, ww⟩ : MoulinMajority.Task G).partyList = S) {nu dr : Bytes} (hnu : nu.length = 64) (hdr : dr.length = 64) :
    ∃ l s task, Tame X a.key files.1 l ∧ Runs X (opens a.key files.1 files.2 (S.map G.point) ⟨K, kk + 1, ww⟩ (nu, dr)).run l (some (some (s, task))) ∧
      s.inquiry = none ∧ s.found = {} ∧ s.owing = S := by
  set t : MoulinMajority.Task G := .batch S.toFinset a.key ⟨K, kk + 1, ww⟩ with ht
  have hb : Packed t := ⟨ok.batch, ok.ok.1, ok.batch.1, Nat.succ_ne_zero kk⟩
  set parts := [version, le 1 4, le 1 K, X.hashed "cohort" [files.1], counted (S.map G.point), ((decodeParts files.2).getD []).getD 1 [],
    le 1 (kk + 1) ++ le 1 ww, keyAt X a.key] with hp
  have seats : (G.members a.key.committee).filter (G.point · ∈ S.map G.point) = S.toFinset := by
    ext j
    rw [mem_filter, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨u, b, hb, e⟩ => ?_, fun u => ⟨ok.batch.1.1 (List.mem_toFinset.2 u), j, u, rfl⟩⟩
    exact (ok.ok.1.2 a.key.committee).1.injOn (ok.batch.1.1 (List.mem_toFinset.2 hb)) u e ▸ hb
  let D : RunState G := { l := Early.first t i parts, key := a.key, nu := nu, dr := dr }
  let s : Session G := { t := t, job := .batch D, log := some { parts := parts } }
  obtain ⟨x, f, fl⟩ : ∃ x f, t.plan.party t i = .send x f := ⟨_, _, rfl⟩
  have C : Chronicle X (Early.first t i parts) [] (Early.first t i parts) (.send x f) := fl ▸ Chronicle.start
  have S₀ := Both.stood hb C
  obtain ⟨-, sp, st⟩ := send_plain hb S₀ rfl
  have d : Both.Desks t a.key nu dr [] (Early.first t i parts) D := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have bo := Both.computes_boarding hb S₀ d
  have R : Rest X s.job.run ((s.tape ++ (none : Option Cargo).toList).map Cargo.got) (stepsFrom (.send x f) D) :=
    (rest_refl _).of_eq (fl ▸ job_batch D)
  rw [steps_send] at R
  have R' := Rest.send R (by rw [lively_eq st]; exact bo)
  rw [lively_eq st, sp] at R'
  have run := runOn_trade (s := s) rfl (Both.sound_at ok hb S₀ (by simp) (words_fit (m := fun _ => []) hb rfl hnu hdr).1) rfl R'
  have none' : stepped X s none = [] := by
    show asked X (Job.batch D).run.run (taped []) = []
    rw [job_batch, show D.l.task.plan.party D.l.task D.l.party = .send x f from fl, steps_send]
    rfl
  rw [none'] at run
  set b := Both.boardAt t [] (Early.first t i parts) (boardWord X a.key nu dr (Early.first t i parts) []) with hb'
  obtain ⟨L, olds⟩ : ∃ L, t.partyList = i :: L := by
    have := ok.least
    cases e : t.partyList with
    | nil => rw [e] at this; cases this
    | cons a L => rw [e] at this; cases this; exact ⟨_, rfl⟩
  rw [opens]
  simp only [seats, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, List.cons_append, List.nil_append]
  rw [show (Task.batch S.toFinset a.key ⟨K, kk + 1, ww⟩).partyList = i :: L from olds]
  refine ⟨_, Session.board { s with tape := s.tape ++ [] } b, encode parts, ?_, runs_bind (runs_compute (a := keyAt X a.key)
    ((computes_ora _).bind ((hashes _ _).bind (hashes _ _)))) (runs_bind (l' := [] ++ []) (runs_compute (hashes _ _)) ?_), rfl, rfl, ?_⟩
  · show Tame X a.key files.1 [.inr (.hash (committeeAt files.1)), .inr (.hash (keyIn X a.key)), .inr (.hash (imageAt X a.key)), .inl (.a a.key.rho)]
    simp [Tame]
  · refine runs_map (a := some (some _)) (runs_map (a := some (some none, _)) ?_)
    rw [Session.turn, if_pos ⟨rfl, rfl⟩]
    exact runs_bind run (runs_pure _)
  · rw [← hS]
    refine List.filter_eq_self.2 fun j m => ?_
    simp [Session.board, Round.new, s]
theorem goes_packed (mute : a.mute = univ) (S : List (Party G)) (i) (kk ww : ℕ) (ok : Sited k (.batch S.toFinset a.key ⟨4, kk + 1, ww⟩) i)
    (hS : (Task.batch S.toFinset a.key ⟨4, kk + 1, ww⟩ : MoulinMajority.Task G).partyList = S) (tame : Tame X a.key files.1 log) (n) :
    Goes X a log (batch ofModel i (model k.K a.key) a files S ⟨4, kk + 1, ww⟩ n)
      (Gives fun y l => y = (some { silent := S.map G.point }, false, []) ∧ Tame X a.key files.1 l) := by
  unfold batch
  rw [if_neg fun u => absurd u.1 (lt_irrefl 4)]
  refine (goes_drawn 64).bind ?_
  rintro nu _ ⟨hnu, rfl⟩
  refine (goes_drawn 64).bind ?_
  rintro dr l ⟨hdr, rfl⟩
  obtain ⟨l', s, task, tm, run, iq, fd, ow⟩ := opens_packed (X := X) (files := files) S i 4 kk ww ok hS hnu hdr
  refine goes_call run ?_
  have tm' : Tame X a.key files.1 (l' ++ l) := List.append_subset.2 ⟨tm, tame⟩
  generalize l' ++ l = l₂ at tm'
  dsimp only
  erw [show (20 : ℕ) = 19 + 1 from rfl, rounds, show ∀ t : MoulinMajority.Task G, stage t ([] : List Bytes).length = t from fun t => if_pos (by decide),
    LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  rw [LawfulMonad.bind_assoc]
  refine (goes_words mute _ _ _ _ _).bind ?_
  rintro ⟨_, c⟩ _ ⟨rfl, rfl⟩
  dsimp only
  rw [if_neg (not_not.2 (congrArg (List.map G.point) (ow.trans hS.symm)))]
  simp only [List.filter_nil, feed, pure_bind, onward, List.findSome?_nil, ended, LawfulMonad.bind_assoc, map_eq_pure_bind]
  refine goes_call (runs_pure _) ?_
  simp only [iq, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, LawfulMonad.bind_assoc]
  have fr : ∃ s', Runs X (s.finding k.K true).run [] (some ({ silent := S.map G.point }, s')) := by
    rw [Session.finding, iq, fd, ow]; exact ⟨_, runs_pure _⟩
  obtain ⟨s', fr⟩ := fr
  refine goes_call fr ?_
  simp only [beyond, pure_bind, List.length_nil, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.ofNat_pos, if_true]
  exact goes_pure ⟨_, rfl, rfl, tm'⟩
end Refine.MoulinMajorityFull.Coordinator.Wt
