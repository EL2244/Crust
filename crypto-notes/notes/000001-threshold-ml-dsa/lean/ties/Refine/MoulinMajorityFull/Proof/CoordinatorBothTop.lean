import Refine.MoulinMajorityFull.Proof.CoordinatorBothCommit
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyBatch
open MoulinMajority.ByteBlame
open Refine.MoulinMajorityFull.Coordinator.Early
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Coordinator.Early (trk_drawn decode_small hashed_length keyAt evals_ora computes_hashAt first job_batch stepsFrom lively_eq hostEnd batched_plain)
open Refine.MoulinMajorityFull.Coordinator.Both
theorem batched_packed (St : Step) (Fo : Forms) (Lo : Loaded) (E : EndingPacked) : ∀ (G : MoulinMajority.Setup) (k : MoulinMajority.Kit G) X (a : CorruptReply G) files S i K n log,
    let t : MoulinMajority.Task G := .batch (List.toFinset S) a.key K
    Sited k t i → t.slots ≠ 0 → t.partyList = S → Filed k.K.key a files (X.hashed "cohort" [files.1]) →
    Trk X log (batchBody ofModel i (model k.K a.key) a files S K n) (batchOn a S i K n) fun _ y z => Alike t y.1 z.1 ∧ y.2 = z.2 := by
  intro G k X a files S i K n log t ok k0 hS ⟨_, _, _, hash, hname, origin, ho, rep⟩
  have hb : Packed t := ⟨ok.batch, ok.ok.1, ok.batch.1, k0⟩
  obtain ⟨K, _ | kk, ww⟩ := K
  · exact (k0 rfl).elim
  rw [batchBody, batchOn]
  simp only [show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, kk + 1, ww⟩).slots = kk + 1 from rfl, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    if_false, List.cons_append, List.nil_append]
  refine (trk_drawn 64).bind fun l₁ nu _ _ ⟨e, hnu⟩ => e ▸ (trk_drawn 64).bind fun l₂ dr _ _ ⟨e, hdr⟩ => e ▸ ?_
  refine Trk.skip (evals_ora _) (Trk.skip (evals_hashAt _ _) (Trk.skip (evals_hashAt _ _) ?_))
  set parts := [MoulinMajority.text "moulin-m-1", MoulinMajority.le 1 4, MoulinMajority.le 1 K, a.committee, MoulinMajority.counted (S.map G.point), a.name, MoulinMajority.le 1 (kk + 1) ++ MoulinMajority.le 1 ww, keyAt X a.key] with hp
  have roster : a.committee.length = 64 := hash ▸ hashed_length _ _
  have len : S.length ≤ 128 := by
    have := MoulinMajority.Linking.Keep.card_on ok.ok.1 t.committee; have := card_le_card ok.batch.1.1; rw [← hS]; simp [MoulinMajority.Task.partyList]; omega
  have dec : MoulinMajority.decodeParts (MoulinMajority.encode parts) = some parts := decode_small (by simp [hp]) (by
    simp [hp, roster, hname, keyAt, hashed_length, MoulinMajority.le, MoulinMajority.counted, List.length_flatMap, MoulinMajority.text, Function.comp_def]; omega)
  have pl : (MoulinMajority.pack [(true, 1536)] (MoulinMajority.ofQ (nth a.key.t))).length ≤ 8192 := (MoulinMajority.Byte.pack_length _ _).le.trans (by simp [MoulinMajority.Form.size, MoulinMajority.width])
  have nm : ((MoulinMajority.decodeParts files.2).getD []).getD 1 [] = a.name := by
    rw [rep, MoulinMajority.Approvals.Report.write, decode_small (by simp) (by
      rcases ho with rfl | ho <;> simp [*, MoulinMajority.text])]
    rfl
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
  set b := Both.boardAt t [] (Early.first t i parts) (boardWord X a.key nu dr (Early.first t i parts) []) with hb'
  have opens' : ∃ l, Runs X (opens a.key files.1 files.2 (S.map G.point) ⟨K, kk + 1, ww⟩ (nu, dr)).run l
      (some (some (Session.board { s with tape := s.tape ++ [] } b, MoulinMajority.encode parts))) := by
    have olds : ∃ L, t.partyList = i :: L := by
      have := ok.least
      cases e : t.partyList with
      | nil => rw [e] at this; cases this
      | cons a L => rw [e] at this; cases this; exact ⟨_, rfl⟩
    obtain ⟨L, olds⟩ := olds
    rw [opens]
    simp only [seats, nm, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, kk + 1, ww⟩).partyList = i :: L from olds]
    refine ⟨_, runs_bind (runs_compute (a := keyAt X a.key) ((computes_ora _).bind ((computes_hashAt _ _).bind (computes_hashAt _ _))))
      (runs_bind (l' := [] ++ stepped X s none) (runs_compute (computes_hashAt _ _)) ?_)⟩
    rw [hash]
    refine runs_map (a := some (some _)) (runs_map (a := some (some none, _)) ?_)
    rw [Session.turn, if_pos ⟨rfl, rfl⟩]
    exact runs_bind run (runs_pure _)
  obtain ⟨l₃, op⟩ := opens'
  refine Trk.call op ?_
  have := Both.sends (r := {}) (task := MoulinMajority.encode parts) (n := n) (c := 0) (v := {}) (log := l₃ ++ l₂) (fuel := 19) (s := Session.board { s with tape := s.tape ++ [] } b)
    ok hb hnu hdr St Fo E C (by simp) sp d nofun
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, R'⟩ rfl rfl
    ⟨fun _ => ⟨_, rfl, Both.keeps_first⟩, by simp⟩ nofun (Both.landed ok hb hnu hdr St Fo Lo E 17 _ rfl) rfl
  rw [← fl] at this
  have last := this.bind (g := pure) (f := fun y : (Option Told × Bool) × List Bytes => (if y.2.length < 18 then pure (y.1.1, y.1.2, []) else
      game (MoulinMajority.ByteBlame.hashAt "rid" ((MoulinMajority.decodeParts (MoulinMajority.encode parts)).getD [] ++ sixties (y.2.headD []))) >>= fun r => pure (y.1.1, y.1.2, [r]) : Host G _)) (Q' := fun _ y z => Alike t y.1 z.1 ∧ y.2 = z.2) fun l y z _ ⟨a1, a2, a3⟩ => by
    split_ifs with u
    · exact trk_pure ⟨a1, Prod.ext a2 (by rw [a3, if_pos u])⟩
    · refine Trk.own (evals_hashAt _ _) fun _ _ => ?_
      rw [dec]; exact trk_pure ⟨a1, Prod.ext a2 (by rw [a3, if_neg u]; rfl)⟩
  rw [bind_pure] at last
  unfold hostEnd Both.gameEnd at last
  erw [LawfulMonad.bind_assoc] at last
  simp only [ map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind] at last ⊢
  exact last
theorem batched_of (St : Step) (Fo : Forms) (Lo : Loaded) (E : Ending) (E' : EndingPacked) : Batched := fun G k X a files S i K n log ok hS fi => by
  by_cases z : K.slots = 0
  · exact batched_plain St Fo Lo E G k X a files S i K n log ⟨ok.ok, ok.batch, ok.least, z⟩ hS fi
  · exact batched_packed St Fo Lo E' G k X a files S i K n log ok z hS fi
end Refine.MoulinMajorityFull.Coordinator
