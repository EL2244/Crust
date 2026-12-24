import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyBatch
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessBase
open MoulinMajority MoulinMajority.ByteBlame
open Refine.MoulinMajorityFull.Coordinator.Early
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Wt
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator.Early
open Moulin.Engine (nth)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {α β : Type} {X : Tables} {a : ByteBlame.CorruptReply G} {log : List Point}

variable (X a) in
structure Still (p : ByteBlame.Coordinator G α) : Prop where (holds : ∀ log s, Holds X a (fun _ l => l = log) log (p s))
theorem still_pure (y : α) : Still X a (pure y : ByteBlame.Coordinator G α) := ⟨fun _ _ => .ret rfl⟩
theorem Still.bind {p : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} (h : Still X a p) (u : ∀ y, Still X a (f y)) : Still X a (p >>= f) :=
  ⟨fun l s => (h.holds l s).bind (by rintro ⟨y, s'⟩ _ rfl; exact (u y).holds _ s')⟩
theorem still_each : ∀ {n} {p : Fin n → ByteBlame.Coordinator G α}, (∀ j, Still X a (p j)) → Still X a (each n p)
  | 0, _, _ => by rw [each]; exact still_pure _
  | n + 1, _, h => by rw [each]; exact (h _).bind fun _ => (still_each fun _ => h _).bind fun _ => still_pure _
theorem gather_some (mute : ∀ j, j ∈ a.mute ∨ j ∈ G.corrupt) (l : Link G) (v o x s) :
    Holds X a (fun y l => y.1.1 = (fun j => if j ∈ a.mute then none else some (a.said j)) ∧ l = log) log (ByteBlame.gather l v o x s) := by
  have count : Still X a (ByteBlame.count (G := G)) := ⟨fun _ _ => .ask (.ret rfl)⟩
  unfold ByteBlame.gather
  refine Holds.bind ((still_each fun j => ?_).holds log s) ?_
  · split
    swap; · exact still_pure _
    have tail (w : Option Bytes) (c : ℕ) : Still X a (do
        let c' ← ByteBlame.count
        modify fun s : ByteBlame.CoordRuns G => (s.1 ++ List.Ico c c', s.2)
        pure (w, c) : ByteBlame.Coordinator G _) := count.bind fun _ => ⟨fun _ _ => .ret rfl⟩
    refine count.bind fun c => ?_
    split <;> first | exact Still.bind ⟨fun _ _ => .ask (.ret rfl)⟩ fun w => tail w c | exact (still_pure _).bind fun w => tail w c
  · rintro ⟨y, s'⟩ _ rfl
    exact .ask (.ret ⟨funext fun j => by
      show (if j ∈ a.mute then none else if j ∈ G.corrupt then some (a.said j) else _) = _
      split_ifs with u w
      exacts [rfl, rfl, ((mute j).elim u w).elim], rfl⟩)
theorem gather_mute (mute : a.mute = univ) (l : Link G) (v o x s) :
    Holds X a (fun y l => y.1.1 = (fun _ => none) ∧ l = log) log (ByteBlame.gather l v o x s) :=
  (gather_some (fun j => .inl (mute ▸ mem_univ j)) l v o x s).mono fun _ _ h => ⟨h.1.trans (funext fun j => if_pos (mute ▸ mem_univ j)), h.2⟩
theorem goes_words (mute : a.mute = univ) (t : MoulinMajority.Task G) (i v o x) : Goes X a log (words t i v o x) (Gives fun y l => y.1 = [] ∧ l = log) := by
  refine (goes_game (P := fun y l => y.1 = (fun _ => none) ∧ l = log) (gather_mute mute _ v o x)).bind ?_
  rintro ⟨_, c⟩ _ ⟨rfl, rfl⟩
  simp only [Option.map_none, List.filterMap_none, List.not_mem_nil, false_and, exists_false, if_false]
  exact goes_pure ⟨_, rfl, rfl, rfl⟩
theorem goes_drawn (n) : Goes X a log (game (ByteBlame.drawn n)) (Gives fun y l => y.length = n ∧ l = log) :=
  goes_game fun _ => .draw fun _ => .ret ⟨List.length_ofFn, rfl⟩

def committeeAt (r : Bytes) : Bytes := encode [label "cohort", r]
def imageAt (X : Tables) (key : KeyInfo) : Bytes :=
  encode [label "image", MoulinMajority.pack [(true, 1536)] (ofQ (nth ((X.ora (.a key.rho)).app fun n => (ofQ (nth key.t) n).2)))]
def keyIn (X : Tables) (key : KeyInfo) : Bytes :=
  encode [label "key", List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t)), List.ofFn (X.call (.hash (imageAt X key)))]
def Tame (X : Tables) (key : KeyInfo) (r : Bytes) (l : List Point) : Prop :=
  l ⊆ [.inl (.a key.rho), .inr (.hash (committeeAt r)), .inr (.hash (imageAt X key)), .inr (.hash (keyIn X key))]
theorem hashes (w y) : Computes X (hashAt w y) (X.hashed w y) := (computes_fn _).map _
variable {k : Kit G} {files : Bytes × Bytes}
theorem opens_runs (S : List (Party G)) (i) (K : ℕ) (ok : Indexed k (.batch S.toFinset a.key K) i) (hS : (Task.batch S.toFinset a.key K : MoulinMajority.Task G).partyList = S)
    {nu dr : Bytes} (hnu : nu.length = 64) (hdr : dr.length = 64) : ∃ l s task, Tame X a.key files.1 l ∧
      Runs X (opens a.key files.1 files.2 (S.map G.point) K (nu, dr)).run l (some (some (s, task))) ∧
      s.inquiry = none ∧ s.found = {} ∧ s.owing = S ∧ s.t = .batch S.toFinset a.key K ∧ s.opened ≠ 0 ∧ s.noted = [] ∧ s.round.isSome ∧ s.whole = s.t := by
  set t : MoulinMajority.Task G := .batch S.toFinset a.key K with ht
  set parts := [version, le 1 2, le 1 K, X.hashed "cohort" [files.1], counted (S.map G.point), ((decodeParts files.2).getD []).getD 1 [], keyAt X a.key] with hp
  have seats : (G.members a.key.committee).filter (G.point · ∈ S.map G.point) = S.toFinset := by
    ext j
    rw [mem_filter, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨u, b, hb, e⟩ => ?_, fun u => ⟨ok.batch.1.1 (List.mem_toFinset.2 u), j, u, rfl⟩⟩
    exact (ok.ok.1.2 a.key.committee).1.injOn (ok.batch.1.1 (List.mem_toFinset.2 hb)) u e ▸ hb
  let D : RunState G := { l := Early.first t i parts, key := a.key, nu := nu, dr := dr }
  let s : Session G := { t := t, job := .batch D, log := some { parts := parts } }
  obtain ⟨x, f, fl⟩ : ∃ x f, t.plan.party t i = .send x f := ⟨_, _, rfl⟩
  have sh : Shape 17 (.send x f) 0 := fl ▸ shape_party ok.kind2
  obtain _ | _ | ⟨-, sp, st, sh⟩ := sh
  have C : Chron X (Early.first t i parts) [] (Early.first t i parts) (.send x f) := fl ▸ Chron.start
  have S₀ := stood ok.kind2 C
  have d : Desks t a.key nu dr [] (Early.first t i parts) D := ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, rfl⟩
  have bo := computes_boarding (r := {}) ok.kind2 S₀ d nofun
  have R : Rest X s.job.run ((s.tape ++ (none : Option Cargo).toList).map Cargo.got) (stepsFrom (.send x f) D) :=
    (rest_refl _).of_eq (fl ▸ job_batch D)
  rw [steps_send] at R
  have R' := Rest.send R (by rw [lively_eq st]; exact bo)
  rw [lively_eq st, sp] at R'
  have run := runOn_trade (s := s) rfl (sound_at ok S₀ (by simp) (word_fits ok.kind2 rfl hnu hdr _)) rfl R'
  have none' : stepped X s none = [] := by
    show asked X (Job.batch D).run.run (taped []) = []
    rw [job_batch, show D.l.task.plan.party D.l.task D.l.party = .send x f from fl, steps_send]
    rfl
  rw [none'] at run
  set b := boardAt (Early.first t i parts) (wordAt X a.key nu dr (Early.first t i parts) [] {}) with hb
  obtain ⟨L, olds⟩ : ∃ L, t.partyList = i :: L := by
    have := ok.least
    cases e : t.partyList with
    | nil => rw [e] at this; cases this
    | cons a L => rw [e] at this; cases this; exact ⟨_, rfl⟩
  rw [opens]
  simp only [seats, if_true, List.append_nil, List.cons_append, List.nil_append]
  rw [show (Task.batch S.toFinset a.key K).partyList = i :: L from olds]
  refine ⟨_, Session.board { s with tape := s.tape ++ [] } b, encode parts, ?_, runs_bind (runs_compute (a := keyAt X a.key)
    ((computes_ora _).bind ((hashes _ _).bind (hashes _ _)))) (runs_bind (l' := [] ++ []) (runs_compute (hashes _ _)) ?_),
    rfl, rfl, ?_, rfl, nofun, rfl, rfl, rfl⟩
  · show Tame X a.key files.1 [.inr (.hash (committeeAt files.1)), .inr (.hash (keyIn X a.key)), .inr (.hash (imageAt X a.key)), .inl (.a a.key.rho)]
    simp [Tame]
  · refine runs_map (a := some (some _)) (runs_map (a := some (some none, _)) ?_)
    rw [Session.turn, if_pos ⟨rfl, rfl⟩]
    exact runs_bind run (runs_pure _)
  · rw [← hS]
    refine List.filter_eq_self.2 fun j m => ?_
    simp [Session.board, Round.new, s]
theorem goes_batch (mute : a.mute = univ) (S : List (Party G)) (i) (ok : Indexed k (.batch S.toFinset a.key 4) i)
    (hS : (Task.batch S.toFinset a.key 4 : MoulinMajority.Task G).partyList = S) (tame : Tame X a.key files.1 log) (n) :
    Goes X a log (batch ofModel i (model k.K a.key) a files S 4 n)
      (Gives fun y l => y = (some { silent := S.map G.point }, false, []) ∧ Tame X a.key files.1 l) := by
  unfold batch
  rw [if_neg fun u => absurd u.1 (by decide)]
  refine (goes_drawn 64).bind ?_
  rintro nu _ ⟨hnu, rfl⟩
  refine (goes_drawn 64).bind ?_
  rintro dr l ⟨hdr, rfl⟩
  obtain ⟨l', s, task, tm, run, iq, fd, ow, -⟩ := opens_runs (X := X) (files := files) S i 4 ok hS hnu hdr
  refine goes_call run ?_
  have tm' : Tame X a.key files.1 (l' ++ l) := List.append_subset.2 ⟨tm, tame⟩
  generalize l' ++ l = l₂ at tm'
  dsimp only
  erw [show (20 : ℕ) = 19 + 1 from rfl, rounds, ok.kind2.stage, LawfulMonad.bind_assoc]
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
  simp only [beyond, pure_bind, List.length_nil, show (4 : Size).slots = 0 from rfl, Nat.ofNat_pos, if_true]
  exact goes_pure ⟨_, rfl, rfl, tm'⟩
theorem goes_named {c} (hc : c ∈ G.corrupt) (mute : a.mute = univ.erase c) (said : a.said c = [0]) (S : List (Party G)) (mc : c ∈ S) (i)
    (ok : Indexed k (.batch S.toFinset a.key 4) i) (hS : (Task.batch S.toFinset a.key 4 : MoulinMajority.Task G).partyList = S) (more : S.filter (· ≠ c) ≠ [])
    (tame : Tame X a.key files.1 log) (n) : Goes X a log (batch ofModel i (model k.K a.key) a files S 4 n)
      (Gives fun y l => y = (some { blamed := [G.point c], silent := (S.filter (· ≠ c)).map G.point }, false, []) ∧ Tame X a.key files.1 l) := by
  set t : MoulinMajority.Task G := .batch S.toFinset a.key 4 with ht
  have nd : S.Nodup := hS ▸ sort_nodup _ _
  unfold batch
  rw [if_neg fun u => absurd u.1 (by decide)]
  refine (goes_drawn 64).bind ?_
  rintro nu _ ⟨hnu, rfl⟩
  refine (goes_drawn 64).bind ?_
  rintro dr l ⟨hdr, rfl⟩
  obtain ⟨l', s, task, tm, run, iq, fd, ow, st, op, nt, fl, wh⟩ := opens_runs (X := X) (files := files) S i 4 ok hS hnu hdr
  replace st : s.t = t := st
  obtain ⟨F, fl⟩ := Option.isSome_iff_exists.1 fl
  refine goes_call run ?_
  have tm' : Tame X a.key files.1 (l' ++ l) := List.append_subset.2 ⟨tm, tame⟩
  generalize l' ++ l = l₂ at tm'
  dsimp only
  erw [show (20 : ℕ) = 19 + 1 from rfl, rounds, ok.kind2.stage, LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  rw [LawfulMonad.bind_assoc]
  have wd (v o x) : Goes X a l₂ (words t i v o x) (Gives fun y l => y.1 = [(G.point c, [0])] ∧ l = l₂) := by
    refine (goes_game (P := fun y l => y.1 = (fun j => if j ∈ a.mute then none else some (a.said j)) ∧ l = l₂)
      (gather_some (fun j => by by_cases e : j = c <;> simp [mute, e, hc]) _ v o x)).bind ?_
    rintro ⟨_, c'⟩ _ ⟨rfl, rfl⟩
    have e : (t.partyList.filterMap fun j => (if j ∈ a.mute then none else some (a.said j)).map (G.point j, ·)) = [(G.point c, [0])] := by
      rw [hS, List.filterMap_congr (g := fun j => if j = c then some (G.point c, [0]) else none) fun j _ => by by_cases e : j = c <;> simp [mute, e, said]]
      obtain ⟨u, w, rfl⟩ := List.append_of_mem mc
      have := List.nodup_middle.1 nd
      rw [List.filterMap_append, List.filterMap_cons, if_pos rfl, List.filterMap_eq_nil_iff.2, List.filterMap_eq_nil_iff.2]
      · rfl
      all_goals intro j m; rw [if_neg]; rintro rfl; simp [m] at this
    simp only [e]
    rw [if_neg (by simp)]
    exact goes_pure ⟨_, rfl, rfl, rfl⟩
  refine (wd _ _ _).bind ?_
  rintro ⟨_, c'⟩ _ ⟨rfl, rfl⟩
  dsimp only
  rw [if_neg (not_not.2 (congrArg (List.map G.point) (ow.trans hS.symm)))]
  have inj (j) (m : j ∈ S) (e : G.point j = G.point c) : j = c :=
    (ok.ok.1.2 a.key.committee).1.injOn (ok.batch.1.1 (List.mem_toFinset.2 m)) (ok.batch.1.1 (List.mem_toFinset.2 mc)) e
  have seat : s.party (G.point c) = some c := by
    rw [Session.party, st, hS]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, mc, decide_eq_true rfl⟩ : (S.find? (G.point · = G.point c)).isSome)
    rw [hb, inj b (List.mem_of_find?_eq_some hb) (by simpa using List.find?_some hb)]
  have all : ∀ j ∈ S, F.taken j = false := fun j m => by
    simp only [Session.owing, iq, fl, Round.owing] at ow
    rw [st, hS] at ow
    simpa using List.filter_eq_self.1 ow j m
  have left : Round.owing s.t { F with taken := Function.update F.taken c true } = S.filter (· ≠ c) := by
    rw [Round.owing, st, hS]
    exact List.filter_congr fun j m => by by_cases e : j = c <;> simp [e, all j m]
  have bl : blame s.whole c [0] s.found = { blamed := [G.point c] } := by
    rw [blame, List.find?_eq_none.2, fd]; · rfl
    intro j _
    have := ok.ok.1.1 j
    intro e
    have e := congrArg (fun l : Bytes => (l.getD 0 0).val) (of_decide_eq_true e)
    simp [le] at e
    omega
  have kp : c ∈ s.t.signers := by rw [st, ok.kind2.signers]; exact List.mem_toFinset.2 mc
  obtain ⟨s', cm, iq', fd', ow'⟩ : ∃ s', s.onParty (G.point c) (s.takeComplaint · [0]) = pure (.waits, s') ∧ s'.inquiry = none ∧
      s'.found = { blamed := [G.point c] } ∧ s'.owing = S.filter (· ≠ c) := by
    simp only [Session.onParty, seat, Option.bind_some, Session.takeComplaint, if_neg op, kp, not_true, false_and, iq, Option.isSome_none, Bool.false_eq_true, if_false,
      Session.note, nt, List.not_mem_nil, fl, Option.isNone_some, left, if_neg more, Option.getD_some, bl]
    exact ⟨_, rfl, rfl, rfl, left⟩
  simp only [List.filter_cons, List.filter_nil, List.length_singleton, decide_true, if_true, ne_eq, not_true, decide_false,
    Bool.false_eq_true, if_false, feed, LawfulMonad.bind_assoc]
  rw [show (model k.K a.key).run.complaint s (G.point c) [0] = _ from cm]
  refine goes_call (runs_pure _) ?_
  simp only [pure_bind, onward, List.findSome?_nil, ended, LawfulMonad.bind_assoc, map_eq_pure_bind]
  refine goes_call (runs_pure _) ?_
  simp only [iq', Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, LawfulMonad.bind_assoc]
  have fr : ∃ s'', Runs X (s'.finding k.K true).run [] (some ({ blamed := [G.point c], silent := (S.filter (· ≠ c)).map G.point }, s'')) := by
    rw [Session.finding, iq', fd', ow']; exact ⟨_, runs_pure _⟩
  obtain ⟨s'', fr⟩ := fr
  refine goes_call fr ?_
  simp only [beyond, pure_bind, List.length_nil, show (4 : Size).slots = 0 from rfl, Nat.ofNat_pos, if_true]
  exact goes_pure ⟨_, rfl, rfl, tm'⟩
end Refine.MoulinMajorityFull.Coordinator.Wt
