-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagBumpLaws`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandFacts
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

namespace Tags
open MoulinHelped.Adaptive.Hand
variable {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {t : Task G} {j : Party G} {ε ε' : ℕ → Vals}
  {e e' : Vals} {n : ℕ} {D : Due G}

theorem world_get (Γ : Gap G) (w : World G) (n : ℕ) : (Γ.world w).committed[n]? = w.committed[n]?.map fun y => (y.1, y.2 + Γ.pre n) :=
  List.getElem?_mapIdx ..
theorem world_rids (Γ : Gap G) (w : World G) : (Γ.world w).committed.map (·.1) = w.committed.map (·.1) :=
  List.ext_getElem? fun n => by rw [List.getElem?_map, List.getElem?_map, world_get]; cases w.committed[n]? <;> rfl
theorem world_length (Γ : Gap G) (w : World G) : (Γ.world w).committed.length = w.committed.length := List.length_mapIdx
theorem of_rids {w w' : World G} (h : w'.committed.map (·.1) = w.committed.map (·.1)) (n : ℕ) : w'.of n = w.of n := by
  have e (w : World G) : w.of n = ((w.committed.map (·.1)).take n).countP (·.1 matches .keygen _) := by
    rw [← List.map_take, List.countP_map]; rfl
  rw [e, e, h]
theorem world_of (Γ : Gap G) (w : World G) (n : ℕ) : (Γ.world w).of n = w.of n := of_rids (world_rids Γ w) n
theorem taskAt_world (Γ : Gap G) (w : World G) : taskAt (Γ.world w) = taskAt w := funext fun n => by
  rw [taskAt, taskAt, world_get]; cases w.committed[n]? <;> rfl
theorem shift_world (Γ : Gap G) (w : World G) (ε : ℕ → Vals) : shift (Γ.world w) ε = shift w ε := by rw [shift, taskAt_world]; rfl
theorem shift_congr {w w' : World G} (h : w'.committed = w.committed) (ε : ℕ → Vals) : shift w' ε = shift w ε := by
  have : taskAt w' = taskAt w := funext fun n => by rw [taskAt, taskAt, h]
  rw [shift, this]; rfl
theorem world_world (Γ Γ' : Gap G) (w : World G) : Γ'.world (Γ.world w) = Gap.world ⟨Γ.pre + Γ'.pre, 0, 0⟩ w := by
  refine congrArg (fun p => { w with committed := p }) (List.ext_getElem? fun n => ?_)
  refine (world_get Γ' (Γ.world w) n).trans (Eq.trans ?_ (world_get ⟨Γ.pre + Γ'.pre, 0, 0⟩ w n).symm)
  rw [world_get]; cases w.committed[n]?
  · rfl
  · exact congrArg (fun v => some (_, v)) (add_assoc ..)
theorem world_congr {Γ Γ' : Gap G} (h : ∀ n < w.committed.length, Γ'.pre n = Γ.pre n) : Γ'.world w = Γ.world w := by
  refine congrArg (fun p => { w with committed := p }) (List.ext_getElem? fun n => ?_)
  refine (world_get Γ' w n).trans (Eq.trans ?_ (world_get Γ w n).symm)
  rcases e : w.committed[n]? with _ | y
  · rfl
  · rw [h n (List.getElem?_eq_some_iff.1 e).1]
theorem state_get (Γ : Gap G) (s : State G) (c : ℕ) : (Γ.state s).runs[c]? = s.runs[c]?.map Γ.run := List.getElem?_map ..
theorem sane_passed (h : w.Sane Task.plan) {p} (e : p.map (·.1) = w.committed.map (·.1)) : World.Sane Task.plan { w with committed := p } where
  runs c a ha := let F := h.runs c a ha; ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩
  count := h.count
  tables := h.tables
  tags := h.tags
  passed := by rw [show World.committed { w with committed := p } = p from rfl, e]; exact h.passed
  seen := h.seen
theorem owes_passed (o : w.Owes ds) {p} (e : p.map (·.1) = w.committed.map (·.1)) : World.Owes { w with committed := p } ds := by
  have l : p.length = w.committed.length := by simpa using congrArg List.length e
  refine List.forall₂_iff_get.2 ⟨o.length_eq.trans l.symm, fun n h1 h2 => ?_⟩
  have h3 : n < w.committed.length := o.length_eq ▸ h1
  have x := (List.forall₂_iff_get.1 o).2 n h1 h3
  refine ⟨x.1.trans (congrArg some ?_), x.2.1, x.2.2, x.2.3, x.2.4, x.2.5⟩
  have := congrArg (·[n]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (show n < p.length from h2), Option.map_some,
    Option.some.injEq] at this
  exact this.symm

theorem bump_zero (t : Task G) : bump t 0 = 0 := by funext j; cases t <;> simp [bump, cat_zero]
theorem lump_zero (t : Task G) : lump t 0 = 0 := by funext j; simp [lump]
theorem bump_add (t : Task G) (e e' : Vals) : bump t (e + e') = bump t e + bump t e' := by
  funext j
  cases t with
  | keygen => simp [bump, Pi.single_add]
  | batch => simp [bump]
  | reshare =>
    have c : cat (5912, 2608) 0 (e + e') = cat (5912, 2608) 0 e + cat (5912, 2608) 0 e' := by rw [← cat_add, add_zero]
    simp only [bump, Pi.add_apply, c, smul_add, Pi.single_add]
    split_ifs
    · rw [Pi.single_add]; abel
    · rw [Pi.single_zero]; abel
theorem lump_add (t : Task G) (e e' : Vals) : lump t (e + e') = lump t e + lump t e' := by
  funext j; simp only [lump, Pi.add_apply]; split_ifs <;> simp [Pi.single_add]
theorem lump_ne (t : Task G) (e : Vals) (j : Party G) {x : Output} (h : x ≠ .tagTest) : lump t e j x = 0 := by
  unfold lump; split_ifs <;> simp [h]
theorem lump_test (hb : ¬ t matches .batch ..) (hj : j ∈ t.testers) (e : Vals) : lump t e j = Pi.single .tagTest (vanishing (land t) j • e) :=
  if_pos ⟨hj, hb⟩
theorem lump_out (h : j ∉ t.testers ∨ t matches .batch ..) (e : Vals) : lump t e j = 0 :=
  if_neg fun c => h.elim (· c.1) c.2
theorem lump_after (t : Task G) : lump t.afterCommit = lump t ∧ bump t.afterCommit = bump t := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨funext₂ fun _ _ => (lump_out (.inr rfl) _).trans (lump_out (.inr rfl) _).symm, rfl⟩, ⟨rfl, rfl⟩]
theorem shift_add (w : World G) (ε ε' : ℕ → Vals) : (shift w ε').world ((shift w ε).world w) = (shift w (ε + ε')).world w :=
  (world_world ..).trans (world_congr fun n _ => (bump_add _ (ε n) (ε' n)).symm)
theorem shift_state (w : World G) (ε : ℕ → Vals) (s : State G) : (shift w ε).state s = { s with runs := s.runs.map (shift w ε).run } := by
  have : (s.stored.map fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • (shift w ε).recs x.2.1.keyNo)) = s.stored :=
    (List.map_congr_left fun x _ => by show (_, _, x.2.2 + _ • (0 : Vals)) = x; rw [smul_zero, add_zero]).trans (List.map_id _)
  rw [Gap.state, this]
theorem run_zero {a : OnlineRun G} (h : lump (taskAt w a.own.1) (ε a.own.1) a.party = 0) : (shift w ε).run a = a := by
  show ({ a with own := (a.own.1, a.own.2 + lump _ _ _) } : OnlineRun G) = a
  rw [h, add_zero]
theorem state_add (w : World G) (ε ε' : ℕ → Vals) (s : State G) : (shift w ε').state ((shift w ε).state s) = (shift w (ε + ε')).state s := by
  rw [shift_state, shift_state, shift_state]
  refine congrArg (fun l => { s with runs := l }) ((List.map_map ..).trans (List.map_congr_left fun a _ => ?_))
  show ({ a with own := (a.own.1, a.own.2 + lump _ _ _ + lump _ _ _) } : OnlineRun G) = { a with own := (a.own.1, a.own.2 + lump _ (_ + _) _) }
  rw [lump_add, add_assoc]; rfl
theorem virt_shift (w : World G) (s : State G) (ε : ℕ → Vals) :
    virt ((shift w ε).world w) ((shift w ε).state s) = (shift (virt w s) ε).world (virt w s) := by
  rw [virt, virt, shift_world, shift_world, shift_add, shift_add, add_comm]; rfl
theorem virt_passed {w w' : World G} (h : w'.committed = w.committed) (s : State G) : (virt w' s).committed = (virt w s).committed := by
  show w'.committed.mapIdx _ = w.committed.mapIdx _
  rw [h, shift_congr h]
theorem crowds_passed {w w' : World G} (h : w'.committed = w.committed) : w'.crowds ds = w.crowds ds := by
  simp only [World.crowds, World.of, h]

theorem fill_add (t : Task G) (j : Party G) (k k' : Vals) (o o' : OutputShares) : fill t j (k + k') (o + o') = fill t j k o + fill t j k' o' := by
  funext x
  cases t with
  | keygen => rfl
  | batch =>
    by_cases e : x = .key
    · subst e; simp only [fill, Pi.add_apply, update_self]; exact (cutL _).map_add ..
    · simp only [fill, Pi.add_apply, update_of_ne e]
  | reshare S =>
    by_cases e : j ∈ S
    · cases x <;> simp only [fill, e, decide_true, Pi.add_apply, add_zero]
      rw [add_sub_add_comm]; exact (cutL _).map_add ..
    · cases x <;> simp only [fill, e, decide_false, Pi.add_apply, add_zero]
      exacts [(cutL _).map_add .., rfl]
def turned (e : Vals) (C : Crowd G) : Crowd G := { C with E := fun j => C.E j + fill C.t j 0 (bump C.t e j) }
theorem fill_zero (t : Task G) (j : Party G) : fill t j 0 0 = 0 := by
  have := fill_add t j 0 0 0 0
  rw [add_zero, add_zero] at this; exact left_eq_add.1 this
theorem turned_zero (C : Crowd G) : turned 0 C = C := by simp only [turned, bump_zero, Pi.zero_apply, fill_zero, add_zero]
theorem old_pad (S k ρ) (e : Vals) (j : Party G) :
    cut (5912, 2608) (bump (.reshare S k ρ) e j .pad - bump (.reshare S k ρ) e j .part) = 0 := by
  have z : cut (5912, 2608) (0 : Vals) = 0 := map_zero (cutL _)
  have : bump (.reshare S k ρ) e j .pad = 0 ∧ bump (.reshare S k ρ) e j .part =
    if (Task.reshare S k ρ).IsLeader j then cat (5912, 2608) 0 e else 0 := by simp [bump]
  rw [this.1, this.2, zero_sub, ← cutL_apply, map_neg, cutL_apply]
  split_ifs
  · rw [cut_cat, z, neg_zero]
  · rw [z, neg_zero]
theorem fill_bump (ok : t.Ok) (hj : j ∈ t.parties ∪ t.receivers) (e : Vals) : fill t j 0 (bump t e j) = lump t e j := by
  cases t with
  | keygen ρ => exact (lump_test (t := .keygen ρ) Bool.false_ne_true (by simpa [Task.receivers, Task.testers] using hj) e).symm
  | batch => exact (fill_zero ..).trans (lump_out (.inr rfl) e).symm
  | reshare S k ρ =>
    have te : (Task.reshare S k ρ : Task G).testers = G.members ρ := if_neg ok.2.2.2.2.2.ne_empty
    funext x
    by_cases c : j ∈ S
    · rw [lump_out (.inl (te ▸ disjoint_left.1 (disjoint_old_new ok) c))]
      cases x <;> simp only [fill, c, decide_true, Pi.zero_apply]
      exact old_pad ..
    · rw [lump_test (t := .reshare S k ρ) Bool.false_ne_true (te.symm ▸ (show j ∈ G.members ρ from (mem_union.1 hj).resolve_left c))]
      have m : bump (.reshare S k ρ) e j .keyMask = cat (5912, 2608) 0 (vanishing ρ j • e) := by simp [bump, ← cat_smul]
      cases x <;> simp only [fill, c, decide_false, m, land, skip_cat, Pi.single_eq_same]
      case keyMask => rw [cut_cat, Pi.single_eq_of_ne (show Output.keyMask ≠ .tagTest from nofun)]; exact map_zero (cutL _)
      all_goals simp [bump]
theorem task_due (o : w.Owes ds) (h : ds[n]? = some D) : taskAt w n = D.base.task := by
  obtain ⟨y, hy, -, ty⟩ := owes_get o h
  rw [taskAt, hy]; exact ty
theorem crowdOf_shift (o : w.Owes ds) (h : ds[n]? = some D) : crowdOf ((shift w ε).world w) n D = turned (ε n) (crowdOf w n D) := by
  obtain ⟨y, hy, -, ty⟩ := owes_get o h
  simp only [crowdOf, turned, world_of, world_get, hy, Option.map_some, Option.elim, Crowd.mk.injEq, true_and, Pi.add_apply]
  funext j
  rw [← add_assoc, ← fill_add, add_zero]
  show _ = fill _ _ _ (_ + bump D.base.afterCommit.task _ j)
  rw [Transcript.after_t, (lump_after _).2, ← task_due o h]; rfl
theorem crowds_shift (o : w.Owes ds) (n : ℕ) : (((shift w ε).world w).crowds ds)[n]? = (w.crowds ds)[n]?.map (turned (ε n)) := by
  rw [crowds_get, crowds_get]
  rcases h : ds[n]? with _ | D
  exacts [rfl, congrArg some (crowdOf_shift o h)]
theorem lump_crowd (o : w.Owes ds) (h : (w.crowds ds)[n]? = some C) : lump (taskAt w n) = lump C.t := by
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 ((crowds_get n).symm.trans h)
  rw [task_due o hD]; show _ = lump D.base.afterCommit.task; rw [Transcript.after_t, (lump_after _).1]
end Tags
end MoulinHelped.Adaptive
