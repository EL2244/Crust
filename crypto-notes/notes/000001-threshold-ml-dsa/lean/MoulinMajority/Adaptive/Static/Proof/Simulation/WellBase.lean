-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.WellBase`.
import MoulinMajority.Adaptive.Static.Proof.Packed.UpAfter
import MoulinMajority.Adaptive.Static.Proof.Simulation.TidyMoves
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_pure)
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {cs : List (Crowd G)} {D : Due G}
  {t : Task G} {j : Party G} {d d' : Transcript G} {n c : ℕ} {a : OnlineRun G}

def crowdOf (w : World G) (n : ℕ) (D : Due G) : Crowd G :=
  ⟨n, w.of n, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + w.committed[n]?.elim 0 (·.2 j))⟩
theorem crowds_get (w : World G) (ds : List (Due G)) (n : ℕ) : (w.crowds ds)[n]? = ds[n]?.map (crowdOf w n) :=
  List.getElem?_mapIdx
theorem crowds_length (w : World G) (ds : List (Due G)) : (w.crowds ds).length = ds.length := List.length_mapIdx
theorem crowds_congr (h : w'.committed = w.committed) (ds : List (Due G)) : w'.crowds ds = w.crowds ds := by
  unfold World.crowds World.of; rw [h]
theorem crowds_with (h : ds.length = w.committed.length) (I : SessionId G) (v : Party G → OutputShares) (D : Due G) :
    (w.with I v).crowds (ds ++ [D]) = w.crowds ds ++ [crowdOf (w.with I v) ds.length D] := by
  refine List.ext_getElem? fun n => ?_
  rcases Nat.lt_or_ge n ds.length with lt | ge
  · rw [crowds_get, List.getElem?_append_left lt, List.getElem?_append_left (by rwa [crowds_length]), crowds_get]
    congr 1; funext D'
    simp only [crowdOf, World.of, World.with, List.getElem?_append_left (h ▸ lt), List.take_append_of_le_length (h ▸ lt.le)]
  · rw [crowds_get, List.getElem?_append_right ge, List.getElem?_append_right (by rwa [crowds_length]), crowds_length,
      List.getElem?_singleton, List.getElem?_singleton]
    split_ifs with z
    · rw [show n = ds.length by omega]; rfl
    · rfl
theorem crowds_rids (w : World G) (ds : List (Due G)) : (w.crowds ds).map (·.base.sid) = ds.map (·.base.afterCommit.sid) := by
  refine List.ext_getElem (by simp [crowds_length]) fun n h1 h2 => ?_
  simp only [World.crowds, List.getElem_map, List.getElem_mapIdx]
theorem pays_after (hG : G.Ok) (h : w.Pays D) : D.base.afterCommit.task.Ok ∧ 1 ≤ D.base.afterCommit.past.length ∧
    (D.base.afterCommit.task.receivers = ∅ → 4 ≤ D.base.afterCommit.past.length) ∧ ∀ τ, (D.told τ).isSome → τ < D.base.afterCommit.task.attempts := by
  rw [Transcript.after_t, Task.after_new, Task.after_tries]
  refine ⟨h.ok.after hG, ?_⟩
  by_cases hk : D.base.task.slots = 0
  · rw [Transcript.after_plain hk]; exact ⟨h.long.1, h.long.2, h.told⟩
  · have := h.packed hk
    have := Transcript.after_length hk (by omega)
    exact ⟨by omega, fun _ => by omega, h.told⟩
theorem owes_get (h : w.Owes ds) (hD : ds[n]? = some D) : w.Pays D := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hD
  exact (h.get lt (h.length_eq ▸ lt)).2
theorem mate_of_rid (w : World G) (h : d.sid = d'.sid) (j : Party G) : w.peerRun d j = w.peerRun d' j := by unfold World.peerRun; rw [h]
theorem fill_new (h : j ∉ t.parties) (h' : j ∈ t.receivers) (k k' : Vals) (out : OutputShares) : fill t j k out = fill t j k' out := by
  cases t with
  | reshare S key ρ => funext x; simp only [fill, show j ∉ S from h, not_false_eq_true, if_true]
  | _ => simp [Task.receivers] at h'

theorem share_mem {S key x} (ht : (∃ K, t = .batch S key K) ∨ ∃ ρ, t = .reshare S key ρ) (hj : j ∈ t.parties)
    (h : s.share t j = some x) : (j, key, x) ∈ s.stored := by
  have : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some x := by
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (if_pos hj).symm.trans h
  obtain ⟨⟨j', key', x'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 this
  have := List.find?_some e
  simp only [decide_eq_true_eq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact List.mem_of_find?_eq_some e
theorem share_stays (T : s'.Tidy g cs) (sub : s.stored ⊆ s'.stored) {x} (h : s.share t j = some x) : s'.share t j = some x := by
  have go {S key} (ht : (∃ K, t = .batch S key K) ∨ ∃ ρ, t = .reshare S key ρ) (hj : j ∈ t.parties) :
      (s'.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some x := by
    have m := sub (share_mem ht hj h)
    obtain ⟨⟨j', key', x'⟩, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, by simp⟩ :
      (s'.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [e, Option.map_some, T.share_eq (List.mem_of_find?_eq_some e) m]
  cases t with
  | keygen => exact h
  | batch S key K =>
    unfold State.share at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢ with hj
    exacts [go (.inl ⟨K, rfl⟩) hj, h]
  | reshare S key ρ =>
    unfold State.share at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢ with hj
    exacts [go (.inr ⟨ρ, rfl⟩) hj, h]

def Among (s s' : State G) : Prop := ∀ b ∈ s'.runs, ∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1
theorem Among.trans {s'' : State G} (h : Among s s') (h' : Among s' s'') : Among s s'' := fun b hb =>
  let ⟨a, ha, e, e'⟩ := h' b hb; let ⟨x, hx, f, f'⟩ := h a ha; ⟨x, hx, f.trans e, f'.trans e'⟩
theorem among_set (h : s.runs[c]? = some a) {b : OnlineRun G} (e : a.party = b.party) (e' : a.own.1 = b.own.1)
    (r : s'.runs = s.runs.set c b) : Among s s' := fun x hx =>
  (List.mem_or_eq_of_mem_set (r ▸ hx)).elim (fun hx => ⟨x, hx, rfl, rfl⟩) fun z => ⟨a, List.mem_of_getElem? h, z ▸ e, z ▸ e'⟩
theorem among_ends (h : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch)) : Among s (s.ends g c a p).2 := by
  have r := called_runs g s a p
  unfold State.ends; dsimp only; split
  · rename_i f k _
    exact among_set (b := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) h rfl rfl (by rw [← r]; rfl)
  · rename_i b _
    exact among_set (b := { a with result := b.bind fun p => some (some p) }) h rfl rfl (by
      show List.modify _ _ _ = _
      rw [r, List.modify_eq_set_getElem?, h]; rfl)
  · exact fun b hb => ⟨b, r ▸ hb, rfl, rfl⟩
theorem answer_tidy (hG : G.Ok) (T : s.Tidy g cs) (wide : Bool → X Vals) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, r.2.Tidy g cs ∧ Among s r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.Tidy g cs ∧ Among s s') :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, r.2.Tidy g cs ∧ Among s r.2 := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have goes {c a p} {s' : State G} (ha : s'.runs[c]? = some a) (h : (s'.ends g c a p).2.Tidy g cs) (h' : Among s s') :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, r.2.Tidy g cs ∧ Among s r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨h, h'.trans (among_ends ha p)⟩
  have rf : s.Tidy g cs ∧ Among s s := ⟨T, fun b hb => ⟨b, hb, rfl, rfl⟩⟩
  cases x with
  | ora z => exact same rf
  | look => exact same rf
  | next c r p =>
    rw [answer_next]; split
    · exact same rf
    · rename_i a ha
      have am : Among s (s.put c (OnlineRun.took a r)) := among_set (b := OnlineRun.took a r) ha rfl rfl rfl
      split
      · exact same rf
      · rename_i h; obtain ⟨k, hk⟩ := take_wait h; exact same ⟨(T.took ha hk r).1, am⟩
      · rename_i h; exact goes (put_get ha _) (T.next hG ha h) am
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same rf
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · refine goes (waved_get ..) (T.wave hG ha hk o) fun b hb => ?_
          rcases List.mem_append.1 hb with hb | hb
          · exact among_set (s' := s.put c (OnlineRun.left a pool ts)) (b := OnlineRun.left a pool ts) ha rfl rfl rfl b hb
          · exact ⟨a, List.mem_of_getElem? ha, by rw [List.mem_singleton.1 hb]; exact ⟨rfl, rfl⟩⟩
        · exact same rf
      · exact same rf
end MoulinMajority.Adaptive.Up
