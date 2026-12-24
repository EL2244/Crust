-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.WellBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyShort
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Up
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
  | reshare S key ρ => funext x; simp only [fill, show j ∉ S from h, decide_false]; cases x <;> rfl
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
    exact among_set (b := a.ready b) h rfl rfl (by
      show List.modify _ _ _ = _
      rw [r, List.modify_eq_set_getElem?, h]; rfl)
  · exact fun b hb => ⟨b, r ▸ hb, rfl, rfl⟩
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x : α} {y : β} (h : l.lookup x = some y) : (x, y) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp
def Stays (g : Oracles) (cs : List (Crowd G)) (s s' : State G) : Prop := s'.Tidy g cs ∧ s'.Shorts g cs ∧ Among s s'
theorem among_open (h : s.runs[c]? = some a) {b b' : OnlineRun G} (e : a.party = b.party ∧ a.own.1 = b.own.1)
    (e' : a.party = b'.party ∧ a.own.1 = b'.own.1) (r : s'.runs = s.runs.set c b ++ [b']) : Among s s' := fun x hx => by
  rcases List.mem_append.1 (r ▸ hx) with hx | hx
  · exact among_set (s' := s.put c b) h e.1 e.2 rfl x hx
  · exact ⟨a, List.mem_of_getElem? h, by rw [List.mem_singleton.1 hx]; exact e'⟩
variable (T : s.Tidy g cs) (S : s.Shorts g cs)
include T S
theorem stays_brief (h : s.runs[c]? = some a) {pool ts msg} (hk : a.result = some (some pool)) (o : s.Opens a pool ts)
    (keeper : a.party ∈ a.transcript.task.signers) {y} (hy : (s.briefed c a pool ts msg).Briefly g s.runs.length (a.short ts msg)
      (fastSigning a.transcript.task a.party pool ts msg) y) : Stays g cs s y.2 := by
  obtain ⟨C, hC, -⟩ := T.runs a (List.mem_of_getElem? h)
  obtain ⟨S', key, K, ht, sh, -, -, -, e, T', S₁, fresh⟩ := brief_opens T S (msg := msg) h hC hk o keeper
  rw [e] at hy
  obtain ⟨h1, h2, a', h3, h4, h5⟩ := briefly_keeps (briefed_get ..) hC ht sh T' S₁ fresh hy
  exact ⟨h1, h2, (among_open (s' := s.briefed c a pool ts msg) (b := a.left pool ts) (b' := a.short ts msg) h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl).trans
    (among_set (briefed_get ..) h4.symm (by rw [h5]) h3)⟩
theorem stays_onward (h : s.runs[c]? = some a) {k} (hk : s.fast.waits.lookup c = some k) (r : Broadcast G) {y}
    (hy : (s.onward c a r).Briefly g c (a.on r) (k r 0) y) : Stays g cs s y.2 := by
  obtain ⟨C, hC, S', key, K, ht, sh, -, e, T', S₁, fresh⟩ := brief_goes T S h (lookup_mem hk) r 0
  rw [e] at hy
  obtain ⟨h1, h2, a', h3, h4, h5⟩ := briefly_keeps (onward_get h r) hC ht sh T' S₁ fresh hy
  exact ⟨h1, h2, (among_set (s' := s.onward c a r) (b := a.on r) h rfl rfl rfl).trans (among_set (onward_get h r) h4.symm (by rw [h5]) h3)⟩
theorem took_long (h : s.runs[c]? = some a) {k} (hk : k ∈ a.wait) (r : Broadcast G) : ∃ C ∈ cs[a.own.1]?, ¬ C.Short (a.took r).transcript ∧
    (s.put c (a.took r)).Shorts g cs := by
  obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? h)
  obtain ⟨re, f, hd, -⟩ := F.wait k hk
  have n := Crowd.long_cons re.long re.under (Crowd.not_two hd) r
  exact ⟨C, hC, n, S.set (a' := a.took r) h hC rfl re.long n rfl rfl⟩
theorem answer_tidy (hG : G.Ok) (wide : Bool → X Vals) {pad : Pad G} (fits : Pad.Fits g pad) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Stays g cs s r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Stays g cs s s') :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Stays g cs s r.2 := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have goes {c a p C} {s' : State G} (ha : s'.runs[c]? = some a) (h : (s'.ends g c a p).2.Tidy g cs) (S' : s'.Shorts g cs)
      (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (h' : Among s s') :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c p s')).support, Stays g cs s r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨h, S'.ends ha hC n p, h'.trans (among_ends ha p)⟩
  have rf : Stays g cs s s := ⟨T, S, fun b hb => ⟨b, hb, rfl, rfl⟩⟩
  cases x with
  | ora z => exact same rf
  | look => exact same rf
  | peek c r => rw [fixed_peek]; exact same rf
  | next c r p =>
    rw [answer_next]; split
    · exact same rf
    · rename_i a ha
      have am : Among s (s.put c (OnlineRun.took a r)) := among_set (b := OnlineRun.took a r) ha rfl rfl rfl
      split
      · exact same rf
      · rename_i h; obtain ⟨k, hk⟩ := take_wait h
        obtain ⟨C, -, -, S'⟩ := took_long T S ha hk r
        exact same ⟨(T.took ha hk r).1, S', am⟩
      · rename_i h; obtain ⟨k, hk⟩ := take_wait h
        obtain ⟨C, hC, n, S'⟩ := took_long T S ha hk r
        exact goes (put_get ha _) (T.next hG ha h) S' hC n am
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same rf
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? ha)
          have n := ((truth G g s cs hG T a (List.mem_of_getElem? ha) C hC).2 pool ts msg hk o.1 o.2.1 o.2.2.1).2.1.long
          have n' := (F.kept pool hk).1.long
          exact goes (waved_get ..) (T.wave hG ha hk o) ((S.set (s' := s.put c (a.left pool ts)) (a' := a.left pool ts) ha hC rfl n' n' rfl rfl).add
            (a := a.wave ts msg) hC n rfl rfl) hC n (among_open (b := a.left pool ts) (b' := a.wave ts msg) ha ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl)
        · exact same rf
      · exact same rf
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same rf
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · exact fun r hr => stays_brief T S ha hk o.1 o.2 (briefly_of g wide fits (briefed_get ..) x _ r hr)
        · exact same rf
      · exact same rf
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha hk; exact fun y hy => stays_onward T S ha hk r (briefly_of g wide fits (onward_get ha r) x _ y hy)
    · exact same rf
end MoulinHelped.Adaptive.Up
