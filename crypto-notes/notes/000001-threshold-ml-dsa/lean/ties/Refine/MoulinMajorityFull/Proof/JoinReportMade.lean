import Refine.MoulinMajorityFull.Proof.JoinLinkedCore
import Refine.MoulinMajorityFull.Proof.JoinReportSpec
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.MoulinMajorityFull.Rooting
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Cored
variable {G : Setup} {α β : Type} {P : KeyInfo → Prop}

theorem mono {Q : KeyInfo → Prop} (e : ∀ key, P key → Q key) {F : PostCommit G α} (h : StoresOnly P F) : StoresOnly Q F := by
  induction F with
  | ask x k ih => exact ⟨fun key sh u => e _ (h.1 key sh u), fun y => ih y (h.2 y)⟩
  | send m k ih => exact fun r l => ih r l (h r l)
  | _ => trivial
theorem s_bind {F : PostCommit G α} {g : α → PostCommit G β} (hF : StoresOnly P F) (hg : ∀ a, StoresOnly P (g a)) : StoresOnly P (F >>= g) := by
  induction F with
  | done b => exact hg b
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (hF r l)
  | ask x k ih => exact ⟨hF.1, fun y => ih y (hF.2 y)⟩
theorem s_pure (a : α) : StoresOnly P (pure a : PostCommit G α) := trivial
theorem s_map {F : PostCommit G α} (g : α → β) (hF : StoresOnly P F) : StoresOnly P (g <$> F) :=
  s_bind (g := fun a => pure (g a)) hF fun _ => trivial
theorem s_round (m : Outgoing G OutputShares) : StoresOnly P (exchange m : PostCommit G _) := fun _ _ => trivial
theorem s_require (p : Prop) : StoresOnly P (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem s_fitted (s f l) : StoresOnly P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem s_listing (i s e x st) : StoresOnly P (listing i s e x st : PostCommit G _) := fun _ _ => trivial
theorem s_ask (x : Ask) (h : ∀ key sh, x ≠ .store key sh) : StoresOnly P (ask x : PostCommit G _) :=
  ⟨fun key sh e => absurd e (h key sh), fun _ => trivial⟩
theorem s_opened (u : MoulinMajority.Task G) (i x st) : StoresOnly P (openChecked u i x st) :=
  s_bind (s_listing _ _ _ _ _) fun _ => s_bind (s_fitted _ _ _) fun _ => trivial
theorem s_spread (u : MoulinMajority.Task G) (i n x more st) : StoresOnly P (openBatched u i n x more st) :=
  s_bind (s_round _) fun _ => s_bind (s_fitted _ _ _) fun _ => s_bind (s_listing _ _ _ _ _) fun _ => s_bind (s_fitted _ _ _) fun _ => trivial
theorem s_storing (s : Finset (Party G)) (key share) (h : P key) : StoresOnly P (storing s key share) :=
  ⟨fun _ _ e => by cases e; exact h, fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
theorem s_keygen (u : MoulinMajority.Task G) (i rid no of) (h : ∀ key : KeyInfo, key.runNo = no → key.keyNo = of → P key) : StoresOnly P (keygenFinish u i rid no of) := by
  unfold keygenFinish
  repeat' first
    | with_reducible first
      | exact s_pure _ | exact s_round _ | exact s_require _ | exact s_fitted _ _ _ | exact s_listing _ _ _ _ _ | exact s_opened _ _ _ _
      | exact s_spread _ _ _ _ _ _ | exact s_storing _ _ _ (h _ rfl rfl) | refine s_ask _ ?_ | refine s_bind ?_ fun _ => ?_
    | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem s_loading (u : MoulinMajority.Task G) (i key word told) : StoresOnly P (openMaskedKey u i key word told) := by
  unfold openMaskedKey
  repeat' first
    | with_reducible first
      | exact s_pure _ | exact s_round _ | exact s_require _ | exact s_fitted _ _ _ | exact s_listing _ _ _ _ _ | exact s_opened _ _ _ _
      | exact s_spread _ _ _ _ _ _ | refine s_ask _ ?_ | refine s_bind ?_ fun _ => ?_
    | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem s_resharing (u : MoulinMajority.Task G) (i key ρ no) (h : P { key with runNo := no, committee := ρ }) : StoresOnly P (resharing u i key ρ no) := by
  unfold resharing
  repeat' first
    | with_reducible first
      | exact s_pure _ | exact s_round _ | exact s_require _ | exact s_fitted _ _ _ | exact s_listing _ _ _ _ _ | exact s_opened _ _ _ _
      | exact s_spread _ _ _ _ _ _ | exact s_storing _ _ _ h | refine s_ask _ ?_ | refine s_bind ?_ fun _ => ?_
    | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem s_signing (u : MoulinMajority.Task G) (i p ts m) : StoresOnly P (signing u i p ts m) := by
  unfold signing
  repeat' first
    | with_reducible first
      | exact s_pure _ | exact s_round _ | exact s_require _ | exact s_fitted _ _ _ | exact s_listing _ _ _ _ _ | exact s_opened _ _ _ _
      | exact s_spread _ _ _ _ _ _ | refine s_ask _ ?_ | refine s_bind ?_ fun _ => ?_
    | split | exact fun _ _ => trivial | exact nofun | dsimp only

def Grows (z z' : GameState G) : Prop := z.1.committed <+: z'.1.committed ∧ ∀ y ∈ z.2.stored, y ∈ z'.2.stored
theorem Grows.refl (z : GameState G) : Grows z z := ⟨List.prefix_rfl, fun _ h => h⟩
theorem Grows.trans {a b c : GameState G} (h : Grows a b) (h' : Grows b c) : Grows a c := ⟨h.1.trans h'.1, fun y u => h'.2 y (h.2 y u)⟩
theorem Grows.numbered {z z' : GameState G} (h : Grows z z') {key} (n : Numbered z key) : Numbered z' key := by
  obtain ⟨t, e⟩ := h.1
  obtain ⟨⟨x, hx, m⟩, u⟩ := n
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  exact ⟨⟨x, by rw [← e, List.getElem?_append_left lt]; exact hx, m⟩, by rw [← e, List.take_append_of_le_length lt.le]; exact u⟩
theorem Grows.rooted {z z' : GameState G} (h : Grows z z') {key} (n : Rooted z key) : Rooted z' key :=
  let ⟨y, a, b, c⟩ := n; ⟨y, h.2 y a, h.numbered b, c⟩
abbrev Fit (z : GameState G) (key : KeyInfo) : Prop := Numbered z key ∨ Rooted z key
theorem Grows.fit {z z' : GameState G} (h : Grows z z') (key) (n : Fit z key) : Fit z' key := n.imp h.numbered h.rooted
def Next (z z' : GameState G) : Prop := CoreMade z' ∧ Grows z z'
theorem Next.trans {a b c : GameState G} (h : Next a b) (h' : Next b c) : Next a c := ⟨h'.1, h.2.trans h'.2⟩
theorem next_of {z z' : GameState G} (h : CoreMade z) (g : Grows z z') (recs : ∀ y ∈ z'.2.stored, y ∈ z.2.stored ∨ Fit z y.2.1)
    (early : ∀ a ∈ z'.1.runs, (∃ b ∈ z.1.runs, b.transcript.task = a.transcript.task) ∨ ∀ S key ρ, a.transcript.task = .reshare S key ρ → Rooted z key)
    (late : ∀ a ∈ z'.2.runs, ∀ k ∈ a.wait, (∃ b ∈ z.2.runs, k ∈ b.wait) ∨ ∀ r l, StoresOnly (Fit z) (k r l)) : Next z z' :=
  ⟨⟨fun y hy => (recs y hy).elim (fun u => g.rooted (h.1 y u)) fun u => u.elim (fun n => ⟨y, hy, g.numbered n, rfl, rfl, rfl⟩) g.rooted,
    fun a ha S key ρ e => g.rooted ((early a ha).elim (fun ⟨b, hb, u⟩ => h.2.1 b hb S key ρ (u.trans e)) fun u => u S key ρ e),
    fun a ha k hk r l => mono g.fit ((late a ha k hk).elim (fun ⟨b, hb, u⟩ => h.2.2 b hb k u r l) fun u => u r l)⟩, g⟩
theorem next_late {w : MoulinMajority.World G} {s s' : State G} (h : CoreMade (w, s)) (recs : s'.stored = s.stored)
    (late : ∀ a ∈ s'.runs, ∀ k ∈ a.wait, (∃ b ∈ s.runs, k ∈ b.wait) ∨ ∀ r l, StoresOnly (Fit (w, s)) (k r l)) : Next (w, s) (w, s') :=
  next_of h ⟨List.prefix_rfl, fun _ u => recs ▸ u⟩ (fun _ u => .inl (recs ▸ u)) (fun a u => .inl ⟨a, u, rfl⟩) late
theorem late_set {s : State G} {c} {a : OnlineRun G} {Q : _ → Prop} (ha : ∀ k ∈ a.wait, Q k) :
    ∀ b ∈ s.runs.set c a, ∀ k ∈ b.wait, (∃ b ∈ s.runs, k ∈ b.wait) ∨ Q k := fun b hb k hk =>
  (List.mem_or_eq_of_mem_set hb).elim (fun u => .inl ⟨b, u, hk⟩) fun u => .inr (ha k (u ▸ hk))
theorem late_add {l : List (OnlineRun G)} {a : OnlineRun G} (ha : a.wait = none) {Q : _ → Prop} (hl : ∀ b ∈ l, ∀ k ∈ b.wait, Q k) :
    ∀ b ∈ l ++ [a], ∀ k ∈ b.wait, Q k := fun b hb =>
  (List.mem_append.1 hb).elim (hl b) fun u => by rw [List.mem_singleton.1 u, ha]; nofun
theorem settle_made (v) (w : MoulinMajority.World G) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) (h : CoreMade (w, s))
    (hF : StoresOnly (Fit (w, s)) F) : All (fun y => Next (w, s) (w, y.2)) (State.settle (hooks v) c F s) := by
  induction F generalizing s with
  | done b =>
    refine .ret (next_late h rfl fun a ha k hk => .inl ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [List.getElem?_modify] at hi
    obtain ⟨a', u, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact ⟨a', List.mem_of_getElem? u, by split at hk <;> exact hk⟩
  | fail => exact .ret ⟨h, .refl _⟩
  | send m k _ =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret ⟨h, .refl _⟩
    · exact .ret (next_late h rfl (late_set (by rintro _ ⟨⟩; exact hF)))
  | ask x k ih =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret ⟨h, .refl _⟩
    refine All.bind (V := fun y => Next (w, s) (w, y.2)) ?_ fun y u =>
      (ih y.1 y.2 u.1 (mono u.2.fit (hF.2 _))).mono fun _ => u.trans
    cases x
    case store key sh =>
      exact .ret (next_of h ⟨List.prefix_rfl, fun _ => List.mem_cons_of_mem _⟩
        (fun y u => (List.mem_cons.1 u).elim (fun z => .inr (z ▸ hF.1 key sh rfl)) .inl)
        (fun a u => .inl ⟨a, u, rfl⟩) fun a u k z => .inl ⟨a, u, z⟩)
    case report => exact .ret ⟨h, .refl _⟩
    all_goals exact (all_true _).map fun _ _ => ⟨h, .refl _⟩
theorem enter_made (v) (w : MoulinMajority.World G) (e : Entry G) (s : State G) (h : CoreMade (w, s))
    (make : e.transcript.task matches .keygen _ → ∀ key : KeyInfo, key.runNo = e.runNo → key.keyNo = e.keyNo → Numbered (w, s) key)
    (hand : ∀ S key ρ, e.transcript.task = .reshare S key ρ → Rooted (w, s) key) :
    All (fun y => Next (w, s) (w, y.2)) (State.enter (hooks v) e s) := by
  have fin (p : PostCommit G (Option ReadyBatch)) (hp : StoresOnly (Fit (w, s)) p) (own) : All (fun y => Next (w, s) (w, y.2))
      (State.settle (hooks v) s.runs.length p { s with runs := s.runs ++ [⟨e.party, e.transcript, own, [], none, none⟩] }) :=
    have u := next_late (s' := { s with runs := s.runs ++ [⟨e.party, e.transcript, own, [], none, none⟩] }) h rfl
      (late_add rfl fun b hb k hk => .inl ⟨b, hb, hk⟩)
    (settle_made v w _ p _ u.1 (mono u.2.fit hp)).mono fun _ => u.trans
  unfold State.enter
  dsimp only
  split <;> rename_i u
  · rw [bind_map_left]
    exact (all_true _).bind fun _ _ => fin _ (s_map _ (s_keygen _ _ _ _ _ fun key a b => .inl (make (by rw [u]) key a b))) _
  · exact fin _ (s_map _ (s_loading _ _ _ _ _)) _
  · obtain ⟨y, a, b, c⟩ := hand _ _ _ u
    refine fin _ (s_map _ (s_resharing _ _ _ _ _ ?_)) _
    exact .inr ⟨y, a, b, c⟩
theorem next_early {w w' : MoulinMajority.World G} {s : State G} (h : CoreMade (w, s)) (g : w.committed <+: w'.committed)
    (early : ∀ a ∈ w'.runs, (∃ b ∈ w.runs, b.transcript.task = a.transcript.task) ∨ ∀ S key ρ, a.transcript.task = .reshare S key ρ → Rooted (w, s) key) :
    Next (w, s) (w', s) :=
  next_of h ⟨g, fun _ u => u⟩ (fun _ => .inl) early fun a u k z => .inl ⟨a, u, z⟩
theorem early_set {w : MoulinMajority.World G} {c} {a : PrepRun G} {Q : MoulinMajority.Task G → Prop} (ha : Q a.transcript.task) :
    ∀ b ∈ w.runs.set c a, (∃ b' ∈ w.runs, b'.transcript.task = b.transcript.task) ∨ Q b.transcript.task := fun b hb =>
  (List.mem_or_eq_of_mem_set hb).elim (fun u => .inl ⟨b, u, rfl⟩) fun u => .inr (u ▸ ha)
theorem numbered_at {w : MoulinMajority.World G} {s : State G} {I : SessionId G} (hI : I ∈ w.committed.map (·.1)) (m : I.1 matches .keygen _) (key : KeyInfo)
    (a : key.runNo = (w.committed.map (·.1)).idxOf I) (b : key.keyNo = (w.committed.take ((w.committed.map (·.1)).idxOf I)).countP (·.1.1 matches .keygen _)) :
    Numbered (w, s) key := by
  have lt := List.idxOf_lt_length_of_mem hI
  have e := List.getElem_idxOf lt
  rw [List.getElem_map] at e
  exact ⟨⟨_, by rw [a]; exact List.getElem?_eq_getElem (by simpa using lt), by rw [e]; exact m⟩, a ▸ b⟩
theorem early_made (v) (w : MoulinMajority.World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) (h : CoreMade (w, s))
    (hand : ∀ S key ρ, a.transcript.task = .reshare S key ρ → Rooted (w, s) key) :
    All (fun y => Next (w, s) (y.1.2, y.2)) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  have set (a' : PrepRun G) (e : a'.transcript.task = a.transcript.task) (tags p) (g : w.committed <+: p) :
      Next (w, s) ({ w with runs := w.runs.set c a', tags := tags, committed := p }, s) :=
    next_early h g (early_set (Q := fun t => ∀ S key ρ, t = .reshare S key ρ → Rooted (w, s) key) (e ▸ hand))
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases hI : Transcript.sid _ with _ | I
    · exact .ret (set _ (by rfl) _ _ List.prefix_rfl)
    have t : I.1 = a.transcript.task := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI; rfl
    have after_t : a.transcript.afterCommit.task = a.transcript.task.afterCommit := by
      unfold Transcript.afterCommit
      split_ifs with hk
      · rcases ht : a.transcript.task with _ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | _
        all_goals first | rfl | (rw [ht] at hk; simp [Task.slots] at hk)
      · rfl
    have make_of (m : a.transcript.afterCommit.task matches .keygen _) : a.transcript.task matches .keygen _ := by
      rw [after_t] at m
      revert m
      rcases a.transcript.task with _ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | _ <;> simp [Task.afterCommit]
    have hand_of {S key ρ} (e : a.transcript.afterCommit.task = .reshare S key ρ) : a.transcript.task = .reshare S key ρ := by
      rw [after_t] at e
      revert e
      rcases a.transcript.task with _ | ⟨S', key', ⟨K, _ | k, w⟩⟩ | _ <;> simp [Task.afterCommit]
    have go (p) (g : w.committed <+: p) (mem : I ∈ p.map (·.1)) (told out) :=
      have u := set { a with result := some κ } rfl w.tags p g
      (enter_made v _ ⟨a.party, a.transcript.afterCommit, _, _, told, out⟩ s u.1 (fun m => numbered_at mem (t ▸ make_of m))
        fun S key ρ e => u.2.rooted (hand S key ρ (hand_of e))).mono fun _ => u.trans
    simp only [Option.elim]
    split
    · next x =>
      obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 x
      exact (go _ List.prefix_rfl (List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩) _ _).map fun _ e => e
    · exact (go _ (List.prefix_append _ _) (by simp) _ _).map fun _ e => e
  all_goals exact .ret (set _ (by rfl) _ _ List.prefix_rfl)

theorem core_made (x : StepCall G) (hx : Made x) (z : GameState G) (h : CoreMade z)
    (start : ∀ j S key ρ, x = .move (.start j (.reshare S key ρ)) → Rooted z key) : All (fun y => Next z y.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  have same : Next (w, s) (w, s) := ⟨h, .refl _⟩
  have stop {c : ℕ} {a : PrepRun G} (ha : w.runs[c]? = some a) : Next (w, s) ({ w with runs := w.runs.set c { a with wait := none } }, s) :=
    next_early h List.prefix_rfl (early_set (Q := fun t => ∀ S key ρ, t = .reshare S key ρ → Rooted (w, s) key)
      (h.2.1 a (List.mem_of_getElem? ha)))
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ <;> try exact hx.elim
  · simp only [StepCall.answer, host, answer]
    refine All.map (V := fun y => Next (w, s) (y.1.2, y.2)) ?_ fun _ h => h
    show All _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    · have hand : ∀ S key ρ, t = .reshare S key ρ → Rooted (w, s) key := fun S key ρ e => start j S key ρ (by rw [e])
      have u := next_early (w' := { w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] }) h
        List.prefix_rfl fun a ha => (List.mem_append.1 ha).imp (fun m => ⟨a, m, rfl⟩) fun m => by rw [List.mem_singleton.1 m]; exact hand
      exact (early_made (fun _ => drawWideMask) _ _ _ _ s u.1 hand).mono fun _ => u.trans
    · exact .ret same
  · simp only [StepCall.answer, host, answer]
    rcases e : w.runs[c]? with _ | a
    exacts [.ret same, .ret (stop e)]
  · exact .ret same
  · exact .ask fun _ => .ret same
  · simp only [StepCall.answer, host, answer]
    refine All.map (V := fun y => y.1.2 = w ∧ Next (w, s) (w, y.2)) ?_ fun _ h => h.1 ▸ h.2
    refine All.map (p := State.answer realHooks (.sign c ts msg) s) (V := fun y => Next (w, s) (w, y.2)) ?_ fun _ h => ⟨rfl, h⟩
    simp only [State.answer]
    repeat' split
    all_goals try exact .ret same
    all_goals
      rename_i a ha _ _ _ _ _
      refine (fun u : Next (w, s) (w, _) => (settle_made (fun _ => drawWideMask) w _ _ _ u.1 (s_map _ (s_signing ..))).mono fun _ => u.trans) ?_
      refine next_late h rfl ?_
      exact late_add rfl (late_set (s := s) fun k hk => h.2.2 a (List.mem_of_getElem? ha) k hk)
  · exact .ret same
  · simp only [StepCall.answer]
    repeat' split
    all_goals first
      | exact .ret same | exact .ret (stop ‹_›)
      | exact (early_made _ _ _ _ _ s h (by have := h.2.1 _ (List.mem_of_getElem? ‹w.runs[c]? = some _›); exact this)).map fun _ h => h
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret same
    next a ha _ y hy =>
    have u := next_late (s' := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }) h rfl
      (late_set nofun)
    refine All.map (V := fun y => Next (w, s) (w, y.2)) ?_ fun _ h => h
    rcases y with y | F
    · exact .ret u
    refine (settle_made (fun _ => drawWideMask) w _ _ _ u.1 ?_).mono fun _ => u.trans
    simp only [Run.heard, Run.take, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
    obtain ⟨kf, hk, ⟨m, b⟩, -, e⟩ := hy
    dsimp only at e
    generalize (if m.spread = true then p.received false else r.list) = lst at e
    split at e
    · cases e
    · generalize Finset.min (α := Party G) _ = o at e
      cases o <;> cases e
      exact h.2.2 a (List.mem_of_getElem? ha) kf hk _ _
end Refine.MoulinMajorityFull.Rooting
