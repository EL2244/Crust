import MoulinMajority.Sealed.OnBytes.Ids.Proof.Spend
import MoulinMajority.LateNames.Model.Game
/-! # The count of attempts over both states of the game -/
noncomputable section
namespace MoulinMajority.Spend
open Classical Finset Common Shared.Games Moulin.Proof
open MoulinMajority.Sessions (leads)
variable {G : Setup} {Q α β σ : Type} {R : Q → Type}

/-- The least honest signer of a batch. -/
def Lead (x : Party G × Task G) : Prop := x.2.afterCommit.IsLeader x.1 ∧ x.2.cap.1 = 1
theorem Lead.leader {x : Party G × Task G} (h : Lead x) : x.2.IsLeader x.1 := by
  obtain ⟨j, _ | ⟨S, key, K, _ | k, w⟩ | _⟩ := x
  case keygen | batch.zero | reshare => exact h.1
  have u : (((S.sort (· ≤ ·)).take w).toFinset \ G.corrupt).min = some j := h.1
  obtain ⟨m₁, m₂⟩ := mem_sdiff.1 (mem_of_min u)
  have m₃ := List.mem_toFinset.1 m₁
  refine le_antisymm (min_le (mem_sdiff.2 ⟨(mem_sort _).1 (List.mem_of_mem_take m₃), m₂⟩)) (Finset.le_min fun i hi => ?_)
  obtain ⟨i₁, i₂⟩ := mem_sdiff.1 hi
  have i₃ : i ∈ (S.sort (· ≤ ·)).take w ++ (S.sort (· ≤ ·)).drop w := by rw [List.take_append_drop]; exact (mem_sort _).2 i₁
  rcases List.mem_append.1 i₃ with v | v
  · exact u ▸ min_le (mem_sdiff.2 ⟨List.mem_toFinset.2 v, i₂⟩)
  · have p := S.pairwise_sort (· ≤ ·)
    rw [← List.take_append_drop w (S.sort _)] at p
    exact WithTop.coe_le_coe.2 ((List.pairwise_append.1 p).2.2 j m₃ i v)
def seat (a : PrepRun G) : Party G × Task G := (a.party, a.transcript.task)
def seats (w : World G) : List (Party G × Task G) := w.runs.map seat
/-- The run of a least honest signer that has taken a reply. -/
def Touched (a : PrepRun G) : Prop := Lead (seat a) ∧ a.transcript.past ≠ []
def mark (a : PrepRun G) : ℕ := if Touched a then 1 else 0
def touched (w : World G) : ℕ := (w.runs.map mark).sum
def pend (a : PrepRun G) : ℕ := if a.wait.isSome ∧ Touched a then 32 else 0
def Waits (w : World G) : Prop := ∀ a ∈ w.runs, ∀ k ∈ a.wait, ∀ r l, Ends (fun κ => Told κ.revealed) (k r l)
def owed (w : World G) (s : State G) : ℕ := used s + (w.runs.map pend).sum
def Held (w : World G) (s : State G) : Prop := ∀ x ∈ seats w, (s.share x.2 x.1).isSome
/-- What is spent, held or still to come stays within 32 attempts for each batch whose least honest signer has taken a reply. -/
def Within (z : GameState G) : Prop := Waits z.1 ∧ Sane z.2 ∧ owed z.1 z.2 ≤ 32 * touched z.1 ∧ Held z.1 z.2
theorem within_init : Within (.init : GameState G) := ⟨nofun, nofun, le_rfl, nofun⟩
theorem leads_seats (w : World G) : leads w = (seats w).countP fun x => x.2.IsLeader x.1 ∧ x.2.cap.1 = 1 := by
  rw [seats, List.countP_map]; rfl
theorem Within.spent {z : GameState G} (h : Within z) : z.2.attemptsSpent ≤ 32 * touched z.1 := by
  have := h.2.2.1
  unfold owed used at this; omega
/-- Runs that are touched are no more than the names that tell them apart. -/
theorem touched_le {w : World G} {I : Finset β} (R : ℕ → β → Prop) (h : ∀ c a, w.runs[c]? = some a → Touched a → ∃ y ∈ I, R c y)
    (inj : ∀ c c' y, R c y → R c' y → c = c') : touched w ≤ #I := by
  unfold touched
  generalize w.runs = l at h
  induction l using List.reverseRecOn generalizing I with
  | nil => exact Nat.zero_le _
  | append_singleton l a ih =>
    have old {c b} (e : l[c]? = some b) : (l ++ [a])[c]? = some b := (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, mark]
    split_ifs with t
    swap; · exact ih fun c b e u => h c b (old e) u
    obtain ⟨y, m, r⟩ := h l.length a (by simp) t
    rw [← card_erase_add_one m]
    refine Nat.add_le_add_right (ih fun c b e u => ?_) _
    obtain ⟨y', m', r'⟩ := h c b (old e) u
    exact ⟨y', mem_erase.2 ⟨fun v => (List.getElem?_eq_some_iff.1 e).1.ne (inj _ _ _ r' (v ▸ r)), m'⟩, r'⟩
theorem share_mono {s s' : State G} (u : s.stored ⊆ s'.stored) {t j} (h : (s.share t j).isSome) : (s'.share t j).isSome := by
  have go {key : KeyInfo} (h : ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).isSome) :
      ((s'.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).isSome := by
    rw [Option.isSome_map, List.find?_isSome] at h ⊢
    exact let ⟨x, m, e⟩ := h; ⟨x, u m, e⟩
  cases t <;> simp only [State.share] at h ⊢
  · rfl
  all_goals split_ifs at h ⊢; exacts [go h, rfl]
theorem Held.mono {w w' : World G} {s s' : State G} (h : Held w s) (e : seats w' = seats w) (u : s.stored ⊆ s'.stored) : Held w' s' :=
  fun x m => share_mono u (h x (e ▸ m))
theorem land {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem settle_stored {η : Hooks G (Prog Q R)} (hη : Bare η) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) :
    ∀ (s : State G) {l}, l ⊆ s.stored → Leaves (fun r => l ⊆ r.2.stored) (State.settle η c p s) := by
  induction p with
  | done b => exact fun _ _ h => h
  | fail => exact fun _ _ h => h
  | ask x k ih =>
    intro s l h
    unfold State.settle
    cases s.runs[c]? with
    | none => exact h
    | some a =>
      refine lbind (P := fun y => l ⊆ y.2.stored) (hη.lift ?_) fun y u => ih y.1 y.2 u
      cases x <;> first | exact lall _ fun _ => h | exact h | exact List.subset_cons_of_subset _ h
  | send f k ih =>
    intro s l h
    unfold State.settle
    cases s.runs[c]? with
    | none => exact h
    | some a => simp only [Option.elim, hη.before, pure_bind]; exact h
theorem enter_stored {η : Hooks G (Prog Q R)} (hη : Bare η) (e : Entry G) (s : State G) : Leaves (fun r => s.stored ⊆ r.2.stored) (State.enter η e s) := by
  unfold State.enter; dsimp only
  split <;> exact lbind (lany _) fun _ _ => settle_stored hη _ _ _ (.refl _)
theorem answer_stored {η : Hooks G (Prog Q R)} (hη : Bare η) (x : OnlineMove G) (s : State G) : Leaves (fun r => s.stored ⊆ r.2.stored) (State.answer η x s) := by
  cases x with
  | ora z => exact lall _ fun _ => List.Subset.refl _
  | look => exact List.Subset.refl _
  | next c r p =>
    simp only [State.answer]
    split
    swap; · exact List.Subset.refl _
    split
    swap; · exact List.Subset.refl _
    next y _ =>
    rcases y with y | q
    exacts [List.Subset.refl _, settle_stored hη c q _ (.refl _)]
  | sign c ts msg =>
    simp only [State.answer]
    split
    swap; · exact List.Subset.refl _
    split
    swap; · exact List.Subset.refl _
    generalize s.attemptsSpent + _ = met
    split
    exacts [settle_stored hη _ _ _ (.refl _), List.Subset.refl _]
/-- Each end of p from the state s meets P. -/
def From (p : StateT σ (Prog Q R) α) (s : σ) (P : α → σ → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p.run s)
/-- The steps around bare hooks, with any draws of streams and dithers. -/
structure Plain (η : Hooks G (Prog Q R)) (μ : Mode G (StateT (State G) (Prog Q R))) : Prop where
  (bare : Bare η) (enter : ∀ e, ∃ n₁ n₂, μ.enter e = State.enter η { e with runNo := n₁, keyNo := n₂ }) (online : μ.online = State.answer η)
  (table : ∀ w s, From (μ.table w) s fun _ s' => s' = s) (dither : ∀ w a s, From (μ.dither w a) s fun _ s' => s' = s)
  (takes : ∀ t j s, From (μ.takes t j) s fun b s' => s' = s ∧ (b → (s.share t j).isSome)) (first : ∀ w a κ s, From (μ.firstCommit w a κ) s fun _ s' => s' = s)
variable {η : Hooks G (Prog Q R)} {μ : Mode G (StateT (State G) (Prog Q R))}
theorem From.bind {p : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s P P'} (h : From p s P) (hf : ∀ a s, P a s → From (f a) s P') :
    From (p >>= f) s P' := lbind h fun r u => hf r.1 r.2 u
theorem From.map {p : StateT σ (Prog Q R) α} {f : α → β} {s P} {P' : β → σ → Prop} (h : From p s P) (hf : ∀ a s, P a s → P' (f a) s) :
    From (f <$> p) s P' := by
  rw [From, StateT.run_map]; exact lmap h fun r u => hf r.1 r.2 u
theorem seats_set {w : World G} {c a₀ a} (h : w.runs[c]? = some a₀) (e : seat a = seat a₀) : (w.runs.set c a).map seat = seats w := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, seats, ← List.map_set, List.set_getElem_self]
theorem Waits.set {w w' : World G} (h : Waits w) {c b} (e : w'.runs = w.runs.set c b) (hb : ∀ k ∈ b.wait, ∀ r l, Ends (fun κ => Told κ.revealed) (k r l)) :
    Waits w' := fun a m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (h a) (· ▸ hb)
theorem settle_early (hμ : Plain η μ) (w : World G) (s : State G) {c a₀ a} (ha : w.runs[c]? = some a₀) (e : seat a = seat a₀) (wa : a.wait = none)
    (hw : Waits w) (hs : Sane s) (p : PreCommit G (PrepResult G)) (hp : Ends (fun κ => Told κ.revealed) p) :
    From (w.settle μ c a p) s fun r s' => seats r.2 = seats w ∧ Waits r.2 ∧ Sane s' ∧
      owed r.2 s' + pend a₀ ≤ owed w s + 32 * mark a ∧ touched r.2 + mark a₀ = touched w + mark a ∧ s.stored ⊆ s'.stored := by
  have idle {b : PrepRun G} (e : seat b = seat a₀) (wb : b.wait = none) (m : mark b = mark a) {w' : World G} (u : w'.runs = w.runs.set c b) :
      seats w' = seats w ∧ Waits w' ∧ (w'.runs.map pend).sum + pend a₀ = (w.runs.map pend).sum ∧ touched w' + mark a₀ = touched w + mark a := by
    refine ⟨(congrArg (List.map seat) u).trans (seats_set ha e), hw.set u (by simp [wb]), ?_, by rw [touched, u, ← m]; exact sum_set ha b⟩
    have := sum_set (f := pend) ha b
    have : pend b = 0 := by simp [pend, wb]
    rw [u]; omega
  cases p with
  | send f k =>
    refine ⟨seats_set ha e, hw.set rfl (by rintro _ ⟨⟩; exact hp), hs, ?_, sum_set (f := mark) ha _, .refl _⟩
    have := sum_set (f := pend) ha (a.send f (f.body (World.own { w with runs := w.runs.set c a } a)) k w.tags).1
    have : pend (a.send f (f.body (World.own { w with runs := w.runs.set c a } a)) k w.tags).1 ≤ 32 * mark a := by
      unfold pend mark; split_ifs with x y
      exacts [le_rfl, (y x.2).elim, Nat.zero_le _, le_rfl]
    simp only [owed]; omega
  | fail => obtain ⟨u, v, x, y⟩ := idle (w' := { w with runs := w.runs.set c a }) e wa rfl rfl; exact ⟨u, v, hs, by simp only [owed] at x ⊢; omega, y, .refl _⟩
  | ask x => exact x.elim
  | done κ =>
    unfold World.settle World.commit
    dsimp only
    rcases hI : a.transcript.sid with _ | I
    · obtain ⟨u, v, x, y⟩ := idle (b := { a with result := κ }) (w' := { w with runs := w.runs.set c { a with result := κ } }) e wa rfl rfl
      exact ⟨u, v, hs, by simp only [owed] at x ⊢; omega, y, .refl _⟩
    simp only [Option.elim]
    have past : a.transcript.past ≠ [] := fun c => by simp [Transcript.sid, c] at hI
    have go (w' : World G) (u : w'.runs = w.runs.set c { a with result := κ }) (n₁ n₂ out) :
        From ((·, w') <$> μ.enter ⟨a.party, a.transcript.afterCommit, n₁, n₂, κ.revealed, out⟩) s fun r s' => seats r.2 = seats w ∧ Waits r.2 ∧ Sane s' ∧
          owed r.2 s' + pend a₀ ≤ owed w s + 32 * mark a ∧ touched r.2 + mark a₀ = touched w + mark a ∧ s.stored ⊆ s'.stored := by
      obtain ⟨u, v, x, x'⟩ := idle (b := { a with result := κ }) e wa rfl u
      obtain ⟨n₁, n₂, en⟩ := hμ.enter ⟨a.party, a.transcript.afterCommit, n₁, n₂, κ.revealed, out⟩
      rw [en]
      refine From.map (P := fun _ s' => (Sane s' ∧ used s' ≤ used s + if a.transcript.afterCommit.task.IsLeader a.party ∧ a.transcript.afterCommit.task.cap.1 = 1 then 32 else 0) ∧
          s.stored ⊆ s'.stored)
        (land (enter_late hμ.bare ⟨a.party, a.transcript.afterCommit, n₁, n₂, κ.revealed, out⟩ hp s hs) (enter_stored hμ.bare _ s)) fun _ s' y => ⟨u, v, y.1.1, ?_, x', y.2⟩
      have : (if a.transcript.afterCommit.task.IsLeader a.party ∧ a.transcript.afterCommit.task.cap.1 = 1 then 32 else 0) ≤ 32 * mark a := by
        rw [mark, Transcript.after_t]
        split_ifs with h h'
        exacts [le_rfl, (h' ⟨⟨h.1, by have := h.2; revert this; show _ → a.transcript.task.cap.1 = 1; rcases a.transcript.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> exact id⟩, past⟩).elim, Nat.zero_le _, le_rfl]
      have := y.1.2
      simp only [owed] at x ⊢; omega
    split
    · exact From.bind (P := fun w' s' => w'.runs = w.runs.set c { a with result := κ } ∧ s' = s) ⟨rfl, rfl⟩ fun w' _ ⟨u, v⟩ => v.symm ▸ go w' u ..
    · exact From.bind (P := fun w' s' => w'.runs = w.runs.set c { a with result := κ } ∧ s' = s) (From.map (hμ.first ..) fun _ _ v => ⟨rfl, v⟩) fun w' _ ⟨u, v⟩ => v.symm ▸ go w' u ..
/-- A move keeps the count, and only a start adds a run. -/
theorem host_within (hG : G.Ok) (hμ : Plain η μ) (x : Move G) (z : GameState G) (h : Within z) :
    Leaves (fun r => Within r.2 ∧ (seats r.2.1 = seats z.1 ∨ ∃ j t, x = .start j t ∧ seats r.2.1 = seats z.1 ++ [(j, t)])) (host μ x z) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hw, hs, hn, hh⟩ : Waits w ∧ Sane s ∧ owed w s ≤ 32 * touched w ∧ Held w s := h
  refine lmap (P := fun r => Within (r.1.2, r.2) ∧ (seats r.1.2 = seats w ∨ ∃ j t, x = .start j t ∧ seats r.1.2 = seats w ++ [(j, t)])) ?_ fun _ u => u
  change From (answer Task.plan μ x w) s fun r s' => Within (r.2, s') ∧ (seats r.2 = seats w ∨ ∃ j t, x = .start j t ∧ seats r.2 = seats w ++ [(j, t)])
  have shut {c} {a : PrepRun G} (ha : w.runs[c]? = some a) : let w' : World G := { w with runs := w.runs.set c { a with wait := none } }
      Within (w', s) ∧ seats w' = seats w := by
    have e : seats { w with runs := w.runs.set c { a with wait := none } } = seats w := seats_set ha rfl
    refine ⟨⟨hw.set rfl fun _ m => (nomatch m), hs, ?_, hh.mono e (.refl _)⟩, e⟩
    have := sum_set (f := pend) ha { a with wait := none }
    have := sum_set (f := mark) ha { a with wait := none }
    have : mark { a with wait := none } = mark a := rfl
    have : pend { a with wait := none } = 0 := by simp [pend]
    simp only [owed, touched] at hn ⊢; omega
  cases x with
  | look => exact ⟨⟨hw, hs, hn, hh⟩, .inl rfl⟩
  | online x =>
    simp only [answer, hμ.online]
    exact From.map (P := fun _ s' => (Sane s' ∧ used s' ≤ used s) ∧ s.stored ⊆ s'.stored) (land (answer_late hμ.bare x s hs) (answer_stored hμ.bare x s)) fun _ _ u =>
      ⟨⟨hw, u.1.1, by have := u.1.2; simp only [owed] at hn ⊢; omega, hh.mono rfl u.2⟩, .inl rfl⟩
  | abort c =>
    simp only [answer]
    split
    · next a ha => exact ⟨(shut ha).1, .inl (shut ha).2⟩
    · exact ⟨⟨hw, hs, hn, hh⟩, .inl rfl⟩
  | start j t =>
    simp only [answer]
    refine From.bind (hμ.takes ..) fun b s' ⟨e, hb⟩ => ?_
    cases e
    split
    swap; · exact ⟨⟨hw, hs, hn, hh⟩, .inl rfl⟩
    next c =>
    let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
    have e : seats { w with runs := w.runs ++ [a] } = seats w ++ [(j, t)] := by simp [seats, seat, a]
    refine lmono (settle_early hμ { w with runs := w.runs ++ [a] } s (a₀ := a) (by simp) rfl rfl (fun b m => ?_) hs _ (ends_party hG c.1 j)) fun r u =>
      ⟨⟨u.2.1, u.2.2.1, ?_, fun x m => share_mono u.2.2.2.2.2 ?_⟩, .inr ⟨j, t, rfl, u.1.trans e⟩⟩
    · exact (List.mem_append.1 m).elim (hw b) fun m => by rw [List.mem_singleton.1 m]; exact nofun
    · obtain ⟨v, v', -⟩ := u.2.2.2
      have p0 : pend a = 0 := by simp [pend, a]
      have m0 : mark a = 0 := by simp [mark, Touched, a]
      have : owed { w with runs := w.runs ++ [a] } s = owed w s := by simp [owed, p0]
      have : touched { w with runs := w.runs ++ [a] } = touched w := by simp [touched, m0]
      show owed r.1.2 r.2 ≤ 32 * touched r.1.2
      omega
    · rw [show seats r.1.2 = _ from u.1.trans e] at m
      exact (List.mem_append.1 m).elim (hh x) fun m => by rw [List.mem_singleton.1 m]; exact hb c.2.2.2.1
  | reply c r p =>
    simp only [answer]
    split
    swap; · exact ⟨⟨hw, hs, hn, hh⟩, .inl rfl⟩
    next a ha =>
    split
    swap; · exact ⟨⟨hw, hs, hn, hh⟩, .inl rfl⟩
    next y hy =>
    obtain ⟨k, hk, hq⟩ := take_wait hy
    split
    swap; · exact ⟨(shut ha).1, .inl (shut ha).2⟩
    next q hq' =>
    obtain ⟨l, rfl⟩ : ∃ l, q = k r l := hq q (by split_ifs at hq'; exact hq')
    have fin (w' : World G) (u : w'.runs = w.runs) (b : PrepRun G) (e : seat b = seat a) (wb : b.wait = none) : From (w'.settle μ c b (k r l)) s fun y s' =>
        Within (y.2, s') ∧ (seats y.2 = seats w ∨ ∃ j t, Move.reply c r p = .start j t ∧ seats y.2 = seats w ++ [(j, t)]) := by
      have e' : seats w' = seats w := congrArg (List.map seat) u
      refine lmono (settle_early hμ w' s (u ▸ ha) e wb (fun b m => hw b (u ▸ m)) hs _ (hw a (List.mem_of_getElem? ha) k hk r l)) fun y v =>
        ⟨⟨v.2.1, v.2.2.1, ?_, hh.mono (v.1.trans e') v.2.2.2.2.2⟩, .inl (v.1.trans e')⟩
      obtain ⟨x, x', -⟩ := v.2.2.2
      have : pend a = 32 * mark a := by simp [pend, mark, Option.mem_def.1 hk]
      have : owed w' s = owed w s := by simp only [owed, u]
      have : touched w' = touched w := by simp only [touched, u]
      show owed y.1.2 y.2 ≤ 32 * touched y.1.2
      omega
    repeat' split
    all_goals
      refine From.bind (P := fun w' s' => w'.runs = w.runs ∧ s' = s) (by first | exact ⟨rfl, rfl⟩ | exact From.map (hμ.table ..) fun _ _ v => ⟨rfl, v⟩) ?_
      rintro w' s₁ ⟨u, v⟩
      obtain rfl : s = s₁ := v.symm
      try split
    all_goals
      refine From.bind (P := fun _ s' => s' = s) (by first | exact rfl | exact hμ.dither ..) ?_
      intro v s₁ e
      obtain rfl : s = s₁ := e.symm
      refine fin w' u _ ?_ ?_ <;> rfl
/-- New names for streams change no count. -/
theorem late_within (x : Move G) (z : GameState G) (h : Within z) : Within (z.1.late Task.plan x, z.2) ∧ seats (z.1.late Task.plan x) = seats z.1 := by
  cases x with
  | reply c r p =>
    have keep {γ : Type} (f : PrepRun G → γ) (e : ∀ a, f (a.rename Task.plan p.named) = f a) : (z.1.late Task.plan (.reply c r p)).runs.map f = z.1.runs.map f := by
      refine List.ext_getElem? fun n => ?_
      simp only [World.late, List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
      refine congrArg (Option.map · _) (funext fun a => ?_)
      dsimp only [Function.comp]; split_ifs
      exacts [e a, rfl]
    have same (a : PrepRun G) : (a.rename Task.plan p.named).party = a.party ∧ (a.rename Task.plan p.named).transcript = a.transcript ∧ (a.rename Task.plan p.named).wait = a.wait := by
      unfold PrepRun.rename; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    have e := keep seat fun a => by simp only [seat, same]
    refine ⟨⟨fun a m => ?_, h.2.1, ?_, h.2.2.2.mono e (.refl _)⟩, e⟩
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem m
      simp only [World.late, List.getElem?_modify, Option.map_eq_map] at hn
      obtain ⟨b, mb, rfl⟩ := Option.map_eq_some_iff.1 hn
      have := h.1 b (List.mem_of_getElem? mb)
      split_ifs
      exacts [(same b).2.2 ▸ this, this]
    · have t (a : PrepRun G) : Touched (a.rename Task.plan p.named) ↔ Touched a := by rw [Touched, Touched, seat, seat, (same a).1, (same a).2.1]
      rw [owed, touched, keep pend fun a => by simp only [pend, t, (same a).2.2], keep mark fun a => by simp only [mark, t]]
      exact h.2.2.1
  | _ => exact ⟨h, rfl⟩
end MoulinMajority.Spend
