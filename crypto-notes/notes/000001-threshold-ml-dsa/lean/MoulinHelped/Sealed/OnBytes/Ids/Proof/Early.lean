import MoulinHelped.Sealed.OnBytes.Ids.Proof.Spend
/-! # The count of attempts over both states of the game -/
noncomputable section
namespace MoulinHelped.Spend
open Classical Finset Common MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (leads)
variable {G : Setup} {Q α β σ : Type} {R : Q → Type}

/-- The least honest signer of a batch. -/
def Lead (x : Party G × Task G) : Prop := x.2.afterCommit.IsSpender x.1 ∧ x.2.cap.1 = 1
def seat (a : PrepRun G) : Party G × Task G := (a.party, a.transcript.task)
def seats (w : World G) : List (Party G × Task G) := w.runs.map seat
def pend (a : PrepRun G) : ℕ := if a.wait.isSome ∧ Lead (seat a) then 32 else 0
def Waits (w : World G) : Prop := ∀ a ∈ w.runs, ∀ k ∈ a.wait, ∀ r l, Ends (fun κ => Told κ.revealed) (k r l)
def owed (w : World G) (s : State G) : ℕ := used s + (w.runs.map pend).sum
/-- What is spent, held or still to come stays within 32 attempts for each batch. -/
def Within (z : GameState G) : Prop := Waits z.1 ∧ Sane z.2 ∧ owed z.1 z.2 ≤ 32 * (seats z.1).countP (Lead ·)
theorem within_init : Within (.init : GameState G) := ⟨nofun, nofun, le_rfl⟩
theorem leads_seats (w : World G) : leads w = (seats w).countP fun x => x.2.IsLeader x.1 ∧ x.2.cap.1 = 1 := by
  rw [seats, List.countP_map]; rfl
/-- The batches that a least honest signer has started. -/
def signerRuns (w : World G) : ℕ := (seats w).countP (Lead ·)
theorem Within.spent {z : GameState G} (h : Within z) : z.2.attemptsSpent ≤ 32 * signerRuns z.1 := by
  have := h.2.2
  unfold owed used at this; unfold signerRuns; omega
/-- Each end of p from the state s meets P. -/
def From (p : StateT σ (Prog Q R) α) (s : σ) (P : α → σ → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p.run s)
/-- The steps around bare hooks, with any draws of streams and dithers. -/
structure Plain (η : Hooks G (Prog Q R)) (μ : Mode G (StateT (State G) (Prog Q R))) : Prop where
  (bare : Bare η) (enter : μ.enter = State.enter η) (online : μ.online = State.answerProbed η)
  (table : ∀ w s, From (μ.table w) s fun _ s' => s' = s) (dither : ∀ w a s, From (μ.dither w a) s fun _ s' => s' = s)
  (takes : ∀ t j s, From (μ.takes t j) s fun _ s' => s' = s) (first : ∀ w a κ s, From (μ.firstCommit w a κ) s fun _ s' => s' = s)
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
      owed r.2 s' + pend a₀ ≤ owed w s + if Lead (seat a₀) then 32 else 0 := by
  have idle {b : PrepRun G} (e : seat b = seat a₀) (wb : b.wait = none) {w' : World G} (u : w'.runs = w.runs.set c b) :
      seats w' = seats w ∧ Waits w' ∧ (w'.runs.map pend).sum + pend a₀ = (w.runs.map pend).sum := by
    refine ⟨(congrArg (List.map seat) u).trans (seats_set ha e), hw.set u (by simp [wb]), ?_⟩
    have := sum_set (f := pend) ha b
    have : pend b = 0 := by simp [pend, wb]
    rw [u]; omega
  cases p with
  | send f k =>
    refine ⟨seats_set ha e, hw.set rfl (by rintro _ ⟨⟩; exact hp), hs, ?_⟩
    have := sum_set (f := pend) ha (a.send f (f.body (World.own { w with runs := w.runs.set c a } a)) k w.tags).1
    have : pend (a.send f (f.body (World.own { w with runs := w.runs.set c a } a)) k w.tags).1 ≤ if Lead (seat a₀) then 32 else 0 := by
      rw [← e]; simp only [pend, Run.send, seat]; split_ifs <;> simp_all
    simp only [owed]; omega
  | fail => obtain ⟨u, v, x⟩ := idle (w' := { w with runs := w.runs.set c a }) e wa rfl; exact ⟨u, v, hs, by simp only [owed] at x ⊢; omega⟩
  | ask x => exact x.elim
  | done κ =>
    unfold World.settle World.commit
    dsimp only
    rcases a.transcript.sid with _ | I
    · obtain ⟨u, v, x⟩ := idle (b := { a with result := κ }) (w' := { w with runs := w.runs.set c { a with result := κ } }) e wa rfl
      exact ⟨u, v, hs, by simp only [owed] at x ⊢; omega⟩
    simp only [Option.elim]
    have go (w' : World G) (u : w'.runs = w.runs.set c { a with result := κ }) (n₁ n₂ out) :
        From ((·, w') <$> μ.enter ⟨a.party, a.transcript.afterCommit, n₁, n₂, κ.revealed, out⟩) s fun r s' => seats r.2 = seats w ∧ Waits r.2 ∧ Sane s' ∧
          owed r.2 s' + pend a₀ ≤ owed w s + if Lead (seat a₀) then 32 else 0 := by
      obtain ⟨u, v, x⟩ := idle (b := { a with result := κ }) e wa u
      rw [hμ.enter]
      refine From.map (P := fun _ s' => Sane s' ∧ used s' ≤ used s + if a.transcript.afterCommit.task.IsSpender a.party ∧ a.transcript.afterCommit.task.cap.1 = 1 then 32 else 0)
        (enter_late hμ.bare ⟨a.party, a.transcript.afterCommit, n₁, n₂, κ.revealed, out⟩ hp s hs) fun _ s' y => ⟨u, v, y.1, ?_⟩
      have : (if a.transcript.afterCommit.task.IsSpender a.party ∧ a.transcript.afterCommit.task.cap.1 = 1 then 32 else 0) ≤ if Lead (seat a₀) then 32 else 0 := by
        rw [← e, Transcript.after_t]
        split_ifs with h h'
        exacts [le_rfl, (h' ⟨h.1, by have := h.2; revert this; show _ → a.transcript.task.cap.1 = 1; rcases a.transcript.task with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> exact id⟩).elim, Nat.zero_le _, le_rfl]
      have := y.2
      simp only [owed] at x ⊢; omega
    split
    · exact From.bind (P := fun w' s' => w'.runs = w.runs.set c { a with result := κ } ∧ s' = s) ⟨rfl, rfl⟩ fun w' _ ⟨u, v⟩ => v.symm ▸ go w' u ..
    · exact From.bind (P := fun w' s' => w'.runs = w.runs.set c { a with result := κ } ∧ s' = s) (From.map (hμ.first ..) fun _ _ v => ⟨rfl, v⟩) fun w' _ ⟨u, v⟩ => v.symm ▸ go w' u ..
/-- A move keeps the count, and only a start adds a run. -/
theorem host_within (hG : G.Ok) (hμ : Plain η μ) (x : Move G) (z : GameState G) (h : Within z) :
    Leaves (fun r => Within r.2 ∧ (seats r.2.1 = seats z.1 ∨ ∃ j t, x = .start j t ∧ seats r.2.1 = seats z.1 ++ [(j, t)])) (host μ x z) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hw, hs, hn⟩ : Waits w ∧ Sane s ∧ owed w s ≤ 32 * (seats w).countP (Lead ·) := h
  refine lmap (P := fun r => Within (r.1.2, r.2) ∧ (seats r.1.2 = seats w ∨ ∃ j t, x = .start j t ∧ seats r.1.2 = seats w ++ [(j, t)])) ?_ fun _ u => u
  change From (answer Task.plan μ x w) s fun r s' => Within (r.2, s') ∧ (seats r.2 = seats w ∨ ∃ j t, x = .start j t ∧ seats r.2 = seats w ++ [(j, t)])
  have shut {c} {a : PrepRun G} (ha : w.runs[c]? = some a) : let w' : World G := { w with runs := w.runs.set c { a with wait := none } }
      Within (w', s) ∧ seats w' = seats w := by
    have e : seats { w with runs := w.runs.set c { a with wait := none } } = seats w := seats_set ha rfl
    refine ⟨⟨hw.set rfl fun _ m => (nomatch m), hs, ?_⟩, e⟩
    have := sum_set (f := pend) ha { a with wait := none }
    have : pend { a with wait := none } = 0 := by simp [pend]
    rw [e]; simp only [owed] at hn ⊢; omega
  cases x with
  | look => exact ⟨⟨hw, hs, hn⟩, .inl rfl⟩
  | online x =>
    simp only [answer, hμ.online]
    exact From.map (P := fun _ s' => Sane s' ∧ used s' ≤ used s) (probed_late hμ.bare x s hs) fun _ _ u => ⟨⟨hw, u.1, by have := u.2; simp only [owed] at hn ⊢; omega⟩, .inl rfl⟩
  | abort c =>
    simp only [answer]
    split
    · next a ha => exact ⟨(shut ha).1, .inl (shut ha).2⟩
    · exact ⟨⟨hw, hs, hn⟩, .inl rfl⟩
  | start j t =>
    simp only [answer]
    refine From.bind (hμ.takes ..) fun b s' e => ?_
    cases e
    split
    swap; · exact ⟨⟨hw, hs, hn⟩, .inl rfl⟩
    next c =>
    let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
    have e : seats { w with runs := w.runs ++ [a] } = seats w ++ [(j, t)] := by simp [seats, seat, a]
    refine lmono (settle_early hμ { w with runs := w.runs ++ [a] } s (a₀ := a) (by simp) rfl rfl (fun b m => ?_) hs _ (ends_party hG c.1 j)) fun r u =>
      ⟨⟨u.2.1, u.2.2.1, ?_⟩, .inr ⟨j, t, rfl, u.1.trans e⟩⟩
    · exact (List.mem_append.1 m).elim (hw b) fun m => by rw [List.mem_singleton.1 m]; exact nofun
    · have v := u.2.2.2
      have : pend a = 0 := by simp [pend, a]
      have : owed { w with runs := w.runs ++ [a] } s = owed w s := by simp [owed, this]
      have : (seats r.1.2).countP (Lead ·) = (seats w).countP (Lead ·) + if Lead (seat a) then 1 else 0 := by
        rw [u.1, e, List.countP_append]; by_cases c : Lead (j, t) <;> simp [seat, a, c]
      show owed r.1.2 r.2 ≤ 32 * (seats r.1.2).countP (Lead ·)
      split_ifs at * <;> omega
  | reply c r p =>
    simp only [answer]
    split
    swap; · exact ⟨⟨hw, hs, hn⟩, .inl rfl⟩
    next a ha =>
    split
    swap; · exact ⟨⟨hw, hs, hn⟩, .inl rfl⟩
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
        ⟨⟨v.2.1, v.2.2.1, ?_⟩, .inl (v.1.trans e')⟩
      have x := v.2.2.2
      have : pend a = if Lead (seat a) then 32 else 0 := by simp [pend, Option.mem_def.1 hk]
      have : owed w' s = owed w s := by simp only [owed, u]
      show owed y.1.2 y.2 ≤ 32 * (seats y.1.2).countP (Lead ·)
      rw [v.1, e']; omega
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
end MoulinHelped.Spend
