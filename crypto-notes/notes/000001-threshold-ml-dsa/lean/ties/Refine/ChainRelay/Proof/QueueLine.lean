import Refine.ChainRelay.Proof.Ordered
import Refine.ChainRelay.Proof.Floored
import Refine.ChainRelay.Spec.Queue
/-! What each event that is no tick does to the queue and to the running cycles. -/
namespace Refine.ChainRelay.Spec.Order
open Tally
variable {C : Conf} {s t u : State} {now : ℕ}

/-- The queue, the running cycles and the pace are the same. -/
def Line (s t : State) : Prop := t.waiting = s.waiting ∧ t.cycle = s.cycle ∧ t.outer = s.outer ∧ t.freeAt = s.freeAt

namespace Line
theorem refl (s : State) : Line s s := ⟨rfl, rfl, rfl, rfl⟩
theorem same (h : Line s t) (a : u.waiting = t.waiting := by rfl) (b : u.cycle = t.cycle := by rfl)
    (c : u.outer = t.outer := by rfl) (d : u.freeAt = t.freeAt := by rfl) : Line s u :=
  ⟨a.trans h.1, b.trans h.2.1, c.trans h.2.2.1, d.trans h.2.2.2⟩
theorem foldl {α : Type} {f : State → α → State} (g : ∀ t x, Line s t → Line s (f t x)) (l : List α) (h : Line s t) :
    Line s (l.foldl f t) := foldl_keeps (P := Line s) (fun t x _ => g t x) _ h
theorem reach (h : Line s t) (v : ℕ) : Line s (reach C t now v) := by unfold Spec.reach; split_ifs <;> exact h.same
theorem unplayed (h : Line s t) (p : ℕ) (m : Bytes) : Line s (unplayed t now p m) := by
  unfold Spec.unplayed; split <;> exact h.same
theorem thank (h : Line s t) (x : Slot) (m : Bytes) : Line s (thank C t x m) := by
  unfold Spec.thank; split <;> exact h.same
theorem markHeld (h : Line s t) (x : Slot) : Line s (markHeld t x) := by
  obtain ⟨_, _, e⟩ := markHeld_eq t x
  rw [e]; exact h.same
theorem broadcast (h : Line s t) (m : Bytes) : Line s (broadcast C t now m).2 := by
  unfold Spec.broadcast; split
  · exact h
  · rename_i x _
    split
    · exact h
    · extract_lets s₁ s₂
      have h₁ : Line s s₁ := (h.thank _ _).markHeld _
      have h₂ : Line s s₂ := ite_keeps h₁ (h₁.reach _)
      clear_value s₂
      split
      · exact h₂
      · split <;> exact h₂.same
theorem vote (h : Line s t) (p : ℕ) (m : Bytes) : Line s (vote C t now p m) := by
  replace h : Line s (heardOf C t now p) := ite_keeps h.same h
  unfold Spec.vote readVote
  generalize heardOf C t now p = t at h
  split
  · exact h
  · rename_i x signer i _
    split
    · exact h
    · extract_lets s₁
      have h₁ : Line s s₁ := ite_keeps (h.reach _) h
      clear_value s₁
      split
      · exact h₁
      · split <;> exact h₁.same
theorem deliver (h : Line s t) (p : ℕ) (m : Bytes) : Line s (deliver C t now p m) := by
  unfold Spec.deliver; extract_lets s₁ slot s₂
  have : Line s s₂ := by
    unfold s₂; split
    · exact h.same
    · split <;> exact h.same
  exact this.same
theorem withdraw (h : Line s t) (p : ℕ) (x : Slot) : Line s (withdraw t p x) := by
  unfold Spec.withdraw; dsimp only; split
  · exact h.same
  · split
    · exact Line.foldl (f := fun (v : State) (g : ℕ × ℕ) => v.mark g.1 (max t.step 1)) (fun _ _ g => g.same) _ h.same
    · exact h.same
theorem join (h : Line s t) (x : Slot) : Line s (join t x).2 := by unfold Spec.join; split <;> exact h.same
theorem failed (h : Line s t) (p : ℕ) (d : Bytes) : Line s (failed t now p d) := by
  unfold Spec.failed; split
  · exact h
  · dsimp only; split_ifs <;> exact h.same
theorem filled (h : Line s t) (p : ℕ) (d sent : Bytes) : Line s (filled C t now p d sent).2 := by
  unfold Spec.filled; split
  · exact h
  · dsimp only; split
    · exact h.failed ..
    · split
      · exact h.failed ..
      · split
        · exact h.failed ..
        · exact Line.deliver h.same ..
theorem close (h : Line s t) (w : ℕ) : Line s (close C t now w) :=
  (Line.foldl (f := fun (v : State) (g : ℕ × ℕ) => v.mark g.1 (max t.step 1)) (fun _ _ g => g.same) _ h).same
theorem park (h : Line s t) (w : ℕ) : Line s (park C t now w).2 := by
  unfold Spec.park; split
  · exact h
  · extract_lets x handed s₁
    have h₁ : Line s s₁ := ite_keeps h.same h
    split
    · exact h
    · exact (h₁.close (C := C) (now := now) w).same
theorem pin (h : Line s t) (subject : Bytes) (j : ℕ) : Line s (pin C t now subject j) := by
  unfold Spec.pin; split
  · exact ite_keeps h.same h
  · exact h
theorem claim (subject salt : Bytes) : ∀ (l : List ℕ) {t : State}, Line s t → Line s (claim C now subject salt l t).2.2
  | [], _, h => h
  | j :: l, _, h => claim subject salt l (h.pin subject j)
theorem round (salt : Bytes) (width : ℕ) : ∀ (l : List ℕ) (count gap most : ℕ) (r : State × Want),
    Line s r.1 → Line s (round C now salt width l count gap most r).1
  | [], _, _, _, _, h => h
  | k :: l, count, gap, most, (t, x), h => by
    unfold Spec.round; dsimp only; split
    · exact h
    · refine round salt width l _ _ _ _ ?_
      have g := Line.claim (C := C) (now := now) (x.offer k).subject salt (x.offer k).shape.signers h
      unfold Spec.ask; dsimp only
      generalize Spec.claim C now (x.offer k).subject salt (x.offer k).shape.signers t = r at g ⊢
      exact g.same
theorem pursue (h : Line s t) (w : ℕ) : Line s (pursue C t now w) := by
  obtain ⟨again, r, hr, e⟩ := pursue_cases C t now w
  have h₃ : Line s r.1 := hr ▸ foldl_keeps (P := fun r : State × Want => Line s r.1) (f := giveAgain)
    (fun _ _ _ g => g.same) _ (h.close (C := C) (now := now) w).same
  rcases e with ⟨k, m, e⟩ | ⟨salt, width, order, z, -, e⟩ <;> rw [e]
  · exact Line.deliver h₃.same ..
  · exact (Line.round (C := C) (now := now) salt width order 0 0 0 (r.1, z) h₃).same
theorem takeTurn (h : Line s t) : Line s (takeTurn C t now) :=
  takeTurn_keeps h (fun u last w k g _ _ _ => by
    have g₁ := Line.round (C := C) (now := now) (draw C u.stepped).1 1 [k] 0 0 0
      ({ u.stepped with wants := u.stepped.wants.set w { slot := (u.stepped.want w).slot } }, u.stepped.want w) g.same
    rw [askInTurn_eq]
    exact g₁.same)
    fun _ _ _ g => g.same
theorem search (s : State) : Line s (search C s now) :=
  search_keeps (P := Line s) (.refl s) (fun _ g => g.same) (fun _ w g => g.park w) (fun _ w g => g.pursue w)
    (fun _ g => g.takeTurn) (fun _ g => g.same) fun _ g => g.same
theorem trim (h : Line s t) (p : ℕ) : Line s (trim C t p) := Line.foldl (fun _ y g => g.withdraw p y) _ h
end Line

/-- The queue is now l. The cycle of validators moved on only if no ask of theirs in l is due. -/
def Cut (C : Conf) (now : ℕ) (s : State) (l : List Waiting) (t : State) : Prop :=
  t.waiting = l ∧ (t.outer = s.outer ∧ t.freeAt = s.freeAt) ∧ (t.cycle = s.cycle ∨ ¬l.any fun x => x.ready ≤ now ∧ x.peer < C.n)
theorem Line.cut (h : Line s t) : Cut C now s s.waiting t := ⟨h.1, h.2.2, .inl h.2.1⟩
theorem Cut.line {l} (h : Cut C now s l t) (g : Line t u) : Cut C now s l u :=
  ⟨g.1.trans h.1, ⟨g.2.2.1.trans h.2.1.1, g.2.2.2.trans h.2.1.2⟩, h.2.2.imp_left g.2.1.trans⟩
theorem Cut.drained (a : t.cycle = s.cycle) (b : t.outer = s.outer ∧ t.freeAt = s.freeAt) :
    Cut C now s t.waiting (drained C t now) := by
  unfold Spec.drained; split
  · exact ⟨rfl, b, .inl a⟩
  · rename_i c; exact ⟨rfl, b, .inr c⟩

theorem cut_block (p : ℕ) (b : Bool) : Line s (block C s now p b) ∨
    b = true ∧ Cut C now s (s.waiting.filter (·.peer ≠ p)) (block C s now p b) := by
  unfold Spec.block; extract_lets s₁ s₂ s₃
  split
  · exact .inl (Line.refl s).same
  · rename_i c
    refine .inr ⟨by simpa using c, Cut.line (t := s₃) ?_ (Line.refl _).same⟩
    exact Cut.drained (t := { s₂ with waiting := s₂.waiting.filter (·.peer ≠ p) }) rfl ⟨rfl, rfl⟩

theorem cut_noted (p : ℕ) (x : Slot) :
    Cut C now s (s.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot) (noted C s now p x) := by
  unfold Spec.noted; extract_lets s₁ s₂
  have h₂ : Cut C now s (s.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot) s₂ :=
    Cut.drained (t := { s₁ with waiting := s₁.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot }) rfl ⟨rfl, rfl⟩
  clear_value s₂
  split <;> exact h₂.line (Line.refl _).same

/-- An announcement changes nothing, or it is counted. -/
theorem announced_exact (p : ℕ) (subject frame d : Bytes) : (announced C s now p subject frame d).2 = s ∨
    ∃ x shape, readSubject subject C.payload = some x ∧ C.layout.shape frame = some shape ∧ x.epoch = C.epoch ∧
      p < C.n ∧ Line (noted C s now p x.slot) (announced C s now p subject frame d).2 ∧
      (announced C s now p subject frame d).2.kept ⊆ (noted C s now p x.slot).kept := by
  cases hx : readSubject subject C.payload with
  | none => exact .inl (by simp only [announced, hx, Option.bind_none])
  | some x =>
    cases hs : C.layout.shape frame with
    | none => exact .inl (by simp only [announced, hx, hs, Option.bind_some, Option.map_none])
    | some shape =>
      by_cases hn : x.epoch ≠ C.epoch ∨ C.n ≤ p
      · exact .inl (by simp only [announced, hx, hs, Option.bind_some, Option.map_some, hn, if_true])
      refine .inr ⟨x, shape, rfl, rfl, by tauto, by omega, ?_⟩
      have : announced C s now p subject frame d = if (noted C s now p x.slot).holds x.slot then
          (true, noted C s now p x.slot) else (true, trim C (listed (noted C s now p x.slot)
            { peer := p, subject, frame, digest := d, shape } x.slot (after now C.grace)) p) := by
        simp only [announced, hx, hs, Option.bind_some, Option.map_some, hn, if_false]; rfl
      rw [this]; split
      · exact ⟨.refl _, fun _ c => c⟩
      · generalize noted C s now p x.slot = v
        exact ⟨Line.trim ((Line.refl v).join x.slot).same p,
          fun _ c => (quiet_join v x.slot).1.kept ((quiet_trim (C := C) (listed v _ x.slot _) p).kept c)⟩

/-- An ask leaves the queue as it was, or joins it, and then one ask of the same peer may give way. -/
theorem cut_asked (p : ℕ) (d salt held : Bytes) : Line s (asked C s now p d salt held).2 ∨
    ∃ y : Waiting, y.peer = p ∧ y.digest = d ∧ now ≤ y.ready ∧ (Cut C now s (s.waiting ++ [y]) (asked C s now p d salt held).2 ∨
      ∃ i, ∃ h : i < (s.waiting ++ [y]).length, (s.waiting ++ [y])[i].peer = p ∧
        C.waiting ≤ s.waiting.countP (·.peer = p) ∧
        Cut C now s ((s.waiting ++ [y]).eraseIdx i) (asked C s now p d salt held).2) := by
  unfold Spec.asked; split
  · exact .inl (Line.refl s).same
  · extract_lets +onlyGivenNames prints
    split
    · exact .inl (.refl s)
    · split
      · exact .inl (ite_keeps (.refl s) (Line.refl s).same)
      · rename_i x k _ _ bits _ _
        extract_lets s₁
        refine .inr ⟨⟨p, x.slot, d, missing C salt (x.digests.zip bits) prints, max now (after x.first C.hold),
          (draw C s₁).2⟩, rfl, rfl, le_max_left .., ?_⟩
        generalize (draw C s₁).2 = toss
        dsimp only; unfold Spec.queue; extract_lets s₂
        have stay : Cut C now s s₂.waiting s₂ := ⟨rfl, ⟨rfl, rfl⟩, .inl rfl⟩
        split
        · rename_i i hi
          split
          · rename_i full
            obtain ⟨a, b⟩ := List.mem_filter.1 ((lowest_of _ _).1 _ hi)
            have a := List.mem_range.1 a
            refine .inr ⟨i, a, ?_, ?_, Cut.line (Cut.drained (C := C) (now := now) (s := s)
              (t := { s₂ with waiting := s₂.waiting.eraseIdx i }) rfl ⟨rfl, rfl⟩) (Line.refl _).same⟩
            · exact (congrArg Waiting.peer (ask_mem s₂ a)).symm.trans (of_decide_eq_true b)
            · have : s₂.waiting.countP (·.peer = p) = s.waiting.countP (·.peer = p) + 1 := by
                show (s.waiting ++ [_]).countP _ = _
                simp [List.countP_append]
              have full : C.waiting < s₂.waiting.countP (·.peer = p) := full
              omega
          · exact .inl stay
        · exact .inl stay

/-- A message is handled by rule 3 or rule 6, or it leaves queue, cycles and store alone. -/
theorem receive_exact (p : ℕ) (m : Bytes) : (Line s (receive C s now p m) ∧ (receive C s now p m).kept ⊆ s.kept) ∨
    ∃ r, Line r (receive C s now p m) ∧ (receive C s now p m).kept = r.kept ∧ ¬(s.peer p).blocked ∧ C.me ≠ some p ∧
      ((∃ a b d, Message.decode m C.size C.payload = some (.announce a b d) ∧ r = (announced C (s.admit p) now p a b d).2) ∨
        ∃ a b d, Message.decode m C.size C.payload = some (.ask a b d) ∧ r = (asked C (s.admit p) now p a b d).2) := by
  unfold receive; split
  · exact .inl ⟨(Line.refl s).deliver .., (quiet_deliver ..).kept⟩
  · extract_lets s₁
    have h₁ : Line s s₁ := (Line.refl s).same
    have last : ∀ r : Bool × State, Line r.2 (match r with
        | (fine, s₂) => if fine then s₂ else s₂.count fun c => { c with malformed := plus c.malformed 1 }) ∧
        (match r with
        | (fine, s₂) => if fine then s₂ else s₂.count fun c => { c with malformed := plus c.malformed 1 } : State).kept =
          r.2.kept := by
      rintro ⟨b, t⟩; dsimp only; split <;> exact ⟨(Line.refl _).same, rfl⟩
    have tr : ∀ {a b c : State}, Line a b → Line b c → Line a c := fun g h => g.same h.1 h.2.1 h.2.2.1 h.2.2.2
    split
    · exact .inl ⟨h₁, fun _ c => c⟩
    · rename_i free
      have free := not_or.1 free
      rw [show s₁.peer p = s.peer p from admit_peer ..] at free
      cases e : Message.decode m C.size C.payload with
      | none => exact .inl ⟨tr h₁ (last (false, s₁)).1, (last (false, s₁)).2 ▸ fun _ c => c⟩
      | some x =>
        cases x with
        | announce a b d =>
          have g : ∀ (r : Bool × State) {c : Prop} [Decidable c], Line r.2 (if c then heed C r.2 now p else r.2) ∧
              (if c then heed C r.2 now p else r.2).kept = r.2.kept := fun r _ _ => by
            split
            exacts [⟨(heed_same ..).2, (heed_same ..).1⟩, ⟨.refl _, rfl⟩]
          exact .inr ⟨_, tr (g _).1 (last (_, _)).1, (last (_, _)).2.trans (g _).2, free.1, free.2, .inl ⟨_, _, _, rfl, rfl⟩⟩
        | ask a b d => exact .inr ⟨_, (last _).1, (last _).2, free.1, free.2, .inr ⟨_, _, _, rfl, rfl⟩⟩
        | fill d parts => exact .inl ⟨tr (h₁.filled ..) (last _).1, (last _).2 ▸ (quiet_filled s₁ ..).kept⟩
        | refuse d => exact .inl ⟨tr (h₁.failed ..) (last (true, _)).1, (last (true, _)).2 ▸ (quiet_failed s₁ ..).kept⟩

/-- How an event that is no tick changes the queue of s into l. -/
inductive Change (C : Conf) (s : State) (e : Event) : List Waiting → Prop
  | none : Change C s e s.waiting
  | block {now p} : e = .block now p true → Change C s e (s.waiting.filter (·.peer ≠ p))
  | cover {p x} : e.names C p x → Change C s e (s.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot)
  | join {y salt held} : e.brings C y.peer = some (.ask y.digest salt held) → (∃ now ∈ e.time, now ≤ y.ready) →
      Change C s e (s.waiting ++ [y])
  | swap {y salt held i} (h : i < (s.waiting ++ [y]).length) : e.brings C y.peer = some (.ask y.digest salt held) →
      (∃ now ∈ e.time, now ≤ y.ready) → (s.waiting ++ [y])[i].peer = y.peer →
      C.waiting ≤ s.waiting.countP (·.peer = y.peer) →
      Change C s e ((s.waiting ++ [y]).eraseIdx i)

theorem step_change {e : Event} (h : ∀ now, e ≠ .tick now) :
    ∃ l, Change C s e l ∧ Cut C (e.time.getD 0) s l (step C s e) ∧ (e.time = none → Line s (step C s e)) := by
  cases e with
  | tick now => exact absurd rfl (h now)
  | counts => exact ⟨_, .none, Line.cut (Line.refl s).same, fun _ => (Line.refl s).same⟩
  | broadcast now m => exact ⟨_, .none, ((Line.refl s).broadcast m).cut, nofun⟩
  | vote now p m => exact ⟨_, .none, ((Line.refl s).vote p m).cut, nofun⟩
  | unplayed now p m => exact ⟨_, .none, ((Line.refl s).unplayed p m).cut, nofun⟩
  | block now p b =>
    rcases cut_block (C := C) (s := s) (now := now) p b with c | ⟨rfl, c⟩
    exacts [⟨_, .none, c.cut, nofun⟩, ⟨_, .block rfl, c, nofun⟩]
  | receive now p m =>
    have ad : ∀ {l t}, Cut C now (s.admit p) l t → Cut C now s l t := fun c => c
    rcases receive_exact (C := C) (s := s) (now := now) p m with c | ⟨r, c, -, -, -, ⟨a, b, d, e, rfl⟩ | ⟨a, b, d, e, rfl⟩⟩
    · exact ⟨_, .none, c.1.cut, nofun⟩
    · rcases announced_exact (C := C) (s := s.admit p) (now := now) p a b d with g | ⟨x, sh, g₁, -, -, -, g, -⟩
      · rw [g] at c; exact ⟨_, .none, ad c.cut, nofun⟩
      · exact ⟨_, .cover (p := p) (x := x.slot) (by simp [Event.names, Event.brings, e, g₁]),
          ad (((cut_noted p x.slot).line g).line c), nofun⟩
    · have br : (Event.receive now p m).brings C p = some (.ask a b d) := by simp [Event.brings, e]
      rcases cut_asked (C := C) (s := s.admit p) (now := now) p a b d with g | ⟨y, rfl, rfl, g₀, g | ⟨i, hi, g₁, g₂, g⟩⟩
      · exact ⟨_, .none, ad (g.cut.line c), nofun⟩
      · exact ⟨_, .join br ⟨now, rfl, g₀⟩, ad (g.line c), nofun⟩
      · exact ⟨_, .swap hi br ⟨now, rfl, g₀⟩ g₁ g₂, ad (g.line c), nofun⟩

end Refine.ChainRelay.Spec.Order
