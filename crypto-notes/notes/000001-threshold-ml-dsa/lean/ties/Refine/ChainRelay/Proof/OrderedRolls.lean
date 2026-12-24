import Refine.ChainRelay.Proof.TallyRun
/-! Outside of answers the running cycles do not fall, and no peer's cycle changes. -/
namespace Refine.ChainRelay.Spec.Order
open Tally
variable {C : Conf} {s t u : State} {now : ℕ}

/-- The cycle of validators does not fall, and that of other peers stays. -/
def Rolls (s t : State) : Prop := plus s.cycle 1 ≤ plus t.cycle 1 ∧ t.outer = s.outer

namespace Rolls
theorem refl (s : State) : Rolls s s := ⟨le_rfl, rfl⟩
theorem same (h : Rolls s t) (a : u.cycle = t.cycle := by rfl) (b : u.outer = t.outer := by rfl) : Rolls s u :=
  ⟨a ▸ h.1, b ▸ h.2⟩
theorem drained (h : Rolls s t) : Rolls s (drained C t now) := by
  unfold Spec.drained; split
  · exact h
  · exact ⟨h.1.trans (by simp only [plus]; omega), h.2⟩
theorem foldl {α : Type} {f : State → α → State} (g : ∀ t x, Rolls s t → Rolls s (f t x)) (l : List α) (h : Rolls s t) :
    Rolls s (l.foldl f t) := foldl_keeps (P := Rolls s) (fun t x _ => g t x) _ h
theorem reach (h : Rolls s t) (v : ℕ) : Rolls s (reach C t now v) := by unfold Spec.reach; split_ifs <;> exact h.same
theorem unplayed (h : Rolls s t) (p : ℕ) (m : Bytes) : Rolls s (unplayed t now p m) := by
  unfold Spec.unplayed; split <;> exact h.same
theorem thank (h : Rolls s t) (x : Slot) (m : Bytes) : Rolls s (thank C t x m) := by
  unfold Spec.thank; split <;> exact h.same
theorem markHeld (h : Rolls s t) (x : Slot) : Rolls s (markHeld t x) := by
  obtain ⟨_, _, e⟩ := markHeld_eq t x
  rw [e]; exact h.same
theorem broadcast (h : Rolls s t) (m : Bytes) : Rolls s (broadcast C t now m).2 := by
  unfold Spec.broadcast; split
  · exact h
  · rename_i x _
    split
    · exact h
    · extract_lets s₁ s₂
      have h₁ : Rolls s s₁ := (h.thank _ _).markHeld _
      have h₂ : Rolls s s₂ := ite_keeps h₁ (h₁.reach _)
      clear_value s₂
      split
      · exact h₂
      · split <;> exact h₂.same
theorem vote (h : Rolls s t) (p : ℕ) (m : Bytes) : Rolls s (vote C t now p m) := by
  replace h : Rolls s (heardOf C t now p) := ite_keeps h.same h
  unfold Spec.vote readVote
  generalize heardOf C t now p = t at h
  split
  · exact h
  · rename_i x signer i _
    split
    · exact h
    · extract_lets s₁
      have h₁ : Rolls s s₁ := ite_keeps (h.reach _) h
      clear_value s₁
      split
      · exact h₁
      · split <;> exact h₁.same
theorem turnAway (h : Rolls s t) (i : ℕ) : Rolls s (turnAway C t now i) :=
  (Rolls.drained (C := C) (now := now) (t := { t with waiting := t.waiting.eraseIdx i }) h.same).same
theorem queue (h : Rolls s t) (x : Waiting) : Rolls s (queue C t now x) := by
  unfold Spec.queue; extract_lets s₁
  have h₁ : Rolls s s₁ := h.same
  split
  · exact ite_keeps (h₁.turnAway _) h₁
  · exact h₁
theorem asked (h : Rolls s t) (p : ℕ) (d salt held : Bytes) : Rolls s (asked C t now p d salt held).2 := by
  unfold Spec.asked; split
  · exact h.same
  · extract_lets +onlyGivenNames prints
    split
    · exact h
    · split
      · exact ite_keeps h h.same
      · exact Rolls.queue h.same _
theorem deliver (h : Rolls s t) (p : ℕ) (m : Bytes) : Rolls s (deliver C t now p m) := by
  unfold Spec.deliver; extract_lets s₁ slot s₂
  have : Rolls s s₂ := by
    unfold s₂; split
    · exact h.same
    · split <;> exact h.same
  exact this.same
theorem block (h : Rolls s t) (p : ℕ) (b : Bool) : Rolls s (block C t now p b) := by
  unfold Spec.block; extract_lets s₁ s₂ s₃
  have h₃ : Rolls s s₃ := Rolls.drained h.same
  split
  · exact h.same
  · exact h₃.same
theorem withdraw (h : Rolls s t) (p : ℕ) (x : Slot) : Rolls s (withdraw t p x) := by
  unfold Spec.withdraw; dsimp only; split
  · exact h.same
  · split
    · exact Rolls.foldl (f := fun (v : State) (g : ℕ × ℕ) => v.mark g.1 (max t.step 1)) (fun _ _ g => g.same) _ h.same
    · exact h.same
theorem join (h : Rolls s t) (x : Slot) : Rolls s (join t x).2 := by unfold Spec.join; split <;> exact h.same
theorem noted (h : Rolls s t) (p : ℕ) (x : Slot) : Rolls s (noted C t now p x) := by
  unfold Spec.noted; extract_lets s₁ s₂
  have h₂ : Rolls s s₂ := Rolls.drained h.same
  split <;> exact h₂.same
theorem announced (h : Rolls s t) (p : ℕ) (subject frame d : Bytes) :
    Rolls s (announced C t now p subject frame d).2 := by
  rcases announced_cases C t now p subject frame d with e | ⟨x, sh, -, -, e | e⟩ <;> rw [e]
  · exact h
  · exact h.noted p x
  · exact Rolls.foldl (fun _ y g => g.withdraw p y) _ ((h.noted p x).join x).same
theorem failed (h : Rolls s t) (p : ℕ) (d : Bytes) : Rolls s (failed t now p d) := by
  unfold Spec.failed; split
  · exact h
  · dsimp only; split_ifs <;> exact h.same
theorem filled (h : Rolls s t) (p : ℕ) (d sent : Bytes) : Rolls s (filled C t now p d sent).2 := by
  unfold Spec.filled; split
  · exact h
  · dsimp only; split
    · exact h.failed ..
    · split
      · exact h.failed ..
      · split
        · exact h.failed ..
        · exact Rolls.deliver h.same ..
theorem receive (h : Rolls s t) (p : ℕ) (m : Bytes) : Rolls s (receive C t now p m) := by
  unfold Spec.receive; split
  · exact h.deliver ..
  · extract_lets s₁
    have h₁ : Rolls s s₁ := h.same
    have last : ∀ r : Bool × State, Rolls s r.2 → Rolls s (match r with
        | (fine, s₂) => if fine then s₂ else s₂.count fun c => { c with malformed := plus c.malformed 1 }) := by
      rintro ⟨b, v⟩ g; exact ite_keeps g g.same
    split
    · exact h₁
    · refine last _ ?_
      split
      · exact ite_keeps ((h₁.announced ..).same (heed_same ..).2.2.1 (heed_same ..).2.2.2.1) (h₁.announced ..)
      exacts [h₁.asked .., h₁.filled .., h₁.failed .., h₁]
theorem close (h : Rolls s t) (w : ℕ) : Rolls s (close C t now w) :=
  (Rolls.foldl (f := fun (v : State) (g : ℕ × ℕ) => v.mark g.1 (max t.step 1)) (fun _ _ g => g.same) _ h).same
theorem park (h : Rolls s t) (w : ℕ) : Rolls s (park C t now w).2 := by
  unfold Spec.park; split
  · exact h
  · extract_lets x handed s₁
    have h₁ : Rolls s s₁ := ite_keeps h.same h
    split
    · exact h
    · exact (h₁.close (C := C) (now := now) w).same
theorem pin (h : Rolls s t) (subject : Bytes) (j : ℕ) : Rolls s (pin C t now subject j) := by
  unfold Spec.pin; split
  · exact ite_keeps h.same h
  · exact h
theorem claim (subject salt : Bytes) : ∀ (l : List ℕ) {t : State}, Rolls s t → Rolls s (claim C now subject salt l t).2.2
  | [], _, h => h
  | j :: l, _, h => claim subject salt l (h.pin subject j)
theorem round (salt : Bytes) (width : ℕ) : ∀ (l : List ℕ) (count gap most : ℕ) (r : State × Want),
    Rolls s r.1 → Rolls s (round C now salt width l count gap most r).1
  | [], _, _, _, _, h => h
  | k :: l, count, gap, most, (t, x), h => by
    unfold Spec.round; dsimp only; split
    · exact h
    · exact round salt width l _ _ _ _ (Rolls.claim (C := C) (now := now) (x.offer k).subject salt _ h).same
theorem pursue (h : Rolls s t) (w : ℕ) : Rolls s (pursue C t now w) := by
  obtain ⟨again, r, hr, e⟩ := pursue_cases C t now w
  have h₃ : Rolls s r.1 := hr ▸ foldl_keeps (P := fun r : State × Want => Rolls s r.1) (f := giveAgain)
    (fun _ _ _ g => g.same) _ (h.close (C := C) (now := now) w).same
  rcases e with ⟨k, m, e⟩ | ⟨salt, width, order, z, -, e⟩ <;> rw [e]
  · exact Rolls.deliver h₃.same ..
  · exact (Rolls.round (C := C) (now := now) salt width order 0 0 0 (r.1, z) h₃).same
theorem takeTurn (h : Rolls s t) : Rolls s (takeTurn C t now) :=
  takeTurn_keeps h (fun u last w k g _ _ _ => by
    have g₁ := Rolls.round (C := C) (now := now) (draw C u.stepped).1 1 [k] 0 0 0
      ({ u.stepped with wants := u.stepped.wants.set w { slot := (u.stepped.want w).slot } }, u.stepped.want w) g.same
    rw [askInTurn_eq]
    exact g₁.same)
    fun _ _ _ g => g.same
theorem search (s : State) : Rolls s (search C s now) :=
  search_keeps (P := Rolls s) (.refl s) (fun _ g => g.same) (fun _ w g => g.park w) (fun _ w g => g.pursue w)
    (fun _ g => g.takeTurn) (fun _ g => g.same) fun _ g => g.same
end Rolls

/-- No peer's cycle has changed. -/
def Stays (s t : State) : Prop := ∀ q, (t.peer q).cycle = (s.peer q).cycle
theorem Stays.quiet (h : Stays s t) (g : Quiet t u) : Stays s u :=
  fun q => (congrArg (·.2.2) (g.money q)).trans (h q)
theorem Stays.refl (s : State) : Stays s s := fun _ => rfl
theorem stays_broadcast (m : Bytes) : Stays s (broadcast C s now m).2 := by
  rcases broadcast_cases (C := C) (now := now) s m with g | ⟨t, k, rest, g, -, e, -⟩
  · exact (Stays.refl s).quiet g
  · rw [e]; exact fun q => (Stays.refl s).quiet g q
theorem stays_receive (p : ℕ) (m : Bytes) : Stays s (receive C s now p m) := by
  have h := (Stays.refl s).quiet (.admit s p)
  rcases receive_cases (C := C) (now := now) s p m with g | ⟨subject, frame, d, -, g⟩ | ⟨d, salt, held, -, g⟩
  · exact (Stays.refl s).quiet g
  · refine Stays.quiet ?_ g
    rcases announced_steps (C := C) (now := now) (s.admit p) p subject frame d with e | ⟨x, sh, t, -, -, g₁, e⟩
    · rw [e]; exact h
    · have h₁ : Stays s (heardBy t p x.slot) := by
        obtain ⟨l, e, -⟩ := heardBy_eq t p x.slot
        rw [e]; exact fun q => h.quiet g₁ q
      rcases e with e | ⟨u, w, due, g₂, -, g₃⟩
      · rw [e]; exact h₁
      · refine Stays.quiet ?_ g₃
        exact fun q => h₁.quiet g₂ q
  · refine Stays.quiet ?_ g
    rcases asked_cases (C := C) (now := now) (s.admit p) p d salt held with e | e | ⟨k, x, w, u, -, -, -, -, -, g₁, e⟩
    · rw [e]; exact h
    · rw [e]; exact h
    · have h₁ : Stays s u := Stays.quiet (t := took (s.admit p) k x w) h g₁
      rcases e with e | ⟨i, -, e⟩ <;> rw [e]
      · exact h₁
      · exact fun q => Stays.quiet (t := { u with waiting := u.waiting.eraseIdx i }) h₁ (.drained (C := C) (now := now) _) q

end Refine.ChainRelay.Spec.Order
