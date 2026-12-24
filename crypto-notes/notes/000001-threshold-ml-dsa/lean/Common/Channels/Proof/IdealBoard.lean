import Common.Channels.Proof.IdealBase
/-! # Lists of acts on the board, and the invariants that tie it to the simulator -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop} {i : τ.Id} {b b' : Board ρ}
  {a : ρ.At}

/-- Two boards hold the same values. -/
def Board.Like (b b' : Board ρ) : Prop := b.sent = b'.sent ∧ b.vowed = b'.vowed ∧ b.counted = b'.counted ∧ b.used = b'.used
def Board.acts (bad : τ.Id → Prop) (i : τ.Id) (t : List (Act ρ ρ.V ρ.D)) (b : Board ρ) : Board ρ :=
  t.foldl (fun b x => (b.act bad i x).2) b
theorem acts_cons (x) (t : List (Act ρ ρ.V ρ.D)) : b.acts bad i (x :: t) = (b.act bad i x).2.acts bad i t := rfl
theorem acts_snoc (x) (t : List (Act ρ ρ.V ρ.D)) : b.acts bad i (t ++ [x]) = ((b.acts bad i t).act bad i x).2 := by
  simp [Board.acts]
theorem Board.Like.passes (h : b.Like b') : b.Passes bad a ↔ b'.Passes bad a := by
  simp only [Board.Passes, Board.check, h.2.1, h.2.2.1]
theorem put_self {A M : Type} (f : A → τ.Id → Option M) (a : A) (x : M) : put f a i x a i = some x := by simp [put]
theorem put_of_ne {A M : Type} (f : A → τ.Id → Option M) {a a' : A} {j : τ.Id} (x : M) (h : ¬ (a' = a ∧ j = i)) :
    put f a i x a' j = f a' j := by
  unfold put
  by_cases e : a' = a
  · subst e
    have : j ≠ i := fun e' => h ⟨rfl, e'⟩
    simp [this]
  · rw [update_of_ne e]
theorem put_some {A M : Type} {f : A → τ.Id → Option M} {a a' : A} {j : τ.Id} (x : M) (h : (f a' j).isSome) :
    (put f a i x a' j).isSome := by
  by_cases e : a' = a ∧ j = i
  · rw [e.1, e.2, put_self]; rfl
  · rwa [put_of_ne f x e]
variable (x : Act ρ ρ.V ρ.D)
theorem act_offer : (b.act bad i x).2.offer = b.offer ∧ (b.act bad i x).2.leave = b.leave := by
  cases x <;> simp only [Board.act] <;> (repeat' split) <;> simp
/-- An act reads the values and the party's own offer and leave. -/
theorem Board.Like.act (h : b.Like b') (ho : b.offer i = b'.offer i) (hl : b.leave i = b'.leave i) :
    (b.act bad i x).2.Like (b'.act bad i x).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := id h
  cases x with
  | send a v => exact ⟨by simp only [Board.act, h1], h2, h3, h4⟩
  | commit a v => exact ⟨h1, by simp only [Board.act, h2, h4], h3, by simp only [Board.act, h4]⟩
  | release a =>
    simp only [Board.act, ho, h2, h3]
    split
    · split_ifs; exacts [⟨h1, rfl, rfl, h4⟩, h]
    · exact h
  | passes a => simp only [Board.act, hl, h.passes]; split_ifs <;> exact h
  | follow n => exact h
theorem Board.Like.acts (t : List (Act ρ ρ.V ρ.D)) (h : b.Like b') (ho : b.offer i = b'.offer i) (hl : b.leave i = b'.leave i) :
    (b.acts bad i t).Like (b'.acts bad i t) := by
  induction t generalizing b b' with
  | nil => exact h
  | cons x t ih => exact ih (h.act x ho hl) (by rw [(act_offer x).1, (act_offer x).1, ho]) (by rw [(act_offer x).2, (act_offer x).2, hl])
theorem acts_offer (t : List (Act ρ ρ.V ρ.D)) : (b.acts bad i t).offer = b.offer ∧ (b.acts bad i t).leave = b.leave := by
  induction t generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons x t ih => exact ⟨ih.1.trans (act_offer x).1, ih.2.trans (act_offer x).2⟩
/-- A share that counts was committed, and its context is used. -/
def Board.Sound (b : Board ρ) : Prop :=
  ∀ a j, ((b.counted a j).isSome → (b.vowed a j).isSome) ∧ ((b.vowed a j).isSome → b.used j (ρ.ctx a.1))
theorem Board.Sound.act (h : b.Sound) : (b.act bad i x).2.Sound := by
  cases x with
  | commit a v =>
    intro a' j
    simp only [Board.act]
    split_ifs with ok
    · refine ⟨fun c => put_some _ ((h a' j).1 c), fun c => ?_⟩
      by_cases e : a' = a ∧ j = i
      · exact .inr ⟨ok, e.2, by rw [e.1]⟩
      · rw [put_of_ne _ _ e] at c; exact .inl ((h a' j).2 c)
    · exact ⟨(h a' j).1, fun c => .inl ((h a' j).2 c)⟩
  | release a =>
    simp only [Board.act]
    split
    · split_ifs with ok
      · refine fun a' j => ⟨fun c => ?_, (h a' j).2⟩
        by_cases e : a' = a ∧ j = i
        · rw [e.1, e.2]; exact ok.2.1
        · dsimp only at c; rw [put_of_ne _ _ e] at c; exact (h a' j).1 c
      · exact h
    · exact h
  | passes a => simp only [Board.act]; split_ifs <;> exact h
  | send a v => exact h
  | follow n => exact h
theorem Board.Sound.acts (t : List (Act ρ ρ.V ρ.D)) (h : b.Sound) : (b.acts bad i t).Sound := by
  induction t generalizing b with
  | nil => exact h
  | cons x t ih => exact ih (h.act x)
theorem act_sent (h : (b.sent a i).isSome) : (b.act bad i x).2.sent a = b.sent a := by
  cases x with
  | send a' v =>
    simp only [Board.act]
    split_ifs with ok
    · exact funext fun j => put_of_ne _ _ fun e => by rw [e.1, ok.2] at h; cases h
    · rfl
  | release a' => simp only [Board.act]; (repeat' split) <;> rfl
  | passes a' => simp only [Board.act]; split_ifs <;> rfl
  | commit => rfl
  | follow => rfl
theorem acts_sent (t : List (Act ρ ρ.V ρ.D)) (h : (b.sent a i).isSome) : (b.acts bad i t).sent a = b.sent a := by
  induction t generalizing b with
  | nil => rfl
  | cons x t ih => exact (ih (by rwa [act_sent x h])).trans (act_sent x h)
theorem act_vowed (s : b.Sound) {j} (h : (b.vowed a j).isSome ∨ j ≠ i) : (b.act bad i x).2.vowed a j = b.vowed a j := by
  cases x with
  | commit a' v =>
    simp only [Board.act]
    split_ifs with ok
    · refine put_of_ne _ _ fun e => h.elim (fun h => ok.2 ?_) fun h => h e.2
      rw [← e.1, ← e.2]; exact (s a j).2 h
    · rfl
  | release a' => simp only [Board.act]; (repeat' split) <;> rfl
  | passes a' => simp only [Board.act]; split_ifs <;> rfl
  | send => rfl
  | follow => rfl
theorem acts_vowed (t : List (Act ρ ρ.V ρ.D)) (s : b.Sound) {j} (h : (b.vowed a j).isSome ∨ j ≠ i) :
    (b.acts bad i t).vowed a j = b.vowed a j := by
  induction t generalizing b with
  | nil => rfl
  | cons x t ih => exact (ih (s.act x) (by rwa [act_vowed x s h])).trans (act_vowed x s h)
theorem act_counted (h : x ≠ .release a) : (b.act bad i x).2.counted a = b.counted a := by
  cases x with
  | release a' =>
    simp only [Board.act]
    split
    · split_ifs
      · exact funext fun j => put_of_ne _ _ fun e => h (by rw [e.1])
      · rfl
    · rfl
  | passes a' => simp only [Board.act]; split_ifs <;> rfl
  | send => rfl
  | commit => rfl
  | follow => rfl
theorem acts_counted (t : List (Act ρ ρ.V ρ.D)) (h : .release a ∉ t) : (b.acts bad i t).counted a = b.counted a := by
  induction t generalizing b with
  | nil => rfl
  | cons x t ih =>
    rw [List.mem_cons, not_or] at h
    exact (ih h.2).trans (act_counted x (Ne.symm h.1))
theorem act_counted_some {j} (h : (b.counted a j).isSome) : ((b.act bad i x).2.counted a j).isSome := by
  cases x with
  | release a' =>
    simp only [Board.act]
    split
    · split_ifs; exacts [put_some _ h, h]
    · exact h
  | passes a' => simp only [Board.act]; split_ifs <;> exact h
  | send => exact h
  | commit => exact h
  | follow => exact h
/-- With no release at `a`, acts leave the check at `a` as it is. -/
theorem acts_check (t : List (Act ρ ρ.V ρ.D)) (s : b.Sound) (h : .release a ∉ t) : (b.acts bad i t).check bad a = b.check bad a := by
  simp only [Board.check, total, acts_counted t h]
  split_ifs with r
  · exact congrArg some (sum_congr rfl fun j hj => by rw [acts_vowed t s (.inl ((s a j).1 (r j hj)))])
  · rfl
theorem acts_passes (t : List (Act ρ ρ.V ρ.D)) (s : b.Sound) (h : .release a ∉ t) :
    (b.acts bad i t).Passes bad a ↔ b.Passes bad a := by
  simp only [Board.Passes, acts_check t s h, acts_counted t h]

/-- The simulator's copy of each party's state fits the board. -/
def Tied (loc : τ.Id → Γ.Local) (b : Board ρ) : Prop := ∀ j, (∀ a, ((loc j).own a).isSome ↔ (b.vowed a j).isSome) ∧
  (∀ a, (loc j).got a = none → b.counted a j = none) ∧ ∀ c, (loc j).used c ↔ b.used j c
/-- The looks that the message for an act needs. -/
def Needs (i : τ.Id) : Act ρ Unit Unit → Look ρ → Prop
  | .send a _, y => ρ.Member i a ∧ y = .sum a
  | .release a, y => y = .check a
  | _, _ => False
theorem only_part {M : Type} [AddCommGroup M] [Fintype M] {G : Look ρ → Prop} {S shown} {p : Looks ρ (Option M)}
    (h : Only G p) : Only G (part bad i S shown p) := by
  unfold part; dsimp only; split_ifs
  exacts [h.map _, Only.sample _]
theorem only_look {G : Look ρ → Prop} {y : Look ρ} (h : G y) : Only G (look y) := ⟨h, fun _ => trivial⟩
theorem only_emit (n e) (s : Sim Γ) (x : Act ρ Unit Unit) : Only (Needs i x) (s.emit bad i n e x) := by
  cases x with
  | send a v =>
    simp only [Sim.emit]; split_ifs with ok
    · exact (only_run bad _ _ _).bind fun _ => (only_part (only_look (y := .sum a) ⟨ok.1, rfl⟩)).bind fun _ => trivial
    · trivial
  | commit a v =>
    simp only [Sim.emit]; split_ifs
    · exact (only_run bad _ _ _).bind fun _ => (Only.sample _).bind fun _ => (only_run bad _ _ _).bind fun _ => trivial
    · trivial
  | release a =>
    simp only [Sim.emit]; split
    · refine Only.bind (only_part (only_look (y := .check a) rfl)) fun _ => Only.bind (Only.sample _) fun _ => ?_
      exact Only.bind (only_run bad _ _ _) fun _ => trivial
    · trivial
  | passes => simp only [Sim.emit]; split_ifs; exacts [(only_run bad _ _ _).map _, trivial]
  | follow => trivial
end Common.Channels
