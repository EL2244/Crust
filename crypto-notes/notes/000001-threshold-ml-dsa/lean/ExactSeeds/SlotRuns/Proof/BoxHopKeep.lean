import ExactSeeds.SlotRuns.Proof.BoxHopFront
/-! The order of acts: counts of calls, and runs of honest parties only. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Hop
open Classical Finset Function Common Engine
open Protocol (State challenges settle)
variable {Q α β σ τ : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ}

theorem quiet_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o n) : (p >>= f).Calls o n :=
  hp.bind_le hf (by omega)
theorem bind_quiet {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o n) (hf : ∀ x, (f x).Calls o 0) : (p >>= f).Calls o n :=
  hp.bind_le hf (by omega)
theorem quiet_foldlM {f : β → α → Prog Q R β} (hf : ∀ b a, (f b a).Calls o 0) (l : List α) (b : β) : (l.foldlM f b).Calls o 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact quiet_bind (hf b a) ih
/-- A program with no calls makes none after a change of the type of calls. -/
theorem quiet_via (p : Prog Empty (fun _ => Unit) α) : (p.via (R' := R) (·.elim)).Calls o 0 :=
  Prog.Calls.via (k := 0) (m := 0) (fun y => y.elim) (Prog.Calls.none p 0)
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ x, Leaves P (f x)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ x, P (f x)) : Leaves P (f <$> p) := leaves_bind p hf
theorem leaves_ite {P : β → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if c then p else p') := by split <;> assumption
theorem bind_leaves {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves P p) (e : ∀ x, P x → f x = f' x) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
/-- Two hosts that agree on the states of an invariant serve a program alike. -/
theorem serve_congr {Q' : Type} {R' : Q' → Type} {h h' : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → Prop}
    (e : ∀ x s, I s → h x s = h' x s) (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q' R' α) {s : σ} (hs : I s) :
    p.serve h s = p.serve h' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | ask x k ih =>
    show h x s >>= _ = h' x s >>= _
    rw [← e x s hs]; exact bind_leaves (keep x s hs) fun r hr => ih r.1 hr

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {C : Finset G.H} {Q₀ : Type} {R₀ : Q₀ → Type} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {side side' : G.Side ρ Q R τ}

theorem quiet_memory (H : Bytes → Out) (cap a s ask st) :
    (memory (G := G) (Q := Q) (R := R) ρ C cap (fun y => pure (H y)) a s ask st).Calls o 0 :=
  (via_memory (R' := R) (·.elim) C cap (fun y => (pure (H y) : Prog Empty (fun _ => Unit) Out)) a s ask st) ▸ quiet_via _
theorem quiet_challenges (hh : ∀ x, (hash x).Calls o 0) (r v) : (challenges Γ hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_bind (.digest hh _ _) fun _ => .map ((Prog.Calls.each fun _ => .challengeOf hh _ _).mono (by simp))
  · trivial

/-- The count `a` for a reply with values of Verdict, and `b` for a test of approvals. -/
def cost (a b : ℕ) : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → ℕ
  | .inr (.reply _ _ _ (some _)) => a
  | .inr (.approved ..) => b
  | _ => 0
theorem calls_front {a b : ℕ} (h₁ : ∀ y, (up y).Calls o 0) (h₂ : ∀ z, (oracle z).Calls o 0) (h₃ : ∀ x, (hash x).Calls o 0)
    (rules : ∀ y x, (side.rules y x).Calls o 0) (macs : ∀ m i u x, (side.macs m i u x).Calls o 0)
    (sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0) (admits : ∀ m i u y x, (side.admits m i u y x).Calls o b)
    (passes : ∀ m i u y x, (side.passes m i u y x).Calls o a) (y st) : (front up oracle hash pk side y st).Calls o (cost a b y) := by
  have close (m i n x) : (closes side m i n x).Calls o 0 := (rules _ _).map
  have speak (m i n u l x) : (speaks pk side m i n u l x).Calls o 0 := (sends ..).map
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact (h₁ y).map
  · exact (h₂ z).map
  cases y <;> simp only [front]
  case fix => exact .ite trivial trivial
  case plain y => cases y <;> first | exact (rules _ _).map | trivial
  case offer => exact .ite trivial (.map (.sample _ _))
  case go =>
    split
    · exact quiet_bind (rules _ _) fun r => by split <;> trivial
    · trivial
  case verdict => exact quiet_bind (rules _ _) fun r => by split <;> trivial
  case start =>
    refine .ite (quiet_bind (rules _ _) fun r => ?_) trivial
    split
    · exact quiet_bind (h₂ _) fun _ => .ite (macs ..).map (speak ..)
    · trivial
  case approved =>
    split
    · exact bind_quiet (admits ..) fun r => .ite (quiet_bind (rules _ _) fun _ => speak ..) (close ..)
    · trivial
  case reply i n e y =>
    split
    · refine .ite (bind_quiet trivial fun r => ?_) (bind_quiet (by cases y; exacts [trivial, passes ..]) fun r => ?_) <;>
        exact .ite (close ..) (quiet_bind (h₂ _) fun _ => .ite (close ..) (quiet_bind (quiet_challenges h₃ _ _) fun _ =>
          quiet_bind (quiet_foldlM (fun _ _ => rules _ _) _ _) fun _ => .ite trivial (speak ..)))
    · trivial

/-- Corrupt parties have no runs. -/
def Honest (C : Finset G.H) (m : G.Mem ρ) : Prop := ∀ i ∈ C, m.runs i = []
theorem Honest.put {m : G.Mem ρ} (h : Honest C m) (i n x) : Honest C (m.put i n x) := fun j hj => by
  by_cases e : j = i
  · subst e; simp [Mem.put, h j hj]
  · simp [Mem.put, e, h j hj]
theorem Honest.not_mem {m : G.Mem ρ} (h : Honest C m) {i} {n : ℕ} {x} (e : (m.runs i)[n]? = some x) : i ∉ C := fun c => by
  simp [h i c] at e
/-- The rules refuse a start of a corrupt party. -/
def Refuses (C : Finset G.H) (side : G.Side ρ Q R τ) : Prop := ∀ i ∈ C, ∀ r x, side.rules (.start i r) x = pure (.refused, x)
theorem front_honest (no : Refuses C side) (y) (st : G.Mem ρ × τ) (h : Honest C st.1) :
    Leaves (fun r => Honest C r.2.1) (front up oracle hash pk side y st) := by
  have close {m} (h : Honest C m) (i n x) : Leaves (fun r => Honest C r.2.1) (closes side m i n x) := leaves_map _ fun _ => h.put _ _ _
  have speak {m} (h : Honest C m) (i n u l x) : Leaves (fun r => Honest C r.2.1) (speaks pk side m i n u l x) :=
    leaves_map _ fun _ => h.put _ _ _
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact leaves_map _ fun _ => h
  · exact leaves_map _ fun _ => h
  cases y <;> simp only [front]
  case fix => exact leaves_ite h h
  case plain y =>
    cases y
    case closeRun => exact leaves_map _ fun _ => h.put _ _ _
    case restart i =>
      refine leaves_map _ fun _ j hj => ?_
      by_cases e : j = i
      · subst e; simp [show m.runs j = [] from h j hj]
      · simpa [e] using h j hj
    all_goals first | exact leaves_map _ fun _ => h | exact h
  case offer => exact leaves_ite h (leaves_map _ fun _ => h)
  case go =>
    split
    · exact leaves_bind _ fun r => by split <;> exact h
    · exact h
  case verdict =>
    refine leaves_bind _ fun r => ?_
    split
    · show Honest C (ite ..); split <;> exact h
    · exact h
  case start i r pl =>
    refine leaves_ite ?_ h
    by_cases c : i ∈ C
    · rw [no i c]; exact h
    refine leaves_bind _ fun r => ?_
    split
    · refine leaves_bind _ fun g => ?_
      have h' (l) : Honest C { m with runs := update m.runs i l } := fun j hj => by
        simpa [show j ≠ i by rintro rfl; exact c hj] using h j hj
      exact leaves_ite (leaves_map _ fun _ => h' _) (speak (h' _) ..)
    · exact h
  case approved =>
    split
    · exact leaves_bind _ fun r => leaves_ite (leaves_bind _ fun _ => speak h ..) (close h ..)
    · exact h
  case reply i n e y =>
    split
    · refine leaves_ite (leaves_bind _ fun r => ?_) (leaves_bind _ fun r => ?_) <;>
        exact leaves_ite (close h ..) (leaves_bind _ fun _ => leaves_ite (close h ..) (leaves_bind _ fun _ =>
          leaves_bind _ fun _ => leaves_ite (h.put _ _ _) (speak h ..)))
    · exact h

/-- Two sides agree on the rules and on the acts of honest parties. -/
structure Agree (C : Finset G.H) (side side' : G.Side ρ Q R τ) : Prop where
  rules : side.rules = side'.rules
  macs : ∀ m, ∀ i ∉ C, side.macs m i = side'.macs m i
  admits : ∀ m, ∀ i ∉ C, side.admits m i = side'.admits m i
  passes : ∀ m, ∀ i ∉ C, side.passes m i = side'.passes m i
  sends : ∀ m, ∀ i ∉ C, side.sends m i = side'.sends m i
theorem front_congr (no : Refuses C side) (e : Agree C side side') (y) (st : G.Mem ρ × τ) (h : Honest C st.1) :
    front up oracle hash pk side y st = front up oracle hash pk side' y st := by
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · rfl
  · rfl
  cases y <;> simp only [front, ← e.rules]
  case start i r pl =>
    by_cases c : i ∈ C
    · simp only [no i c, pure_bind]
    · simp only [speaks, e.macs _ i c, e.sends _ i c]
  case approved i n y =>
    split
    · next q => simp only [speaks, closes, e.rules, e.admits _ i (h.not_mem q), e.sends _ i (h.not_mem q)]
    · rfl
  case reply i n _ y =>
    split
    · next q => simp only [speaks, closes, e.rules, e.passes _ i (h.not_mem q), e.sends _ i (h.not_mem q)]
    · rfl
end ExactSeeds.SlotRuns.Proof.Hop
