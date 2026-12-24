import GyreHelped.Engine.Proof.Luck.Host
import Common.Tools.Calls
/-! # Paths of the engine's game

A positive chance needs one path alone. Fix a table `ω` and one answer `O z` for each private oracle, inside the support of its
law. A list of moves *plays* from one state to another (`Plays`) if the game can answer each move in turn, on the answers `O` and
on draws inside their supports. The adversary that makes these moves in order, whatever the replies (`script`), then ends in
that state, with those replies and that table, with a positive chance (`pr_pos`), since the table is drawn uniformly from a
finite set and each private oracle keeps the answer that it first gave. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField} {α β : Type}

/-! ## One answer -/

/-- One answer for each private oracle. -/
abbrev Fix (p : Setup) (L : Layer.LockField) := (z : Oracle p L) → z.Reply
/-- Each answer has a positive chance. -/
def Fix.Ok (O : Fix p L) : Prop := ∀ z, O z ∈ (Oracle.law z).support
/-- The program can end in the value, on the answers `O` and on draws inside their supports. -/
def Can (O : Fix p L) : Act p L Empty (fun _ => Unit) α → α → Prop
  | .ret a, b => a = b
  | .draw l k, b => ∃ x ∈ l.support, Can O (k x) b
  | .ask (.inl e) _, _ => e.elim
  | .ask (.inr z) k, b => Can O (k (O z)) b
/-- The table holds only answers of `O`. -/
def Agrees (O : Fix p L) (T : Tab p L) : Prop := ∀ z v, T z = some v → v = O z

variable {O : Fix p L}
theorem can_pure (a : α) : Can O (pure a) a := rfl
theorem can_bind {q : Act p L Empty (fun _ => Unit) α} {f : α → Act p L Empty (fun _ => Unit) β} {a : α} {b : β}
    (h : Can O q a) (h' : Can O (f a) b) : Can O (q >>= f) b := by
  induction q with
  | ret a' => obtain rfl : a' = a := h; exact h'
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · exact ih _ h
theorem can_map {q : Act p L Empty (fun _ => Unit) α} (f : α → β) {a : α} (h : Can O q a) : Can O (f <$> q) (f a) :=
  can_bind (f := fun x => pure (f x)) h rfl
theorem can_ask (z : Oracle p L) : Can O (ask z) (O z) := rfl
theorem can_sample {l : PMF α} {a : α} (h : a ∈ l.support) : Can O (sample l) a := ⟨a, h, rfl⟩
theorem can_each {n : ℕ} {f : Fin n → Act p L Empty (fun _ => Unit) α} {v : Fin n → α} (h : ∀ i, Can O (f i) (v i)) :
    Can O (each n f) v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    refine can_bind (h 0) (can_bind (ih (v := fun i => v i.succ) fun i => h i.succ) ?_)
    exact Fin.cons_self_tail v
theorem can_mapM {f : α → Act p L Empty (fun _ => Unit) β} {g : α → β} :
    ∀ l : List α, (∀ a ∈ l, Can O (f a) (g a)) → Can O (l.mapM f) (l.map g)
  | [], _ => by rw [List.mapM_nil]; rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact can_bind (h a (by simp)) (can_bind (can_mapM l fun b hb => h b (by simp [hb])) rfl)

theorem Can.not_leaves {q : Act p L Empty (fun _ => Unit) α} {a : α} (h : Can O q a) : ¬ Leaves (· ≠ a) q := by
  induction q with
  | ret a' => exact fun h' => h' h
  | draw l k ih => obtain ⟨x, -, h⟩ := h; exact fun h' => ih x h (h' x)
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · exact fun h' => ih _ h (h' _)

theorem Can.support (hO : O.Ok) {q : Act p L Empty (fun _ => Unit) α} {a : α} (h : Can O q a) {T : Tab p L}
    (hT : Agrees O T) : ∃ T', Agrees O T' ∧ (a, T') ∈ (lawWith tabHost q T).support := by
  induction q generalizing T with
  | ret a' => obtain rfl : a' = a := h; exact ⟨T, hT, by simp [lawWith]⟩
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨T', h1, h2⟩ := ih x h hT
    exact ⟨T', h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, h2⟩⟩
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · cases hz : T z with
      | some v =>
        obtain rfl := hT z v hz
        obtain ⟨T', h1, h2⟩ := ih _ h hT
        refine ⟨T', h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨(O z, T), ?_, h2⟩⟩
        simp [tabHost, hz]
      | none =>
        have hT₁ : Agrees O (update T z (some (O z))) := fun z' v hv => by
          by_cases e : z' = z
          · subst e; rw [update_self] at hv; exact (Option.some.inj hv).symm
          · rw [update_of_ne e] at hv; exact hT z' v hv
        obtain ⟨T', h1, h2⟩ := ih _ h hT₁
        refine ⟨T', h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨(O z, update T z (some (O z))), ?_, h2⟩⟩
        simp only [tabHost, hz]
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨O z, hO z, rfl⟩

/-! ## A list of moves -/

/-- Moves with their replies. -/
abbrev Trace (p : Setup) (L : Layer.LockField) := List ((mv : Move p L) × mv.Reply)

section Plays
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (O) (ω : Table p L)
/-- The game can answer the moves in turn with these replies, from the first state to the second. -/
inductive Plays : State p L → Trace p L → State p L → Prop
  | nil (s : State p L) : Plays s [] s
  | cons {s s₁ s₂ : State p L} {mv : Move p L} {r : mv.Reply} {l : Trace p L} :
      Can O (answer H E sl ω mv s) (r, s₁) → Plays s₁ l s₂ → Plays s (⟨mv, r⟩ :: l) s₂
/-- Some moves lead from the first state to the second. -/
def Leads (s s' : State p L) : Prop := ∃ l, Plays O H E sl ω s l s'
variable {H E sl O ω}

theorem Plays.append {s s₁ s₂ : State p L} {l l' : Trace p L} (h : Plays O H E sl ω s l s₁) (h' : Plays O H E sl ω s₁ l' s₂) :
    Plays O H E sl ω s (l ++ l') s₂ := by
  induction h with
  | nil => exact h'
  | cons hc _ ih => exact .cons hc (ih h')
theorem Leads.refl (s : State p L) : Leads O H E sl ω s s := ⟨[], .nil s⟩
theorem Leads.trans {s s₁ s₂ : State p L} (h : Leads O H E sl ω s s₁) (h' : Leads O H E sl ω s₁ s₂) :
    Leads O H E sl ω s s₂ := let ⟨_, a⟩ := h; let ⟨_, b⟩ := h'; ⟨_, a.append b⟩
theorem Leads.one {s s₁ : State p L} (mv : Move p L) {r : mv.Reply} (h : Can O (answer H E sl ω mv s) (r, s₁)) :
    Leads O H E sl ω s s₁ := ⟨_, .cons h (.nil _)⟩
theorem Plays.later {s s' : State p L} {l : Trace p L} (h : Plays O H E sl ω s l s') : Later H E sl ω s s' := by
  induction h with
  | nil => exact .refl
  | cons hc _ ih => exact .head ⟨_, _, hc.not_leaves⟩ ih
theorem Leads.reached {s : State p L} (h : Leads O H E sl ω State.empty s) : Reached H E sl ω s :=
  let ⟨_, a⟩ := h; a.later
end Plays

/-- The program that makes the moves in order and gives them with their replies. -/
def script : List (Move p L) → Prog (Move p L) Move.Reply (Trace p L)
  | [] => pure []
  | mv :: l => .ask mv fun r => (⟨mv, r⟩ :: ·) <$> script l

theorem script_calls (o : Move p L → Bool) : ∀ l : List (Move p L), (script l).Calls o (l.countP o)
  | [] => trivial
  | mv :: l => by
    refine ⟨?_, fun r => (script_calls o l).map.mono ?_⟩ <;> rw [List.countP_cons] <;> cases o mv <;> simp

section Chance
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

theorem Plays.support (hO : O.Ok) {s s' : State p L} {l : Trace p L} (h : Plays O H E sl ω s l s') {T : Tab p L}
    (hT : Agrees O T) :
    ∃ T', (l, s', T') ∈ (lawWith (host H E sl ω) (script (l.map (·.1))) (s, T)).support := by
  induction h generalizing T with
  | nil s => exact ⟨T, by simp [script, lawWith_pure]⟩
  | @cons s s₁ s₂ mv r l hc _ ih =>
    obtain ⟨T₁, h1, h2⟩ := hc.support hO hT
    obtain ⟨T₂, h3⟩ := ih h1
    refine ⟨T₂, (PMF.mem_support_bind_iff _ _ _).2 ⟨(r, s₁, T₁), ?_, ?_⟩⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨((r, s₁), T₁), h2, rfl⟩
    · rw [lawWith_map]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, h3, rfl⟩

/-- The play of the adversary that makes the moves and outputs `f` of the replies can end with these replies, in this state and on
this table. -/
theorem Plays.play (hO : O.Ok) {s : State p L} {l : Trace p L} (h : Plays O H E sl ω State.empty l s)
    (f : Trace p L → Run p × Bytes × Sig) :
    (f l, s, ω) ∈ (Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H E sl (f <$> script (l.map (·.1))))).support := by
  obtain ⟨T, hT⟩ := h.support hO (T := fun _ => none) fun _ _ h => by cases h
  rw [law_play]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨(f l, s, T), ?_, rfl⟩
  rw [lawWith_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hT, rfl⟩

theorem closed_bind {q : Prog Empty (fun _ => Unit) α} {f : α → Prog Empty (fun _ => Unit) β} {a : α} {b : β}
    (h : a ∈ (Env.closed.law q).support) (h' : b ∈ (Env.closed.law (f a)).support) :
    b ∈ (Env.closed.law (q >>= f)).support := by
  unfold Env.law at *
  obtain ⟨u, hu, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨x, h2, e2⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
  obtain ⟨v, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).1 h'
  obtain ⟨y, h4, e4⟩ := (PMF.mem_support_map_iff _ _ _).1 h3
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨u, hu, (PMF.mem_support_map_iff _ _ _).2 ⟨y, ?_, e4⟩⟩
  have ev : v = x.2 := Subsingleton.elim (α := Unit) _ _
  rw [ev, ← e2] at h4
  exact (congrArg (fun m => y ∈ PMF.support m) (lawWith_bind (h := Env.closed.answer) q f u)).mpr
    ((PMF.mem_support_bind_iff _ _ _).2 ⟨x, h2, h4⟩)

theorem closed_pos {q : Prog Empty (fun _ => Unit) Prop} {P : Prop} (h : P ∈ (Env.closed.law q).support) (hP : P) :
    0 < Env.closed.Pr q := by
  rw [eq_true hP] at h
  exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 h) (PMF.apply_ne_top _ _)

theorem closed_pure (a : α) : a ∈ (Env.closed.law (pure a : Prog Empty (fun _ => Unit) α)).support := by
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(), (PMF.mem_support_pure_iff _ _).2 rfl, ?_⟩
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨(a, ()), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩

theorem pr_pos_of (𝒜 : Adversary p L) {z : (Run p × Bytes × Sig) × State p L × Table p L}
    (hz : z ∈ (Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H E sl 𝒜)).support)
    (φ : Run p × Bytes × Sig → State p L → Table p L → Prop) (hφ : φ z.1 z.2.1 z.2.2) :
    (0 : ℝ) < (Layer.W H E).Pr (do let (y, s, ω) ← play H E sl 𝒜; pure (φ y s ω)) := by
  have e : (do let (y, s, ω) ← play H E sl 𝒜; pure (φ y s ω) : (Layer.W H E).Prog Prop) =
      (fun z => φ z.1 z.2.1 z.2.2) <$> play H E sl 𝒜 := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  show 0 < Env.closed.Pr ((fun z => φ z.1 z.2.1 z.2.2) <$> play (Q := Empty) (R := fun _ => Unit) H E sl 𝒜)
  refine closed_pos ?_ hφ
  rw [Env.law_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩

/-- **One path gives a positive chance.** An event that holds of the output, the state and the table at the end of a path has a
positive chance under the adversary that makes the path's moves. -/
theorem pr_pos (hO : O.Ok) {s : State p L} {l : Trace p L} (h : Plays O H E sl ω State.empty l s)
    (f : Trace p L → Run p × Bytes × Sig) (φ : Run p × Bytes × Sig → State p L → Table p L → Prop) (hφ : φ (f l) s ω) :
    (0 : ℝ) < (Layer.W H E).Pr (do let (y, s, ω) ← play H E sl (f <$> script (l.map (·.1))); pure (φ y s ω)) :=
  pr_pos_of _ (h.play hO f) φ hφ

variable (O H E sl ω) in
/-- A program of the adversary can end with the value in the second state, from the first, on answers that the game can give. -/
def Does : Prog (Move p L) Move.Reply α → State p L → α → State p L → Prop
  | .ret a, s, b, s' => a = b ∧ s = s'
  | .draw l k, s, b, s' => ∃ x ∈ l.support, Does (k x) s b s'
  | .ask mv k, s, b, s' => ∃ r s₁, Can O (answer H E sl ω mv s) (r, s₁) ∧ Does (k r) s₁ b s'

theorem does_pure (a : α) (s : State p L) : Does O H E sl ω (pure a) s a s := ⟨rfl, rfl⟩
theorem does_call {mv : Move p L} {r : mv.Reply} {s s' : State p L} (h : Can O (answer H E sl ω mv s) (r, s')) :
    Does O H E sl ω (call mv) s r s' := ⟨r, s', h, rfl, rfl⟩
theorem Does.bind {q : Prog (Move p L) Move.Reply α} {f : α → Prog (Move p L) Move.Reply β} {s s₁ s₂ : State p L} {a : α} {b : β}
    (h : Does O H E sl ω q s a s₁) (h' : Does O H E sl ω (f a) s₁ b s₂) : Does O H E sl ω (q >>= f) s b s₂ := by
  induction q generalizing s with
  | ret a' => obtain ⟨rfl, rfl⟩ := h; exact h'
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask mv k ih => obtain ⟨r, s', h1, h⟩ := h; exact ⟨r, s', h1, ih r h⟩
theorem does_each {n : ℕ} {f : Fin n → Prog (Move p L) Move.Reply α} {v : Fin n → α} (I : ℕ → State p L → Prop)
    (h : ∀ (i : Fin n) s, I i s → ∃ s', Does O H E sl ω (f i) s (v i) s' ∧ I (i + 1) s') {s : State p L} (hs : I 0 s) :
    ∃ s', Does O H E sl ω (each n f) s v s' ∧ I n s' := by
  induction n generalizing I s with
  | zero => exact ⟨s, ⟨Subsingleton.elim _ _, rfl⟩, hs⟩
  | succ n ih =>
    obtain ⟨s₁, h1, h2⟩ := h 0 s hs
    obtain ⟨s₂, h3, h4⟩ := ih (v := fun i => v i.succ) (fun m => I (m + 1)) (fun i => h i.succ) h2
    exact ⟨s₂, h1.bind (h3.bind ⟨Fin.cons_self_tail v, rfl⟩), h4⟩
theorem Plays.does {s s' : State p L} {l : Trace p L} (h : Plays O H E sl ω s l s') :
    Does O H E sl ω (script (l.map (·.1))) s l s' := by
  induction h with
  | nil s => exact ⟨rfl, rfl⟩
  | cons hc _ ih => exact ⟨_, _, hc, ih.bind ⟨rfl, rfl⟩⟩
theorem Does.later {q : Prog (Move p L) Move.Reply α} {s s' : State p L} {a : α} (h : Does O H E sl ω q s a s') :
    Later H E sl ω s s' := by
  induction q generalizing s with
  | ret a' => obtain ⟨-, rfl⟩ := h; exact .refl
  | draw l k ih => obtain ⟨x, -, h⟩ := h; exact ih x h
  | ask mv k ih => obtain ⟨r, s₁, h1, h⟩ := h; exact .head ⟨_, _, h1.not_leaves⟩ (ih r h)

theorem Does.support (hO : O.Ok) {q : Prog (Move p L) Move.Reply α} {s s' : State p L} {a : α} (h : Does O H E sl ω q s a s')
    {T : Tab p L} (hT : Agrees O T) : ∃ T', (a, s', T') ∈ (lawWith (host H E sl ω) q (s, T)).support := by
  induction q generalizing s T with
  | ret a' => obtain ⟨rfl, rfl⟩ := h; exact ⟨T, by simp [lawWith]⟩
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨T', h'⟩ := ih x h hT
    exact ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, h'⟩⟩
  | ask mv k ih =>
    obtain ⟨r, s₁, hc, h⟩ := h
    obtain ⟨T₁, h1, h2⟩ := hc.support hO hT
    obtain ⟨T₂, h3⟩ := ih r h h1
    exact ⟨T₂, (PMF.mem_support_bind_iff _ _ _).2 ⟨(r, s₁, T₁), (PMF.mem_support_map_iff _ _ _).2 ⟨((r, s₁), T₁), h2, rfl⟩, h3⟩⟩

/-- The play of an adversary can end as a path of it ends. -/
theorem Does.play (hO : O.Ok) {𝒜 : Adversary p L} {s : State p L} {y : Run p × Bytes × Sig}
    (h : Does O H E sl ω 𝒜 State.empty y s) :
    (y, s, ω) ∈ (Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H E sl 𝒜)).support := by
  obtain ⟨T, hT⟩ := h.support hO (T := fun _ => none) fun _ _ h => by cases h
  rw [law_play]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨(y, s, T), hT, rfl⟩

/-- A script is bounded by its length. -/
theorem script_bounded (l : List (Move p L)) (f : Trace p L → Run p × Bytes × Sig) :
    Bounded (f <$> script l) l.length l.length l.length l.length :=
  ⟨(script_calls _ l).map.mono List.countP_le_length, (script_calls _ l).map.mono List.countP_le_length,
    (script_calls _ l).map.mono List.countP_le_length, (script_calls _ l).map.mono List.countP_le_length⟩
end Chance
end GyreHelped.Engine.Witness
