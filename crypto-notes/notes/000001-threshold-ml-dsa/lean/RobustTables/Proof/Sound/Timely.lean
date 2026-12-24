import RobustTables.Proof.Sound.TimelyNet

/-! # Progress: all calls come in time -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Timing
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α : Type} {ε : ℝ}

variable (C C' Q key g Z) in
/-- The network carries out the order in time. -/
def Prompt : X.Deed → Both' Z → Prop | .inl z, u => Timed C C' Q key g (network C Z z u.1) u.2 | .inr _, _ => True
variable (C C' Q key g Z) in
abbrev Timed' (A : X.Office' α) (u : Both' Z) : Prop := Safe (Carries C C' Q key g Z) (Prompt C C' Q key g Z) A u
variable (C key g Z) in
/-- The facts from the key on, with the items of `M` made. -/
def Has (M : Set Item) (u : Both' Z) : Prop := Firm.Set C key g Z u ∧ M ⊆ u.1.fixed
/-- The items in stock. -/
def stock (B : Books p) : Set Item := {y | (∃ x ∈ B.attempts, y = .attempt x.attempt) ∨ (∃ κ ∈ B.kits, y = .kit κ) ∨ ∃ n ∈ B.coins, y = .coin n}

theorem On.mono {L L' : Listing p → Prop} (h : ∀ l, L l → L' l) {z : Bytes ⊕ X.Order} (o : On L z) : On L' z := by
  unfold On at *
  split at o
  exacts [h _ o, h _ o, h _ o, fun j d m ψ e => h _ (o j d m ψ e), trivial]
theorem make_fixed {step} (l : List Item) {w w' : (Name → X.R.Slot) × X.Net Z.σ} {s t : X.State} (h : Path step (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) w) s w' t) :
    w.2.fixed ⊆ w'.2.fixed ∧ ∀ y ∈ l, y ∈ w'.2.fixed := by
  induction l generalizing w s with
  | nil => obtain ⟨rfl, -⟩ := h; exact ⟨le_rfl, by simp⟩
  | cons y l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨w₁, _, h₀, h'⟩ := path_bind.1 h
    obtain ⟨N₁, u₁, h₁, h₀⟩ := path_bind.1 h₀
    obtain ⟨⟨_, N₂⟩, u₂, h₂, rfl, -⟩ := path_bind.1 h₀
    have e : N₂.fixed = w.2.fixed ∪ {x | some y = some x} := (naming_fixed h₂).trans (by rw [making_fixed h₁])
    have := ih h'
    refine ⟨fun z hz => this.1 (e ▸ .inl hz), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [this.1 (e ▸ .inr rfl), this.2 z hz]
theorem stock_suffer (B : Books p) (e) : stock (B.suffer e) = stock B := rfl
theorem stock_list (B : Books p) (l r) : stock (B.afterList l r) ⊆ stock B := by
  have e : stock (B.afterList l r) = stock { B with
      attempts := (B.afterList l r).attempts, kits := (B.afterList l r).kits, coins := (B.afterList l r).coins } := rfl
  rw [e]
  rintro y (⟨x, h, rfl⟩ | ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩)
  · exact .inl ⟨x, by cases r <;> exact (List.mem_filter.1 h).1, rfl⟩
  · exact .inr (.inl ⟨x, by cases r <;> exact (List.mem_filter.1 h).1, rfl⟩)
  · exact .inr (.inr ⟨x, by cases r <;> exact (List.mem_filter.1 h).1, rfl⟩)
theorem stock_batch (B : Books p) (b) (r : Except (Event p) (List Stock)) (h : ∀ x, r = .ok x → ∀ y ∈ x, y.attempt ∈ X.attempts b) :
    stock (B.afterBatch X b r) ⊆ stock B ∪ {y | y ∈ X.items b} := by
  cases r with
  | error e => exact Set.subset_union_left
  | ok x =>
    rintro y (⟨z, m, rfl⟩ | ⟨z, m, rfl⟩ | ⟨z, m, rfl⟩) <;> rcases List.mem_append.1 m with m | m
    · exact .inl (.inl ⟨z, m, rfl⟩)
    · obtain ⟨a, m, e⟩ := List.mem_filterMap.1 (h x rfl z m)
      cases a <;> cases e
      exact .inr m
    · exact .inl (.inr (.inl ⟨z, m, rfl⟩))
    · obtain ⟨a, m, e⟩ := List.mem_filterMap.1 m
      cases a <;> cases e
      exact .inr m
    · exact .inl (.inr (.inr ⟨z, m, rfl⟩))
    · obtain ⟨a, m, e⟩ := List.mem_filterMap.1 m
      cases a <;> cases e
      exact .inr m
theorem in_stock {B : Books p} {l plan} (h : B.Admits X Q (.list l plan)) : In (stock B) l := by
  obtain ⟨-, -, -, -, -, -, c, h, -⟩ := h
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact .inr (.inr ⟨_, c, rfl⟩)
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨κ, z, hz, e, -⟩ := h x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [.inl ⟨z, hz, by rw [e]⟩, .inr (.inl ⟨_, κ, rfl⟩)]

section
variable (k : Keeps) (k' : KeepsNet) (fine : X.Fine C C' ε)
include k k' fine
theorem Has.carries {M} (x u r u') (h : Carries C C' Q key g Z x u r u') (i : Has C key g Z M u) : Has C key g Z M u' := by
  have n := k' p X C C' Q ε key g Z fine x u r u' h i.1.sane (by rw [i.1.key]; simp) i.1.named i.1.net
  cases x with
  | inr x => rw [h.2]; exact i
  | inl z =>
    have e := Sane.plays k fine h i.1.sane
    exact ⟨⟨e.1, n.1, e.2.key _ i.1.key, names_stay e.2 i.1.named⟩, i.2.trans n.2.1⟩
theorem Has.path {M} {A : X.Office' α} {u a u'} (i : Has C key g Z M u) (h : Path (Carries C C' Q key g Z) A u a u') : Has C key g Z M u' :=
  (Path.keeps (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun x s r t h i => ⟨i.carries k k' fine x s r t h, trivial⟩) h i).1
theorem timed_on {M} {E} {A : X.Office' α} {u} (h : Only (On' (In M)) E A) (i : Has C key g Z M u) : Timed' C C' Q key g Z A u :=
  Only.safe (G := On' (In M)) (Has.carries k k' fine) (fun x u i o => by
    cases x with
    | inr x => trivial
    | inl z => exact timed_network k fine z ⟨i.1.sane, i.1.net.fixed⟩ (by rw [i.1.key]; simp) i.1.named (On.mono (fun l h y hy => i.2 (h y hy)) o)) h i
theorem prepare_fixed {M A b size u r u'} (i : Has C key g Z M u) (h : Path (Carries C C' Q key g Z) (plain (prepare A b size).run) u r u') :
    Has C key g Z (M ∪ {y | y ∈ X.items b}) u' := by
  obtain ⟨a, w, h₁, h₂⟩ := h
  have i₁ := i.carries k k' fine _ _ _ _ h₁
  exact Has.path k k' fine ⟨i₁.1, Set.union_subset i₁.2 (make_fixed _ h₁).2⟩ h₂
theorem timed_session (pk : Public) (next : Books p → Turn p) (n : ℕ) {B : Books p} {u} (i : Has C key g Z (stock B) u) :
    Timed' C C' Q key g Z (session' pk Q next n B) u := by
  induction n generalizing B u with
  | zero => exact safe_pure
  | succ n ih =>
    unfold session'
    dsimp only
    split
    · rename_i ad
      split
      · rename_i b size e
        refine safe_bind (safe_map (timed_on k k' fine (o_plain (w_prepare ..)) i)) fun B' u' h => ih ?_
        obtain ⟨r, h', rfl⟩ := path_map.1 h
        have j := prepare_fixed k k' fine i h'
        exact ⟨j.1, (stock_batch B b r ((o_plain (L := fun _ => True) (w_prepare ..)).path h')).trans j.2⟩
      · rename_i l plan e
        refine safe_bind (safe_map (timed_on k k' fine (c_serve _ _ _ (in_stock (e ▸ ad))) i)) fun B' u' h => ih ?_
        obtain ⟨r, h, rfl⟩ := path_map.1 h
        have j := i.path k k' fine h
        exact ⟨j.1, (stock_list B l r).trans j.2⟩
      · exact safe_bind safe_pure fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ih i
    · exact safe_bind safe_pure fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ih i
omit k' in
/-- After the key has shown, the facts hold. -/
theorem key_set {pk : Public} {u'} (h : Carries C C' Q key g Z (.inl (.inr .key)) ({ own := Z.start }, {}, {}, {}) (some pk) u') : Firm.Set C key g Z u' := by
  have s₀ := (k p X C C' Q ε key g fine).1
  obtain ⟨⟨a, N₁⟩, s₁, h₁, h⟩ := path_bind.1 h
  obtain ⟨⟨m, N₂⟩, s₂, h₂, e, e'⟩ := path_bind.1 h
  obtain ⟨N', s'⟩ := u'
  cases e; cases e'
  have f : N₂.fixed = ∅ := by rw [show N₂.fixed = _ from naming_fixed h₂, aloud_fixed h₁]; simp
  have e₁ := Sane.plays k fine h₁ s₀
  have e₂ := Sane.plays k fine h₂ e₁.1
  obtain ⟨r, t₁, g₁, g₂⟩ := path_bind.1 h₁
  obtain ⟨r', t₂, g₂, e, e'⟩ := path_bind.1 g₂
  obtain ⟨⟨m', N₃⟩, t₃, g₃, g₄⟩ := path_bind.1 h₂
  obtain ⟨_, t₄, g₄, e₄, e₅⟩ := path_bind.1 g₄
  have hk : t₁.2.1.desk.book.key = some pk := by
    obtain ⟨-, h⟩ := (plays_late (by simp) (by simp)).1 g₁
    obtain ⟨b, B, V', h, e₃⟩ := (mem_step_call (by exact ⟨trivial, trivial⟩)).1 h
    have e₆ : t₁.2.1.desk.book = B := congrArg (·.2.1.desk.book) e₃
    have e₇ : r.1 = b := congrArg (·.1.1) e₃
    have e₈ : some pk = r.1 := congrArg (·.1) e
    rw [e₆, e₈, e₇]
    simp only [Book.step, if_false, path_map, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, rfl⟩ := h
    rfl
  have hk' := e₂.2.key _ (e' ▸ (Sane.plays k fine g₂ (Sane.plays k fine g₁ s₀).1).2.key _ hk)
  refine ⟨e₂.1, ⟨fun y hy => by rw [f] at hy; exact hy.elim, ?_⟩, by rw [hk', e₂.1.key pk hk'], naming_names k fine e₁.1 (by simp) h₂⟩
  have q₁ := (tell_quiet g₂).holds fun _ _ e => by cases e
  have e₉ : N₁ = r'.2 := congrArg (·.2) e
  have q₂ := (tell_quiet g₃).holds (e₉ ▸ q₁)
  have e₁₀ : N₂.asked = N₃.asked := congrArg (·.2.asked) e₄
  exact e₁₀ ▸ q₂
theorem timed_coordinator (next : Books p → Turn p) (n : ℕ) : Timed' C C' Q key g Z (coordinator' X Q next n) ({ own := Z.start }, {}, {}, {}) := by
  refine ⟨timed_key k fine ⟨(k p X C C' Q ε key g fine).1, fun _ h => h.elim⟩, fun r u h => ?_⟩
  cases r with
  | none => trivial
  | some pk => exact timed_session k k' fine pk next n ⟨key_set k fine h, by rintro y (⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩) <;> cases h⟩
theorem timed_noted (next : Books p → Turn p) (n : ℕ) : Timed C C' Q key g (noted C Z Q next n) ({}, {}, {}) := by
  refine safe_serve (fun (w : X.Net Z.σ × X.Log) s => (w.1, s)) (fun y w u h => ?_) (fun y w u r u' h => ?_) (timed_coordinator (key := key) (g := g) k k' fine next n)
  · cases y with
    | inl z => exact safe_map h
    | inr x => exact fun s _ => safe_map ⟨trivial, fun _ _ _ => trivial⟩
  · cases y with
    | inl z => obtain ⟨a, h', rfl⟩ := path_map.1 h; exact h'
    | inr x =>
      obtain ⟨s, w', h₀, h₁⟩ := path_bind.1 h
      obtain ⟨-, rfl⟩ := path_sample.1 h₀
      obtain ⟨χ, h₂, rfl⟩ := path_map.1 h₁
      clear h h₀ h₁
      obtain ⟨F, W, V⟩ := w'
      obtain ⟨e, h⟩ := (plays_late (by simp) (by simp)).1 h₂
      simp only [step, mem_fixed_map, Prod.mk.injEq] at h
      obtain ⟨a, ha, e₁, e₂⟩ := h
      exact ⟨e₁.trans (mem_asked.1 ha), Prod.ext rfl (Prod.ext e e₂)⟩
end
end Timing
open Timing

/-- All calls for tags and for the weights of disputes come after the items of their views are named. -/
theorem timely_of (k : Keeps) (k' : KeepsNet) : Timely := fun p X C C' Z Q ε g key next n fine r hr => by
  rw [timed, mem_fixed_serve] at hr
  refine Safe.flag (step := Moves C C' Q key g) (P := fun x s => s.1.InTime x) (fun x s a t h => ?_) (timed_noted k k' fine next n) hr trivial
  obtain ⟨b, h', e⟩ := mem_fixed_map.1 h
  cases e
  refine ⟨?_, fun f i => ⟨f, i⟩⟩
  cases x <;> exact h'

end RobustTables.Sound
