import Common.Threshold.Statement.Votes
import Common.Threshold.Proof.Control
import Common.Threshold.Proof.Serve
/-! # Tools for goals that read a moment of the log

Results at fixed oracles, the first moment of a property, and how one more event changes what the log shows. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (g : (x : Q) → R x)

/-! ## Programs at fixed oracles -/
/-- Each possible result of the program is true. -/
def Sure (p : Prog Q R Prop) : Prop := ∀ b ∈ (fixed g p).support, b
theorem sure_iff {p : Prog Q R Prop} (h : NoDraw p) {b : Prop} (hb : b ∈ (fixed g p).support) : b ↔ Sure g p := by
  obtain ⟨a, ha⟩ := fixed_noDraw g p h
  unfold Sure; rw [ha] at hb ⊢
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hb ⊢
  subst hb
  exact ⟨fun hb c hc => hc ▸ hb, fun h => h _ rfl⟩
theorem fixed_false_of_support {p : Prog Q R Prop} (h : ∀ a ∈ (fixed g p).support, ¬ a) : fixed g p True = 0 := by
  by_contra hn
  exact h True ((PMF.mem_support_iff _ _).2 hn) trivial
theorem serve_keeps {Q' σ α : Type} {R' : Q' → Type} (H : (x : Q') → σ → Prog Q R (R' x × σ)) (I : σ → Prop)
    (hH : ∀ x s, I s → ∀ r ∈ (fixed g (H x s)).support, I r.2) (p : Prog Q' R' α) (s : σ) (hs : I s) :
    ∀ r ∈ (fixed g (p.serve H s)).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; simp [Prog.serve] at hr; subst hr; exact hs
  | draw p k ih =>
    intro r hr
    rw [Prog.serve, fixed_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b s hs r hb
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, fixed_bind', PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hb⟩ := hr; exact ih y.1 y.2 (hH x s hs y hy) r hb
theorem support_mapM_loop {α β : Type} (f : α → Prog Q R β) (l : List α) (acc out : List β)
    (h : out ∈ (fixed g (List.mapM.loop f l acc)).support) :
    ∃ ys, out = acc.reverse ++ ys ∧ List.Forall₂ (fun x y => y ∈ (fixed g (f x)).support) l ys := by
  induction l generalizing acc with
  | nil => simp [List.mapM.loop] at h; exact ⟨[], by simp [h], .nil⟩
  | cons x l ih =>
    rw [List.mapM.loop, mem_support_fixed_bind] at h
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨ys, rfl, hf⟩ := ih _ h
    exact ⟨y :: ys, by simp, .cons hy hf⟩
theorem support_mapM {α β : Type} (f : α → Prog Q R β) (l : List α) (out : List β)
    (h : out ∈ (fixed g (l.mapM f)).support) : List.Forall₂ (fun x y => y ∈ (fixed g (f x)).support) l out := by
  obtain ⟨ys, rfl, hf⟩ := support_mapM_loop g f l [] out h
  simpa using hf
theorem forall₂_left {α β : Type} {P : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ P l m) {x : α} (hx : x ∈ l) :
    ∃ y ∈ m, P x y := by
  induction h with
  | nil => simp at hx
  | cons p _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, p⟩
    · obtain ⟨y, hy, q⟩ := ih hx; exact ⟨y, List.mem_cons_of_mem _ hy, q⟩
theorem forall₂_right {α β : Type} {P : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ P l m) {y : β} (hy : y ∈ m) :
    ∃ x ∈ l, P x y := by
  induction h with
  | nil => simp at hy
  | cons p _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, p⟩
    · obtain ⟨x, hx, q⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, q⟩

section Logs
variable {τ : Types} {S : Scheme τ Q R}
theorem signed_sure (w : Log S) (p : Session τ) (r : Request τ) (s : τ.Sig) (hs : .signature s ∈ w.notes p.i p.run)
    (hv : Sure g (S.verify w.pub r.share.key r.msg s)) : Sure g (w.signed p r) := by
  intro b hb
  rw [Log.signed, mem_support_fixed_bind] at hb
  obtain ⟨ok, hok, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨v, hv', hm⟩ := forall₂_left (support_mapM g _ _ _ hok) hs
  rw [hb]; exact ⟨v, hv', hv v hm⟩
theorem signed_never (w : Log S) (p : Session τ) (r : Request τ) (hs : ∀ s, .signature s ∉ w.notes p.i p.run) :
    ∀ b ∈ (fixed g (w.signed p r)).support, ¬ b := by
  intro b hb
  rw [Log.signed, mem_support_fixed_bind] at hb
  obtain ⟨ok, hok, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]; rintro ⟨v, hv, ht⟩
  obtain ⟨x, hx, hm⟩ := forall₂_right (support_mapM g _ _ _ hok) hv
  cases x with
  | signature s => exact hs s hx
  | _ => simp at hm; exact hm ht

theorem first_cons (pub : τ.Pub) (e : Event S) (l : List (Event S)) (P : Log S → Prop) :
    (Log.mk pub (e :: l)).first P = ((Log.mk pub l).first P).or (if P ⟨pub, e :: l⟩ then some ⟨pub, e :: l⟩ else none) := by
  simp only [Log.first, Log.moments, List.tails_cons, List.reverse_cons, List.map_append, List.find?_append, List.map_cons,
    List.map_nil, List.find?_cons, List.find?_nil]
  by_cases h : P ⟨pub, e :: l⟩ <;> simp [h]
theorem first_nil (pub : τ.Pub) (P : Log S → Prop) :
    (Log.mk pub ([] : List (Event S))).first P = if P ⟨pub, []⟩ then some ⟨pub, []⟩ else none := by
  by_cases h : P ⟨pub, []⟩ <;> simp [Log.first, Log.moments, h]
theorem first_none (pub : τ.Pub) (l : List (Event S)) (P : Log S → Prop) :
    (Log.mk pub l).first P = none ↔ ∀ u, u <:+ l → ¬ P ⟨pub, u⟩ := by
  induction l with
  | nil => rw [first_nil]; simp
  | cons e l ih =>
    rw [first_cons, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨a, b⟩ u hu
      rcases List.suffix_cons_iff.1 hu with rfl | hu
      · intro h; simp [h] at b
      · exact a u hu
    · intro h
      exact ⟨fun u hu => h u (hu.trans (List.suffix_cons _ _)), by simp [h _ List.suffix_rfl]⟩
/-- The first moment of a property is an earlier log that has it, and no log before it has it. -/
theorem first_some (pub : τ.Pub) (l : List (Event S)) (P : Log S → Prop) (v : Log S) (h : (Log.mk pub l).first P = some v) :
    ∃ u, v = ⟨pub, u⟩ ∧ u <:+ l ∧ P v ∧ ∀ e u', u = e :: u' → ¬ P ⟨pub, u'⟩ := by
  induction l with
  | nil =>
    rw [first_nil] at h
    split_ifs at h with hp
    cases h; exact ⟨[], rfl, List.suffix_rfl, hp, by simp⟩
  | cons e l ih =>
    rw [first_cons] at h
    cases hf : (Log.mk pub l).first P with
    | some v' =>
      rw [hf] at h; cases h
      obtain ⟨u, a, b, c⟩ := ih hf
      exact ⟨u, a, b.trans (List.suffix_cons _ _), c⟩
    | none =>
      rw [hf] at h
      simp only [Option.none_or] at h
      split_ifs at h with hp
      cases h
      refine ⟨e :: l, rfl, List.suffix_rfl, hp, fun e' u' hu => ?_⟩
      cases hu; exact (first_none pub _ P).1 hf _ List.suffix_rfl
theorem first_last (pub : τ.Pub) (e : Event S) (l : List (Event S)) (P : Log S → Prop) (h : P ⟨pub, e :: l⟩)
    (hn : ∀ u, u <:+ l → ¬ P ⟨pub, u⟩) : (Log.mk pub (e :: l)).first P = some ⟨pub, e :: l⟩ := by
  rw [first_cons, (first_none pub l P).2 hn]; simp [h]

variable (pub : τ.Pub) (l : List (Event S)) (W : Wire S)
theorem notes_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) (run : ℕ) : (Log.mk pub (.step j k x o n :: l)).notes i run =
    (if j = i ∧ k = run then n else []) ++ (Log.mk pub l).notes i run := by simp [Log.notes]
theorem notes_corrupt (j i : τ.Id) (run : ℕ) : (Log.mk pub (.corrupt j :: l)).notes i run = (Log.mk pub l).notes i run := by
  simp [Log.notes]
theorem got_inl (j : τ.Id) (k : ℕ) t o n (i : τ.Id) (run : ℕ) :
    (Log.mk pub (.step j k (.inl t) o n :: l)).got i run = (Log.mk pub l).got i run := by simp [Log.got]
theorem got_inr (j : τ.Id) (k : ℕ) y o n (i : τ.Id) (run : ℕ) : (Log.mk pub (.step j k (.inr y) o n :: l)).got i run =
    (if j = i ∧ k = run then [y] else []) ++ (Log.mk pub l).got i run := by
  by_cases h : j = i ∧ k = run <;> simp [Log.got, h]
theorem got_corrupt (j i : τ.Id) (run : ℕ) : (Log.mk pub (.corrupt j :: l)).got i run = (Log.mk pub l).got i run := by
  simp [Log.got]
theorem sent_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) (run : ℕ) : W.sent (Log.mk pub (.step j k x o n :: l)) i run =
    ((W.route j k o).filter fun m => m.1 = i ∧ m.2.1 = run ∧ m.2.2 ≠ W.tick).map (·.2.2) ++ W.sent (Log.mk pub l) i run := by
  simp [Wire.sent]
theorem sent_corrupt (j i : τ.Id) (run : ℕ) : W.sent (Log.mk pub (.corrupt j :: l)) i run = W.sent (Log.mk pub l) i run := by
  simp [Wire.sent]
theorem started_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) (run : ℕ) (t : Command τ) :
    (Log.mk pub (.step j k x o n :: l)).Started i run t ↔ (j = i ∧ k = run ∧ x = .inl t) ∨ (Log.mk pub l).Started i run t := by
  simp only [Log.Started, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨o', n', ⟨rfl, rfl, rfl, -⟩ | h⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨o', n', h⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨o', n', h⟩)
    · exact ⟨o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨o', n', .inr h⟩
theorem started_corrupt (j i : τ.Id) (run : ℕ) (t : Command τ) :
    (Log.mk pub (.corrupt j :: l)).Started i run t ↔ (Log.mk pub l).Started i run t := by simp [Log.Started]
theorem corrupt_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) :
    (Log.mk pub (.step j k x o n :: l)).Corrupt i ↔ (Log.mk pub l).Corrupt i := by simp [Log.Corrupt]
theorem started_suffix {u : List (Event S)} (hu : u <:+ l) {i : τ.Id} {run : ℕ} {t : Command τ}
    (h : (Log.mk pub u).Started i run t) : (Log.mk pub l).Started i run t := by
  obtain ⟨o, n, h⟩ := h; exact ⟨o, n, hu.subset h⟩
theorem ticks_suffix {u : List (Event S)} (hu : u <:+ l) (i : τ.Id) (run : ℕ) :
    W.ticks (Log.mk pub u) i run ≤ W.ticks (Log.mk pub l) i run :=
  List.Sublist.count_le _ (hu.sublist.filterMap _)
end Logs
end Common.Threshold.Witness
