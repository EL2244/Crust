import KeyMoves.Bytes.Proof.SetupKit

/-! # Parts that a place takes -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {k : ℕ → T.V} {s : State (On T)} {tr : List (State (On T))} {p n g : ℕ}
  {r r' : Run (On T)} {K : Com (On T)} {kind : Kind} {b : Book F} {w w' : Wrap (On T)}

/-- A part with a valid tag from an honest line lies under the stream that the taker reads, and it was sent if anything was sent under this stream. -/
theorem heard_part (t : Trace X.G.D C k (s :: tr)) (e : (s.place p).runs n = some r) {I} (inv : r.invite = .setup K kind I) (h2 : 2 ≤ r.step)
    (h : (X.G.host K g).isSome) (a : r.Hears X.G.D s 2 ⟨false, g⟩ (.part w)) :
    w.stream = r.stream X.G.D g g r.me.index ∧ (∀ x ∈ w.keys, ∀ a, x = .own a → a = 0) ∧ ∀ w' ∈ s.logs.wraps, w'.stream = w.stream → w ∈ s.logs.wraps := by
  obtain ⟨q, m, r₀, was, me, rid, -, ⟨-, h3, K₀, kind₀, I₀, inv₀, old, d⟩ | ⟨_, _, -, d⟩, key⟩ := t.hears X.G.H_inj e h2 (by rw [Run.Good, inv]; exact host_good h) a
  swap; · omega
  obtain rfl : w = r₀.partFor X.G.D (X.G.D.forest K₀ kind₀ r₀.sets.1) r.me.index := Entry.part.inj d
  refine ⟨?_, fun x m a e => ?_, fun w' m' c => ?_⟩
  · have : (⟨false, r.me.index⟩ : Role) = r.me := by rw [← old]
    simp only [Run.partFor, Run.stream, Run.kappa, this, key, rid, me, min_comm, max_comm]
  · obtain ⟨W, -, rfl⟩ := List.mem_map.1 m
    rcases nodeKey_form (D := X.G.D) r₀ _ _ W with d | ⟨_, d | d⟩ <;> cases d.symm.trans e; rfl
  rcases wrap_stream t m' with ⟨q', m'', r₁, K₁, kind₁, I₁, x, a₁, b₁, c₁, rfl⟩ | ⟨_, _, _, _, _, a₁, -⟩
  · have c' := c
    simp only [Run.partFor, Run.stream, Scene.D_H, Key.prf.injEq, X.G.H_inj.eq_iff, Word.send.injEq] at c'
    have me : r₁.me = r₀.me := by
      have := (t.fine a₁).setup_old c₁; have := (t.fine was).setup_old inv₀
      have := c'.2.2.1
      cases h : r₁.me; cases h' : r₀.me; simp_all
    obtain ⟨rfl, rfl⟩ := (t.same_rid X.G.H_inj a₁ was (by omega) (by omega) c'.2.1).2.2.2 me
    have gr := t.grows a₁ was (by omega)
    cases c₁.symm.trans (gr.invite.symm.trans inv₀)
    rwa [gr.sets (by omega), Run.partFor_congr gr.me gr.out (gr.one (by omega)).2.1 (gr.two (by omega)).2 (gr.two (by omega)).1, ← c'.2.2.2]
  · simp [a₁, Run.partFor, Run.stream, X.G.H_inj.eq_iff] at c
theorem wrap_covers {G : Scene F} (h : (b.wrap G w).stream ≠ junk w.stream) : b.Covers G w (b.wrap G w) := by
  unfold Book.wrap at h ⊢
  split
  · exact Exists.choose_spec ‹_›
  · exact (h (by rw [dif_neg ‹_›])).elim
theorem wrap_length {G : Scene F} : (b.wrap G w).keys.length = w.keys.length := by
  unfold Book.wrap
  split
  · exact (Exists.choose_spec ‹∃ w', b.Covers G w w'›).2.2.1.symm
  · rfl
theorem covered_has (f : X.Fine b) (c : b.Covers X.G w w') {j x} (e : w'.keys[j]? = some x) : b.Has (.cover w'.stream j x) := by
  have lt : j < w.keys.length := c.2.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨_, -, a⟩ := c.2.2.2 j _ _ (List.getElem?_eq_getElem lt) e
  exact f.find_has a
theorem covered_key (f : X.Fine b) (c : b.Covers X.G w w') (z : 0 ∈ X.miss) {x} (m : x ∈ w'.keys) (o : ∀ a, x = .own a → a = 0) : X.Key b (.own (X.bits x)) x := by
  obtain ⟨j, e⟩ := List.getElem?_of_mem m
  obtain ⟨-, -, -, -, a | ⟨_, rfl⟩, h⟩ := f.shape _ (covered_has f c e)
  · rw [Fine.bits_made a]; exact key_of (h a) f.toFit
  · cases o _ rfl; exact stays_zero z
/-- The tag key toward a line with no honest owner is known. -/
theorem tagKey_known {K₀ : Com (On T)} (f : r.Fine X.G.D p n) {l a} (side : r.invite.side l.new = X.G.com K₀) (o : r.out l = some a)
    (h : X.G.host (X.G.com K₀) l.index = none) : s.Knows X.G.D a.tagKey := by
  obtain ⟨-, -, -, ⟨x, hx, -⟩, ⟨c, hc⟩, e⟩ := f.out l a o
  have ok := X.G.com_ok.1 (side ▸ (f.sides l.new).1)
  rw [show a.tagKey = _ from congrArg Prod.snd e, hc, side]
  rw [side, Scene.com_line] at hx
  obtain ⟨x₀, h₀, -⟩ := Option.map_eq_some_iff.1 hx
  simp [State.Knows, knows, KeyMoves.halves, h₀, X.G.unowned ok (X.G.host_none.1 h) h₀]
theorem givers_eq (fl : X.Fields b r r') (f : X.Fine b) : givers X.G.D r' = givers F.design r := by
  have := fl.invite b le_rfl f
  unfold givers
  rw [← this, fl.sets, fl.me]
  cases r.invite <;> simp [Book.invite]
theorem givers_setup {D : Design (On T)} (h : g ∈ givers D r) : ∃ K kind I, r.invite = .setup K kind I ∧ g ∈ r.sets.1 := by
  unfold givers at h
  split at h
  · exact ⟨_, _, _, ‹_›, mem_rising.1 (List.mem_filter.1 h).1⟩
  · cases h
theorem two_le (f : r.Fine X.G.D p n) (h : g ∈ r.sets.1) : 2 ≤ r.step := by
  by_contra c
  simp [Run.sets, f.early (by omega)] at h

theorem says_mapR {A α : Type} {e : Desk F} {l : List A} {f : A → Tr F α} {R : A → α → Book F → Prop} (up : ∀ x a, Up (R x a))
    (h : ∀ e', e.book ≤ e'.book → ∀ x ∈ l, X.Says C i b s e' (f x) fun a e'' => R x a e''.book) :
    X.Says C i b s e (l.mapM f) fun a e' => List.Forall₂ (R · · e'.book) l a := by
  induction l generalizing e with
  | nil => exact .pure fun _ _ => .nil
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (h e le_rfl x (by simp)).bind fun a e₁ l₁ q => ?_
    exact (ih fun e' l' y m => h e' (l₁.trans l') y (by simp [m])).bind fun a' e₂ l₂ q' => .pure fun e₃ l₃ =>
      .cons (up _ _ _ _ (l₂.trans l₃) q) (q'.imp fun _ _ c => up _ _ _ _ l₃ c)
theorem lookup_rel' {α : Type} {l : List ℕ} {a : List (ℕ × α)} {R : ℕ → α → Prop} (h : List.Forall₂ (fun x z => z.1 = x ∧ R x z.2) l a) (d : α) :
    if g ∈ l then R g ((a.lookup g).getD d) else (a.lookup g).getD d = d := by
  induction h with
  | nil => simp
  | @cons x z l a c _ ih =>
    obtain ⟨x', z⟩ := z
    obtain ⟨rfl, c⟩ : x = x' ∧ R x z := ⟨c.1.symm, c.2⟩
    by_cases e : g = x
    · subst e; simpa using c
    · simpa [List.lookup_cons, e, beq_false_of_ne e] using ih
theorem lookup_keys {A : Type} [DecidableEq A] {R : Key (On T) → Key (On T) → Prop} {l l' : List (A × Key (On T))} (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ R y.2 y'.2) l l')
    {d d'} (z : R d d') (W : A) : R ((l.lookup W).getD d) ((l'.lookup W).getD d') := by
  induction h with
  | nil => exact z
  | @cons x y l l' c _ ih =>
    obtain ⟨a, x⟩ := x; obtain ⟨a', y⟩ := y
    obtain ⟨rfl, c⟩ : a = a' ∧ R x y := c
    by_cases e : W = a
    · subst e; simpa using c
    · simpa [List.lookup_cons, beq_false_of_ne e] using ih
theorem lookup_self {A α : Type} [DecidableEq A] {l : List A} (f : A → α) {a : A} (h : a ∈ l) : (l.map fun x => (x, f x)).lookup a = some (f a) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    by_cases e : a = x
    · subst e; simp
    · simpa [List.lookup_cons, beq_false_of_ne e] using ih ((List.mem_cons.1 h).resolve_left e)
theorem map_rel {A B α : Type} {l : List A} {l' : List B} {f : A → α} {f' : B → α} (h : List.Forall₂ (fun a c => f a = f' c) l l') : l.map f = l'.map f' := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [e, ih]
theorem right_of {A B : Type} {l : List A} {l' : List B} {R : A → B → Prop} (h : List.Forall₂ R l l') {c} (m : c ∈ l') : ∃ a ∈ l, R a c := by
  induction h with
  | nil => cases m
  | cons e _ ih => exact (List.mem_cons.1 m).elim (fun d => ⟨_, by simp, d ▸ e⟩) fun m => let ⟨a, x, y⟩ := ih m; ⟨a, by simp [x], y⟩
theorem ite_split {β : Type} {A P : Prop} {_ : Decidable A} {_ : Decidable P} (B H : Prop) {_ : Decidable B} (e : A → (P ↔ B ∧ H)) {g : Unit → Option β} :
    (if A then (if P then some () else none).bind g else none) = (if B then some () else none).bind fun _ => (if A ∧ H then some () else none).bind g := by
  by_cases a : A
  · by_cases B <;> by_cases H <;> simp [*]
  · simp [a]
theorem tries_of {β : Type} {S : Term T → Prop} {u : Store F} {c : Code F Unit} {o : Option β} {A : Book F → Prop} (h : X.Sim S u c o fun v _ _ => A v.book)
    (none : o = none → ∀ b, A b) : X.Tries S u c A := fun w good => by
  obtain ⟨w', gr, m⟩ := h w good
  revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | z <;> intro m
  exacts [⟨⟨gr, w', ⟨good, w'.fit⟩, m⟩, none rfl _⟩, m.elim, m.elim, ⟨⟨gr, w', ⟨good, w'.fit⟩, m.1⟩, m.2⟩]

end KeyMoves.Bytes.Setups
