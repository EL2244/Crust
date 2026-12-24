import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseGrows
/-! # Flags at a party of B: the trace during the move -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t₀ t t' : Shadow (.pairs slots) Γ} {O O' : Hd slots Γ → Prop}
/-- The calls whose witnesses read the trace alone. -/
inductive Soft : Op slots Γ → Prop
  | pub z : Soft (.pub z) | get h : Soft (.get h) | look b : Soft (.look b) | test e : Soft (.test e) | check p : Soft (.check p)
  | seat pid S : Soft (.mark (.seat pid S)) | home d pid S : Soft (.mark (.home d pid S)) | side d b : Soft (.mark (.side d b))
  | bit d k b : Soft (.mark (.bit d k b)) | link ch d k : Soft (.mark (.link ch d k)) | step d e k : Soft (.mark (.step d e k))
  | frees pid j c : Soft (.mark (.frees pid j c)) | make pid S d e : Soft (.make (.ch pid S d e))
theorem Soft.witness {x} (l : Soft x) (w : Witness a s rest g v ℓ σ t x) (i : ℓ ⊆ ℓ') : Witness a s rest g v ℓ' σ' t' x := by
  cases l with
  | seat pid S => exact Pooled.mono w i
  | home d pid S => exact let ⟨d₁, r, l, h₁, h₂, h⟩ := w; ⟨d₁, r, l, h₁, h₂, h.imp (fun h => ⟨h.1, h.2.mono i⟩) fun ⟨c, h⟩ => ⟨c, h.mono i⟩⟩
  | side d b => exact let ⟨d₁, r, l, c, h, e⟩ := w; ⟨d₁, r, l, c, h.mono i, e⟩
  | bit d k b => exact let ⟨d₁, r, l, c, y, h, e⟩ := w; ⟨d₁, r, l, c, y, h.mono i, e⟩
  | link ch d k => exact let ⟨d₁, r, l, c, h, e, k⟩ := w; ⟨d₁, r, l, c, h.mono i, e, k.mono i⟩
  | step d e k => exact let ⟨d₁, r, l, c, h, e⟩ := w; ⟨d₁, r, l, c, h.mono i, e⟩
  | _ => trivial
variable (a s rest g v ℓ₀ σ t₀ O) in
/-- The trace has grown by soft calls with their witnesses and by single reads that meet O, and the shadow by answers. -/
structure Trail (ℓ : Trace slots Γ) (t : Shadow (.pairs slots) Γ) : Prop where
  (sub : ℓ₀ ⊆ ℓ) (clean : Clean ℓ g v) (table : Tabled g ℓ t) (sent : t.sent = t₀.sent) (opens : t.opens = t₀.opens) (ready : t.ready = t₀.ready)
  (tosses : t.tosses = t₀.tosses) (new : ∀ x ∈ ℓ, x ∈ ℓ₀ ∨ Soft x ∧ Witness a s rest g v ℓ σ t₀ x ∨ ∃ h, x = .once h ∧ O h)
abbrev Firm (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) : Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop :=
  Tri (answers a.2 s g v) (Lawful · g) (Clean · g v)
namespace Trail
theorem start (c : Clean ℓ g v) (h : Tabled g ℓ t) : Trail a s rest g v ℓ σ t O ℓ t := ⟨List.Subset.refl _, c, h, rfl, rfl, rfl, rfl, fun _ => .inl⟩
variable (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t)
include h
theorem weaken (i : ∀ k, O k → O' k) : Trail a s rest g v ℓ₀ σ t₀ O' ℓ t :=
  ⟨h.sub, h.clean, h.table, h.sent, h.opens, h.ready, h.tosses, fun x m => (h.new x m).imp_right (·.imp_right fun ⟨k, e, o⟩ => ⟨k, e, i k o⟩)⟩
theorem old {x} (m : x ∈ ℓ) (i : ℓ ⊆ ℓ') : x ∈ ℓ₀ ∨ Soft x ∧ Witness a s rest g v ℓ' σ t₀ x ∨ ∃ h, x = .once h ∧ O h :=
  (h.new x m).imp_right (·.imp_left fun w => ⟨w.1, w.1.witness w.2 i⟩)
theorem run {p : Pairs.Code slots Γ α} {P} (n : NoDraw p) (o : Only Askable p) (k : ∀ t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' →
    (∀ z ∈ asked g p, .pub z ∈ ℓ') → P (eval g p, t') ℓ') : Firm a s g v (Sym.run p t) ℓ P :=
  safe_run n h.clean (o.asked g) fun c => k _ _ ⟨List.Subset.trans h.sub (List.subset_append_right _ _), c,
    h.table.grow (l := asked g p) (fun _ => rfl) fun z => by simp, h.sent, h.opens, h.ready, h.tosses, fun x m => by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact .inr (.inl ⟨.pub z, trivial⟩)
      · exact h.old m (List.subset_append_right _ _)⟩
    (List.subset_append_right _ _) fun z m => List.mem_append_left _ (List.mem_map_of_mem m)
theorem hash {x : Point slots Γ} {P} (k : ∀ t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → Heard ℓ' x → P (g (onH x), t') ℓ') :
    Firm a s g v (Sym.run (H x) t) ℓ P := h.run (noDraw_H x) (.call trivial) fun t' ℓ' h' i m => k t' ℓ' h' i (m _ (List.mem_singleton_self _))
theorem cons {x} (w : Soft x ∧ Witness a s rest g v ℓ σ t₀ x ∨ ∃ h, x = .once h ∧ O h) (n : ∀ z, x ≠ .pub z) (c : Clean (x :: ℓ) g v) :
    Trail a s rest g v ℓ₀ σ t₀ O (x :: ℓ) t :=
  ⟨List.Subset.trans h.sub (List.subset_cons_self _ _), c, fun z => (h.table z).trans (by simp only [List.mem_cons, (n _).symm, false_or]),
    h.sent, h.opens, h.ready, h.tosses, fun y m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (w.imp_left fun w => ⟨w.1, w.1.witness w.2 (List.subset_cons_self _ _)⟩)
      · exact h.old m (List.subset_cons_self _ _)⟩
theorem op {x P} (l : Soft x) (w : Witness a s rest g v ℓ σ t₀ x) (d : Lawful ℓ g x)
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → x ∈ ℓ' → P (answers a.2 s g v x, t) ℓ') (n : ∀ z, x ≠ .pub z := by nofun) :
    Firm a s g v (Sym.op x t) ℓ P := tri_op.2 ⟨d, fun c => k _ (h.cons (.inl ⟨l, w⟩) n c) (List.subset_cons_self _ _) List.mem_cons_self⟩
theorem get {y P} (p : y.plain) (q : Proper ℓ g y) (w : Shows ℓ y) (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → P (v y, t) ℓ') :
    Firm a s g v (Sym.op (.get y) t) ℓ P := h.op (.get y) trivial ⟨p, q, w⟩ fun ℓ' h' i _ => k ℓ' h' i
theorem check {c : Prop} {P} (q : c) (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → P ((), t) ℓ') : Firm a s g v (Sym.check c t) ℓ P :=
  h.op (.check c) trivial ⟨q, trivial⟩ fun ℓ' h' i _ => k ℓ' h' i
/-- A single read. -/
theorem once {y P} (p : y.single) (q : Proper ℓ g y) (old : .once y ∉ ℓ₀) (new : ¬ O y) (i : ∀ k, O k → O' k) (o : O' y)
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O' ℓ' t → ℓ ⊆ ℓ' → P (v y, t) ℓ') : Firm a s g v (Sym.op (.once y) t) ℓ P :=
  tri_op.2 ⟨⟨⟨p, fun m => by
      rcases h.new _ m with m | ⟨⟨⟩, -⟩ | ⟨_, e, m⟩
      exacts [old m, by cases e; exact new m]⟩, q⟩,
    fun c => k _ ((h.weaken i).cons (.inr ⟨y, rfl, o⟩) nofun c) (List.subset_cons_self _ _)⟩
theorem witness {e} (l : Soft (.mark e)) (m : Has ℓ e) (old : Has ℓ₀ e → Witness a s rest g v ℓ₀ σ t₀ (.mark e)) : Witness a s rest g v ℓ σ t₀ (.mark e) := by
  rcases h.new _ m with m | m | ⟨_, ⟨⟩, -⟩
  exacts [l.witness (old m) h.sub, m.2]
variable (I : Inv a s rest g v ℓ₀ σ t₀)
include I
theorem seat {pid S P} (w : Pooled g ℓ pid S) (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.seat pid S) → P ((), t) ℓ') :
    Firm a s g v (mark (.seat pid S) t) ℓ P :=
  h.op (.seat ..) w ⟨⟨w.1, fun _ m => Pooled.unique h.clean (h.witness (.seat ..) m (I.pools.seat _ _)) w⟩, trivial⟩ k
variable {d d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} (c : Coined a s rest g ℓ d d₁ r l coin)
include c
theorem home {P} (m : Has ℓ (.seat r.pid r.S)) (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.home d r.pid r.S) → P ((), t) ℓ') :
    Firm a s g v (mark (.home d r.pid r.S) t) ℓ P := by
  refine h.op (.home ..) ⟨d₁, r, l, rfl, rfl, .inr ⟨coin, c⟩⟩ ⟨⟨m, fun pid' S' m' => ?_⟩, trivial⟩ k
  obtain ⟨_, r', _, rfl, rfl, w'⟩ := h.witness (.home ..) m' (I.lists.home _ _ _)
  rw [home_unique h.clean w' (.inr ⟨coin, c⟩)]; exact ⟨rfl, rfl⟩
theorem side {b P} (e : b = decide (coin (hidden Γ + 1) = pieceA g d₁ r))
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.side d b) → P ((), t) ℓ') : Firm a s g v (mark (.side d b) t) ℓ P := by
  refine h.op (.side ..) ⟨d₁, r, l, coin, c, e⟩ ⟨fun m' => ?_, trivial⟩ k
  obtain ⟨_, r', _, _, w', e'⟩ := h.witness (.side ..) m' (I.chains.side _ _)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique h.clean w'
  exact (Bool.not_eq_self b).1 (e'.trans e.symm)
variable {n : ℕ} {y : Attempt × Pick} (p : pickAt a s rest g d₁ r l coin n = some y)
include p
theorem bit {b P} (e : b = flagA a rest g r y)
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.bit d n (flagA a rest g r y)) → P ((), t) ℓ') : Firm a s g v (mark (.bit d n b) t) ℓ P := by
  rw [e]
  refine h.op (.bit ..) ⟨d₁, r, l, coin, y, c, p, rfl⟩ ⟨fun m' => ?_, trivial⟩ k
  obtain ⟨_, r', _, _, y', w', p', e'⟩ := h.witness (.bit ..) m' (I.chains.bit _ _ _)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique h.clean w'
  cases p.symm.trans p'
  exact (Bool.not_eq_self _).1 e'
theorem link {ch P} (w : Links g ℓ d (picked a s rest g d₁ r l coin 0 n) ch)
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.link ch d n) → P ((), t) ℓ') : Firm a s g v (mark (.link ch d n) t) ℓ P := by
  have q : (pickAt a s rest g d₁ r l coin n).isSome := by rw [p]; rfl
  refine h.op (.link ..) ⟨d₁, r, l, coin, c, q, w⟩ ⟨fun d' n' m' => ?_, trivial⟩ k
  obtain ⟨_, r', _, _, c', q', w'⟩ := h.witness (.link ..) m' (I.chains.link _ _ _)
  obtain ⟨rfl, e⟩ := w'.unique h.clean w
  obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique h.clean c'
  exact ⟨rfl, picked_inj (Nat.zero_le _) (Nat.zero_le _) q' q e⟩
theorem step {e P} (w : At a s rest g d₁ r l coin e n)
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.step d e n) → P ((), t) ℓ') : Firm a s g v (mark (.step d e n) t) ℓ P := by
  have q : (pickAt a s rest g d₁ r l coin n).isSome := by rw [p]; rfl
  refine h.op (.step ..) ⟨d₁, r, l, coin, c, q, w⟩ ⟨fun n' m' => ?_, trivial⟩ k
  obtain ⟨_, r', _, _, c', q', w'⟩ := h.witness (.step ..) m' (I.chains.step _ _ _)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique h.clean c'
  exact w'.unique w q' q
end Trail
namespace Trail
variable (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) {pid : Hash} {S : Seats slots Γ}
include h
/-- A value under the link key of a party of B is a public call. -/
theorem via {p x u P} (z : Seated (.pairs slots) S) (e : groupOf p = hidden Γ) (k : ∀ y t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → P (y, t') ℓ') :
    Firm a s g v (Sym.via pid S p x u t) ℓ P := by
  rw [Sym.via, if_pos e]
  exact h.run (noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_read _ _) (.bind (only_taken (askable_taken z e)) fun _ => wide_askable.read ..)
    fun t' ℓ' h' i _ => k _ t' ℓ' h' i
theorem pairOf {u P} (m : Has ℓ (.home u.digest pid S)) (w : ∀ b, Shows ℓ (.under pid S (inA Γ b) 0 u))
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → P ((v (.under pid S (inA Γ 0) 0 u), v (.under pid S (inA Γ 1) 0 u)), t) ℓ') :
    Firm a s g v (Sym.pairOf pid S u t) ℓ P :=
  tri_codeBind.2 <| h.get trivial ⟨group_inA_ne 0, m, .inl rfl⟩ (w 0) fun _ h₁ i₁ => tri_codeBind.2 <|
    h₁.get trivial ⟨group_inA_ne 1, i₁ m, .inl rfl⟩ ((w 1).mono i₁) fun _ h₂ i₂ => k _ h₂ (List.Subset.trans i₁ i₂)
theorem pieceOf {d₁ P} (m : Has ℓ (.home d₁ pid S)) (o : Has ℓ (.opened d₁))
    (k : ∀ ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → P (piece v pid S d₁, t) ℓ') : Firm a s g v (Sym.pieceOf pid S d₁ t) ℓ P :=
  have q := h.clean.sound.seat_of_home m
  tri_codeBind.2 <| h.get trivial q (.inr o) fun _ h₁ i₁ => tri_codeBind.2 <| h₁.get trivial (i₁ q) (.inr (i₁ o)) fun _ h₂ i₂ =>
    tri_codeBind.2 <| h₂.pairOf (u := .across d₁) (i₂ (i₁ m)) (fun _ => .inr (.inr (.inr (i₂ (i₁ o))))) fun _ h₃ i₃ => k _ h₃ fun _ m => i₃ (i₂ (i₁ m))
/-- The end of a move of one keeper. -/
theorem good {σ₀ σ₀' i k'} (G : Good a s g v σ₀ (σ, t₀) ℓ₀) (c : Clean ℓ₀ g v) (key : σ.key = some rest)
    (acts : Acts (Deed a s rest g v ℓ { σ with keepers := update σ.keepers i k' } t i) (σ.keepers i) k')
    (once : ∀ y, O y → Witness a s rest g v ℓ { σ with keepers := update σ.keepers i k' } t (.once y))
    (read : σ₀' = { σ₀ with keepers := update σ₀.keepers i (k'.map (After.read v)) }) : Good a s g v σ₀' ({ σ with keepers := update σ.keepers i k' }, t) ℓ := by
  refine G.frame key c.sound h.clean (.keeper h.sub acts (fun x m => (h.new x m).imp_right fun w => ?_) h.sent h.opens h.ready h.tosses) ?_ h.table rfl rfl
  · rcases w with w | ⟨y, rfl, o⟩
    exacts [w.1.witness w.2 (List.Subset.refl _), once y o]
  · rw [read, G.read]; simp only [State.read]; congr 1; funext j
    by_cases m : j = i
    · subst m; simp only [update_self]
    · simp only [update_of_ne m]
end Trail

/-! ## The places with a pick, in order -/
/-- The list holds the places with a pick from n on and before N. -/
inductive Covers (pick : ℕ → Option (Attempt × Pick)) : ℕ → List Place → ℕ → Prop
  | nil {n N} : n ≤ N → (∀ j, n ≤ j → j < N → pick j = none) → Covers pick n [] N
  | cons {n y l N} : n ≤ y.1 → (∀ j, n ≤ j → j < y.1 → pick j = none) → pick y.1 = some y.2 → Covers pick (y.1 + 1) l N → Covers pick n (y :: l) N
namespace Covers
variable {pick : ℕ → Option (Attempt × Pick)} {n N : ℕ} {l : List Place}
theorem le (h : Covers pick n l N) : n ≤ N := by
  induction h with
  | nil h _ => exact h
  | cons h _ _ _ ih => omega
theorem mem (h : Covers pick n l N) : ∀ y ∈ l, n ≤ y.1 ∧ y.1 < N ∧ pick y.1 = some y.2 := by
  induction h with
  | nil => nofun
  | cons h _ p c ih =>
    intro z m
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨h, c.le, p⟩, ⟨by have := (ih z m).1; omega, (ih z m).2⟩]
theorem back (h : Covers pick (n + 1) l N) (e : pick n = none) : Covers pick n l N := by
  have key {M} (z : ∀ j, n + 1 ≤ j → j < M → pick j = none) : ∀ j, n ≤ j → j < M → pick j = none := fun j b b' => by
    rcases b.eq_or_lt with rfl | b; exacts [e, z j b b']
  cases h with
  | nil b z => exact .nil (by omega) (key z)
  | cons b z p c => exact .cons (by omega) (key z) p c
theorem range (pick : ℕ → Option (Attempt × Pick)) (n m : ℕ) : Covers pick n ((List.range' n m).filterMap fun k => (pick k).map (k, ·)) (n + m) := by
  induction m generalizing n with
  | zero => exact .nil le_rfl fun j b b' => by omega
  | succ m ih =>
    rw [List.range'_succ, List.filterMap_cons, show n + (m + 1) = n + 1 + m by omega]
    cases e : pick n with
    | none => exact (ih (n + 1)).back e
    | some y => exact .cons (y := (n, y)) le_rfl (fun j b b' => by omega) e (ih (n + 1))
/-- The places before L come first. -/
theorem split (h : Covers pick n l N) (c : Prop) [Decidable c] (L : ℕ) : let l' := l.filter fun y => c ∧ y.1 < L
    l = l' ++ l.drop l'.length ∧ (∀ y ∈ l.drop l'.length, ¬ (c ∧ y.1 < L)) ∧ ∃ M, Covers pick n l' M ∧ Covers pick M (l.drop l'.length) N := by
  induction h with
  | nil b z => exact ⟨rfl, nofun, _, .nil le_rfl fun j b b' => by omega, .nil b z⟩
  | @cons n y l N b z p k ih =>
    by_cases e : c ∧ y.1 < L
    · simp only [List.filter_cons, e, decide_true, if_true, List.length_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq, true_and] at ih ⊢
      obtain ⟨h₁, h₂, M, h₃, h₄⟩ := ih
      exact ⟨h₁, h₂, M, .cons b z p h₃, h₄⟩
    · have all : ∀ x ∈ y :: l, ¬ (c ∧ x.1 < L) := fun x m q => by
        rcases List.mem_cons.1 m with rfl | m
        exacts [e q, e ⟨q.1, by have := (k.mem x m).1; omega⟩]
      have f : (y :: l).filter (fun y => c ∧ y.1 < L) = [] := List.filter_eq_nil_iff.2 fun x m => by simpa using all x m
      simp only [f, List.length_nil, List.drop_zero, List.nil_append, true_and]
      exact ⟨all, n, .nil le_rfl fun j b b' => by omega, .cons b z p k⟩
end Covers
theorem Chained.skip {d₁ r l lv n k c node sym gone} (h : Chained a s rest g v ℓ d₁ r l lv n c node sym gone) (i : n ≤ k)
    (z : ∀ j, n ≤ j → j < k → pickAt a s rest g d₁ r l c.coin j = none) : Chained a s rest g v ℓ d₁ r l lv k c node sym gone := by
  refine ⟨h.piece, fun e => ?_, fun e m => ⟨(h.shut e m).1, (h.shut e m).2.1.skip i z, fun q => ((h.shut e m).2.2 q).trans i⟩,
    fun j y m => ⟨(h.kept j y m).1.trans_le i, (h.kept j y m).2⟩, fun j y m => ⟨(h.gone j y m).1.trans_le i, (h.gone j y m).2⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.open e
  refine ⟨h₁, by rwa [picked_skip (Nat.zero_le _) i z], fun j b ⟨y, p, q⟩ => ?_⟩
  rcases Nat.lt_or_ge j n with b' | b'
  · exact h₃ j b' ⟨y, p, q⟩
  · rw [← h₁, z j b' b] at p; cases p
end Ogive.Pairs.Sym
