import LargeTables.Proof.Engine.Facts.Logged

/-! Marked peeks number at most the names. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' z : Pub G} {τ τ' : Log G} {E : Peek G → Prop}

def Peek.rid : Peek G → Option G.Dg | .send _ p _ => some p.L.rid | _ => none
variable (C) in
/-- A mark falls on messages after round 1 in good states, and once on a name. -/
structure Mark (E : Peek G → Prop) : Prop where
  send : ∀ q, E q → ∃ j p S, q = .send j p S ∧ S.good ∧ p.L.taken ≠ 0
  once : ∀ j p S i p' S', E (.send j p S) → E (.send i p' S') → i ∉ C → p.L.levels = p'.L.levels → S.runs j = some p →
    (∀ q ∈ S.runs i, q.L.taken < p'.L.taken) → (∃ q ∈ S'.runs j, p.L.taken ≤ q.L.taken) → False
theorem mark_open : Mark C (FirstOpen C) :=
  ⟨fun q h => by cases q <;> first | exact h.elim | exact ⟨_, _, _, rfl, h.1, by rw [h.2.1]; omega⟩, fun j p S i p' S' a b _ lv r u ⟨q₀, v, w⟩ => by
    have x := a.2.1; have y := b.2.1
    by_cases e : j = i
    · subst e; have := u p r; omega
    · have := b.2.2.1 j e q₀ v; omega⟩
theorem mark_last : Mark C FirstLast :=
  ⟨fun q h => by cases q <;> first | exact h.elim | exact ⟨_, _, _, rfl, h.1, by rw [h.2.1]; omega⟩, fun j p S i p' S' a b _ lv r u ⟨q₀, v, w⟩ => by
    have x := a.2.1; have y := b.2.1
    by_cases e : j = i
    · subst e; have := u p r; omega
    · have := b.2.2 j e q₀ v; omega⟩
theorem mark_blind : Mark C (LastBlind C) :=
  ⟨fun q h => by cases q <;> first | exact h.elim | exact ⟨_, _, _, rfl, h.1, by rw [h.2.1]; omega⟩, fun j p S i p' S' a b hi lv r u _ => by
    have x := a.2.1; have y := b.2.1
    by_cases e : i = j
    · subst e; have := u p r; omega
    · obtain ⟨q, v, w, -⟩ := a.2.2 i hi e; have := u q v; omega⟩

structure Marked (E : Peek G → Prop) (z : Pub G) (τ : Log G) : Prop where
  run : ∀ e ∈ τ, E e.1 → ∃ j n p a, z.runs j n = some (p, a) ∧ e.1.rid = some p.L.rid
  pair : τ.Pairwise fun e e' => E e.1 → E e'.1 → e.1.rid ≠ e'.1.rid
theorem Marked.goes (h : Marked E s τ) (go : Goes s s') : Marked E s' τ :=
  ⟨fun e he x => let ⟨j, n, _, _, u, v⟩ := h.run e he x; let ⟨p', a', w, le, _⟩ := go.runs _ _ _ _ u; ⟨j, n, p', a', w, le.rid ▸ v⟩, h.pair⟩
theorem Marked.plain (h : Marked E z τ) {e : Entry G} (w : ¬ E e.1) : Marked E z (τ ++ [e]) :=
  ⟨List.forall_mem_append.2 ⟨h.run, by simpa using fun x => absurd x w⟩,
    List.pairwise_append.2 ⟨h.pair, List.pairwise_singleton _ _, fun _ _ _ x _ y => absurd (List.mem_singleton.1 x ▸ y) w⟩⟩
theorem Mark.not (M : Mark C E) {q} (h : q.rid = none) : ¬ E q := fun x => by obtain ⟨_, _, _, rfl, -⟩ := M.send q x; cases h
theorem Step.marked (M : Mark C E) {c r} (k : Step C C' X s τ c r s' τ') (w : Reach C C' X s τ) (h : Marked E s τ) : Marked E s' τ' := by
  have h' := h.goes (k.base w.base).2
  have mv := fun x => k.move w.base (w.clean fun u => x (k.grows.clash u)) x
  have g := k.grows
  cases k with
  | start i x priv y rid o p s₁ hx hs _ ha hp e =>
    exact h'.plain fun x => by obtain ⟨_, _, _, v, -, u⟩ := M.send _ x; cases v; exact u (by rw [hp]; rfl)
  | failed | stopped => exact h'.plain (M.not rfl)
  | later => exact (h'.plain (M.not rfl)).plain (M.not rfl)
  | first => exact ((h'.plain (M.not rfl)).plain (M.not rfl)).plain (M.not rfl)
  | sent i n e p b L s₁ o s₂ hp d _ kk ne e' =>
    subst e'; obtain ⟨pr, rd, -, -, tk⟩ := kk.next; rw [kk.frame] at h' mv g ⊢
    have h'' := h'.plain (e := ⟨.test i p (s.snap p) e, b⟩) (M.not rfl)
    refine ⟨List.forall_mem_append.2 ⟨h''.run, fun _ x _ => List.mem_singleton.1 x ▸ ⟨i, n, p.next L, .live, put_self .., rfl⟩⟩,
      List.pairwise_append.2 ⟨h''.pair, List.pairwise_singleton _ _, fun e₀ he _ x u v => ?_⟩⟩
    obtain rfl := List.mem_singleton.1 x
    obtain ⟨_, _, _, t, gd, -⟩ := M.send _ v
    cases t
    have m := mv gd.1
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, q, S, t, -⟩ := M.send _ u
      have o := ((w.lined fun u => gd.1 (g.clash u)).1.who _ he)
      obtain ⟨a₁, a₂, -⟩ := o j q S (by rw [t]; rfl)
      rw [t] at u ⊢
      intro x
      have x : q.L.rid = p.L.rid := (Option.some.inj x).trans rd
      obtain ⟨q', b₁, b₂⟩ := o.past (j := j) (p := q) (S := S) (by rw [t]; rfl)
      obtain ⟨q'', c₁, c₂⟩ := m.goes.past m.base m.clean' b₁
      obtain ⟨_, _, -, rb⟩ := m.base.past b₁
      refine M.once _ _ _ _ _ _ u v (m.base.runs _ _ _ _ hp).honest ?_ a₁ (fun q₁ y => ?_) ⟨q'', ?_, b₂.1.trans c₂.1⟩
      · have := same_prog m.clean.apart rb (m.base.runs _ _ _ _ hp) ((m.base.past_rid b₁).trans x)
        change _ = L.levels; simp only [Live.levels, pr, b₂.prog, this]
      · obtain ⟨q₂, y₁, y₂, -⟩ := a₂ i q₁ y
        rw [x] at y₁; cases (m.clean.past hp).symm.trans y₁
        change _ < L.taken; omega
      · rw [x, ← rd] at c₁; exact c₁
    · rw [List.mem_singleton.1 he] at u; exact absurd u (M.not rfl)
  | _ => exact h'
theorem Reach.marked (M : Mark C E) {z τ} (h : Reach C C' X z τ) : Marked E z τ :=
  h.steps (I := fun z τ => Marked E z τ) ⟨by simp, by simp⟩ fun _ _ _ _ _ _ r b k => k.marked M r b

/-- The names of all runs come from inputs in S. -/
def Named (z : Pub G) (S : Finset G.Name) : Prop := ∀ j n p a, z.runs j n = some (p, a) → ∃ x ∈ S, z.tab (.name x) = some p.L.rid
theorem Step.named {c r} (k : Step C C' X s τ c r s' τ') (b : Base C X s) {S} (h : Named s S) : Named s' (S ∪ (Call.taken c r).toFinset) := by
  have g := k.grows; have go := (k.base b).2
  have old {j n p a} (e : s'.runs j n = some (p, a)) (o : s.runs j n ≠ none) : ∃ x ∈ S ∪ (Call.taken c r).toFinset, s'.tab (.name x) = some p.L.rid := by
    obtain ⟨⟨q, a'⟩, o⟩ := Option.ne_none_iff_exists'.1 o
    obtain ⟨q', _, u, le, -⟩ := go.runs _ _ _ _ o
    cases e.symm.trans u
    obtain ⟨x, v, w⟩ := h _ _ _ _ o
    exact ⟨x, mem_union_left _ v, le.rid ▸ g.tab _ _ w⟩
  have mv {i n p y} (hp : s.runs i n = some (p, .live)) (e : s'.runs = put s.runs i n y) : Named s' (S ∪ (Call.taken c r).toFinset) :=
    fun j m q a u => old u fun v => by rw [e, put_none hp v] at u; cases u
  cases k with
  | start i x priv y rid o p s₁ hx hs _ ha hp e =>
    subst e
    intro j n q a u
    rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j n with ⟨rfl, rfl, v⟩ | ⟨-, v⟩
    · cases v.symm.trans u
      exact ⟨x, by simp [LargeTables.Setting.Call.taken], by subst hp; simp [Pub.say, Pub.begun, Pub.set, Pub.hashed, Pub.born]⟩
    · exact old u (by rw [v.symm.trans u]; simp)
  | undue i n e p hp | failed i n e p _ hp => exact mv hp rfl
  | stopped i n e p _ s₁ hp _ _ k => exact mv hp (by rw [k.frame]; rfl)
  | sent i n e p _ L s₁ o s₂ hp d _ k _ e' | later i n e p _ L s₁ s₂ o hp d _ k _ e' | first i n e p _ L s₁ s₂ o r hp d _ k _ e' =>
    subst e'; exact mv hp (by rw [k.frame]; rfl)
  | _ => exact fun j n p a u => old u (by rw [show s.runs j n = _ from u]; simp)
theorem few_path {α : Type} {m : ℕ} (A : Prog G.Call (Call.Ans G) α) {S} (hA : SeedEngine.Setting.Few LargeTables.Setting.Call.taken m A S) (w : Reach C C' X z τ) (h : Named z S) {a}
    (k : Path (A.serve (whole C C' X) z) τ a τ') : Reach C C' X a.2 τ' ∧ ∃ S', #S' ≤ m ∧ Named a.2 S' := by
  induction A generalizing z τ S with
  | ret b => obtain ⟨rfl, rfl⟩ := path_serve_ret.1 k; exact ⟨w, S, hA, h⟩
  | draw p f ih => obtain ⟨b, -, k⟩ := path_serve_draw.1 k; exact ih b (hA b) w h k
  | ask c f ih =>
    obtain ⟨r, t, k₁, k⟩ := path_serve_ask.1 k
    exact ih r.1 (hA r.1) (.step c w k₁) ((step_of_path k₁).named w.base h) k
theorem total_le (h : Marked E z τ) {S} (n : Named z S) : total (fun _ q => ind (E q)) τ ≤ #S := by
  have : ∀ i : Fin τ.length, E τ[i].1 → ∃ x ∈ S, ∃ g, z.tab (.name x) = some g ∧ τ[i].1.rid = some g := fun i e => by
    obtain ⟨j, m, p, a, u, v⟩ := h.run _ (List.getElem_mem i.2) e
    obtain ⟨x, y, t⟩ := n _ _ _ _ u
    exact ⟨x, y, _, t, v⟩
  choose f hf g hg using this
  have pr := List.pairwise_iff_getElem.1 h.pair
  have : #{i : Fin τ.length | E τ[i].1} ≤ #S := by
    refine card_le_card_of_forall_subsingleton (fun i x => ∃ e, f i e = x) (fun i hi => ⟨_, hf i (mem_filter.1 hi).2, _, rfl⟩) fun x _ => ?_
    rintro i ⟨-, e, u⟩ i' ⟨-, e', u'⟩
    have : τ[i].1.rid = τ[i'].1.rid := by
      have a := hg i e; have b := hg i' e'
      rw [u] at a; rw [u'] at b; rw [a.2, b.2, ← a.1, ← b.1]
    rcases lt_trichotomy i i' with d | d | d
    exacts [absurd this (pr i i' i.2 i'.2 d e e'), d, absurd this.symm (pr i' i i'.2 i.2 d e' e)]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this)
  simp only [total, ind, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
theorem names_le (M : Mark C E) {α : Type} (A : Prog G.Call (Call.Ans G) α) {m} (hA : SeedEngine.Setting.Few LargeTables.Setting.Call.taken m A ∅) :
    Ends (fun _ τ => total (fun _ q => ind (E q)) τ ≤ m) (looks C C' X A) [] := ends_iff.2 fun _ _ k => by
  obtain ⟨w, S, c, n⟩ := few_path A hA .start (by simp [Named]) k
  exact (total_le (w.marked M) n).trans (Nat.cast_le.2 c)
theorem stepNames : StepNames := fun _ _ _ _ _ _ _ A _ hN E hE => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  exacts [names_le mark_open A hN.2.2.2, names_le mark_blind A hN.2.2.2, names_le mark_last A hN.2.2.2]

end LargeTables.Engine
