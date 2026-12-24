import Refine.Serac.Proof.Book.Base
/-! # What an order names, in the book -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m m' : Memory φ} {w : Option (ℕ × order.Order)} {o : order.Order} {n : ℕ}

/-- The items of the book for which the name x stands at this part of an attempt. -/
def At (η : Naming π) (sh : key.Share) (x : Ident) (part : ℕ) (y : Item π) : Prop :=
  if part = 0 then y = .nonce (nameOf η x) else ∃ b, π.stage b + 1 = part ∧ y = .block (birth η sh x, b)
theorem stands_iff {h : Kept} {y : Item π} : Stands η sh h y ↔ At η sh h.id (partOf h.item) y := by
  unfold Stands At
  cases h.item with
  | Block x => simp only [partOf, show ¬ (1 + x.stage.val = 0) by omega, if_false]; exact exists_congr fun b => and_congr_left' (by omega)
  | Nonce => simp [partOf]
theorem At.batch {x : Ident} {part : ℕ} {y : Item π} (h : At η sh x part y) : y.batch = η.batch x.1 := by
  unfold At at h; split_ifs at h
  · subst h; rfl
  · obtain ⟨b, -, rfl⟩ := h; rfl
theorem At.not_kit {x : Ident} {part : ℕ} {κ : Name} : ¬ At η sh x part (.kit κ) := by
  unfold At; split_ifs <;> simp
/-- The index of a block gives its part. -/
def Placed (sh : key.Share) (x : Ident) (part : ℕ) : Prop := part ≠ 0 → x.2 % stages sh.group.profile + 1 = part
theorem Named.placed {x : Ident} {part S : ℕ} (h : Named η sh j B x part S) : Placed sh x part := fun e => by
  unfold Named at h; rw [if_neg e] at h; exact h.2
theorem Named.passed {x : Ident} {part S : ℕ} (h : Named η sh j B x part S) : B.status j (η.batch x.1) = .passed := by
  unfold Named at h; split_ifs at h
  · exact h.1
  · exact h.1.1
theorem Named.request {x : Ident} {part S : ℕ} (h : Named η sh j B x part S) : ∃ r, B.requests[η.batch x.1]? = some r ∧ r.crew = η.crew S := by
  unfold Named at h; split_ifs at h
  · obtain ⟨r, a, -, b⟩ := h.2; exact ⟨r, a, b⟩
  · obtain ⟨r, a, -, b⟩ := h.1.2; exact ⟨r, a, b⟩
theorem At.unique (inj : Function.Injective η.batch) {x x' : Ident} {part part' : ℕ} {y : Item π} (a : At η sh x part y) (b : At η sh x' part' y)
    (p : Placed sh x part) (p' : Placed sh x' part') : x = x' ∧ part = part' := by
  unfold At at a b
  split_ifs at a b with h h' h'
  · subst a; simp only [nameOf, Item.nonce.injEq, Prod.mk.injEq] at b
    exact ⟨Prod.ext (inj b.1) b.2, h.trans h'.symm⟩
  · subst a; obtain ⟨_, -, e⟩ := b; cases e
  · subst b; obtain ⟨_, -, e⟩ := a; cases e
  · obtain ⟨c, hc, rfl⟩ := a
    obtain ⟨c', hc', e⟩ := b
    simp only [birth, Item.block.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2⟩, rfl⟩ := e
    have := p h; have := p' h'
    refine ⟨Prod.ext (inj e1) ?_, by omega⟩
    rw [← Nat.div_add_mod x.2 (stages sh.group.profile), ← Nat.div_add_mod x'.2 (stages sh.group.profile), e2]
    congr 1; omega

/-- The book keeps its requests and the passes of j. -/
def Lasts (j : π.Party) (B B' : Book π) : Prop := B'.requests = B.requests ∧ ∀ k, B.status j k = .passed → B'.status j k = .passed
theorem Born.lasts (g : Lasts j B B') {x : Bytes} {a : Program} {S : ℕ} (h : Born η j B x a S) : Born η j B' x a S :=
  ⟨g.2 _ h.1, g.1 ▸ h.2⟩
theorem Named.lasts (g : Lasts j B B') {x : Ident} {part S : ℕ} (h : Named η sh j B x part S) : Named η sh j B' x part S := by
  unfold Named at *; split_ifs at *
  · exact h.lasts g
  · exact ⟨h.1.lasts g, h.2⟩
theorem Open.lasts (g : Lasts j B B') {a : Opened φ} (h : Open η sh j ρ B a) (p : B'.phase j (nameOf η a.key) = B.phase j (nameOf η a.key))
    (r : B'.releases = B.releases) : Open η sh j ρ B' a where
  born := h.born.lasts g
  names := ⟨h.names.1, fun part x e => (h.names.2 part x e).lasts g⟩
  request := g.1 ▸ h.request
  phase := by
    have := h.phase
    cases e : a.flight with
    | none => rw [e] at this; exact p.trans this
    | some f => rw [e] at this; simpa only [Flies, p, r] using this

theorem mem_owed {names : List (List (Option Ident))} {S k : ℕ} {x : Ident × ℕ} : x ∈ owed names S k ↔
    ∃ a ∈ names, a[x.2]? = some (some x.1) ∧ (x.2 = 0 → S.testBit k) := by
  unfold owed
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  refine exists_congr fun a => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, e, h⟩
    split_ifs at h with c
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by rw [e, hz], fun e0 => by by_contra t; exact c ⟨e0, t⟩⟩
  · rintro ⟨e, h⟩
    exact ⟨(some x.1, x.2), e, by rw [if_neg fun c => c.2 (h c.1)]; rfl⟩
theorem mem_carried {x : Ident} : x ∈ carried o ↔ ∃ a ∈ named o, ∃ part : ℕ, a[part]? = some (some x) := by
  rw [carried, List.reduceOption_mem_iff, List.mem_flatten]
  exact exists_congr fun a => and_congr_right' List.mem_iff_getElem?
theorem place_unique {α : Type} {a : List (Option α)} (h : a.reduceOption.Nodup) {i i' : ℕ} {x : α} (e : a[i]? = some (some x))
    (e' : a[i']? = some (some x)) : i = i' := by
  induction a generalizing i i' with
  | nil => simp at e
  | cons y a ih =>
    have tail : a.reduceOption.Nodup := by cases y <;> simp_all
    have apart : ∀ k : ℕ, y = some x → a[k]? ≠ some (some x) := fun k c d => by
      subst c
      simp only [List.reduceOption_cons_of_some, List.nodup_cons] at h
      exact h.1 (List.reduceOption_mem_iff.2 (List.mem_of_getElem? d))
    cases i <;> cases i' <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at e e'
    · rfl
    · exact absurd e' (apart _ e)
    · exact absurd e (apart _ e')
    · rw [ih tail e e']
theorem row_unique {α : Type} {l : List (List (Option α))} (h : l.flatten.reduceOption.Nodup) {i i' p p' : ℕ} {a a' : List (Option α)} {x : α}
    (r : l[i]? = some a) (r' : l[i']? = some a') (e : a[p]? = some (some x)) (e' : a'[p']? = some (some x)) : i = i' ∧ p = p' := by
  induction l generalizing i i' with
  | nil => simp at r
  | cons y l ih =>
    rw [List.flatten_cons, List.reduceOption_append, List.nodup_append] at h
    have apart : ∀ (k c d : ℕ) (b : List (Option α)), y[c]? = some (some x) → l[k]? = some b → b[d]? ≠ some (some x) := fun k c d b u v z =>
      h.2.2 x (List.reduceOption_mem_iff.2 (List.mem_of_getElem? u)) x
        (List.reduceOption_mem_iff.2 (List.mem_flatten.2 ⟨b, List.mem_of_getElem? v, List.mem_of_getElem? z⟩)) rfl
    cases i <;> cases i' <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at r r'
    · subst r r'; exact ⟨rfl, place_unique h.1 e e'⟩
    · subst r; exact absurd e' (apart _ _ _ _ e r')
    · subst r'; exact absurd e (apart _ _ _ _ e' r)
    · have := ih h.2.1 r r'; exact ⟨by omega, this.2⟩

theorem stages_pos (f : Fits η sh j C) : 0 < stages sh.group.profile := by have := f.last.1; omega
theorem named_nil (h : ∀ τ all, o.task ≠ .Attempts τ all) : named o = [] := by
  unfold named; split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem attempts_of {τ all} (t : o.task = .Attempts τ all) : (request η sh o).program = .attempts ∧ (request η sh o).size = (named o).length := by
  simp [request, named, t, countOf, partsOf]
theorem not_attempts (h : ∀ τ all, o.task ≠ .Attempts τ all) : (request η sh o).program ≠ .attempts := by
  unfold request; dsimp only; split
  · exact absurd ‹_› (h _ _)
  all_goals simp
/-- Row i of an order, as the request reads it. -/
theorem row_reads (f : Fits η sh j C) (od : Ordered sh.group.profile o) {i : ℕ} {a : List (Option Ident)} (r : (named o)[i]? = some a) :
    (∃ x, a[0]? = some (some x) ∧ (request η sh o).nonce i = nameOf η x) ∧
    ∀ b, ∃ z, a[1 + π.stage b]? = some z ∧ (request η sh o).carried i b = z.map (birth η sh) := by
  have p := od.parts a (List.mem_of_getElem? r)
  have row : (named o)[i]! = a := by rw [List.getElem!_eq_getElem?_getD, r]; rfl
  refine ⟨?_, fun b => ?_⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 p.2
    have lt : 0 < a.length := by omega
    refine ⟨x, ?_, by simp only [request, row, hx]; rfl⟩
    rw [← hx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
  · have lt : 1 + π.stage b < a.length := by have := f.last.1; have := f.last.2 b; omega
    refine ⟨a[1 + π.stage b], List.getElem?_eq_getElem lt, ?_⟩
    simp only [request, row]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
theorem carries_iff (f : Fits η sh j C) (od : Ordered sh.group.profile o) {y : Item π} : (request η sh o).Carries y ↔
    ∃ a ∈ named o, ∃ part x, a[part]? = some (some x) ∧ At η sh x part y := by
  by_cases t : ∃ τ all, o.task = .Attempts τ all
  swap
  · have t' : ∀ τ all, o.task ≠ .Attempts τ all := fun τ all e => t ⟨τ, all, e⟩
    simp [Request.Carries, not_attempts t', named_nil t']
  obtain ⟨τ, all, t⟩ := t
  obtain ⟨p, s⟩ := attempts_of (η := η) (sh := sh) t
  simp only [Request.Carries, p, s, true_and]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨⟨x, e, nx⟩, bl⟩ := row_reads f od (List.getElem?_eq_getElem hi)
    refine ⟨_, List.getElem_mem hi, ?_⟩
    rcases h with rfl | ⟨b, c, hc, rfl⟩
    · exact ⟨0, x, e, by simp [At, nx]⟩
    · obtain ⟨z, e, k⟩ := bl b
      rw [k] at hc
      obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨_, x, e, by rw [At, if_neg (by omega)]; exact ⟨b, by omega, rfl⟩⟩
  · rintro ⟨a, ha, part, x, e, h⟩
    obtain ⟨i, r⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨⟨x0, e0, nx⟩, bl⟩ := row_reads f od r
    refine ⟨i, (List.getElem?_eq_some_iff.1 r).1, ?_⟩
    unfold At at h; split_ifs at h with c
    · subst c; rw [e0] at e; cases e; exact .inl (by rw [h, nx])
    · obtain ⟨b, rfl, rfl⟩ := h
      obtain ⟨z, e', k⟩ := bl b
      rw [add_comm, e] at e'; cases e'
      exact .inr ⟨b, _, k, rfl⟩
/-- What attempt i names: a carried item, or a new block. -/
theorem names_iff (f : Fits η sh j C) (od : Ordered sh.group.profile o) {τ all} (t : o.task = .Attempts τ all) {i : ℕ} {y : Item π} :
    (request η sh o).Names n i y ↔ ∃ a, (named o)[i]? = some a ∧ ∃ part, (∃ x, a[part]? = some (some x) ∧ At η sh x part y) ∨
      a[part]? = some none ∧ ∃ b, π.stage b + 1 = part ∧ y = .block ((n, i), b) := by
  obtain ⟨p, s⟩ := attempts_of (η := η) (sh := sh) t
  simp only [Request.Names, p, s]
  constructor
  · rintro ⟨hi, h⟩
    obtain ⟨⟨x, e, nx⟩, bl⟩ := row_reads f od (List.getElem?_eq_getElem hi)
    refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
    rcases h with rfl | ⟨b, rfl⟩
    · exact ⟨0, .inl ⟨x, e, by simp [At, nx]⟩⟩
    · obtain ⟨z, e, k⟩ := bl b
      refine ⟨1 + π.stage b, ?_⟩
      cases z with
      | none => exact .inr ⟨e, b, by omega, by simp [Request.blockAt, k]⟩
      | some x => exact .inl ⟨x, e, by rw [At, if_neg (by omega)]; exact ⟨b, by omega, by simp [Request.blockAt, k]⟩⟩
  · rintro ⟨a, r, part, h⟩
    obtain ⟨⟨x0, e0, nx⟩, bl⟩ := row_reads f od r
    refine ⟨(List.getElem?_eq_some_iff.1 r).1, ?_⟩
    rcases h with ⟨x, e, h⟩ | ⟨e, b, rfl, rfl⟩
    · unfold At at h; split_ifs at h with c
      · subst c; rw [e0] at e; cases e; exact .inl (by rw [h, nx])
      · obtain ⟨b, rfl, rfl⟩ := h
        obtain ⟨z, e', k⟩ := bl b
        rw [add_comm, e] at e'; cases e'
        exact .inr ⟨b, by simp [Request.blockAt, k]⟩
    · obtain ⟨z, e', k⟩ := bl b
      rw [add_comm, e] at e'; cases e'
      exact .inr ⟨b, by simp [Request.blockAt, k]⟩
/-- Each item is named once. -/
theorem once (f : Fits η sh j C) (od : Ordered sh.group.profile o) (s : o.signers.val.testBit j.val)
    (nm : ∀ x ∈ owed (named o) o.signers.val j.val, Named η sh j B x.1 x.2 o.signers.val) (idle : B.status j n ≠ .passed)
    (i i' : ℕ) (y : Item π) (a : (request η sh o).Names n i y) (b : (request η sh o).Names n i' y) : i = i' := by
  cases t : o.task with
  | Nonces c pool => simp only [Request.Names, request, t] at a b; have := a.2.symm.trans b.2; simpa using this
  | Kits c => simp only [Request.Names, request, t] at a b; have := a.2.symm.trans b.2; simpa using this
  | Attempts τ all =>
    obtain ⟨u, r, part, h⟩ := (names_iff f od t).1 a
    obtain ⟨u', r', part', h'⟩ := (names_iff f od t).1 b
    have own {k : ℕ} {v part x} (r : (named o)[k]? = some v) (e : v[part]? = some (some x)) : Named η sh j B x part o.signers.val :=
      nm (x, part) (mem_owed.2 ⟨v, List.mem_of_getElem? r, e, fun _ => s⟩)
    rcases h with ⟨x, e, h⟩ | ⟨-, c, -, rfl⟩ <;> rcases h' with ⟨x', e', h'⟩ | ⟨-, c', -, h'⟩
    · obtain ⟨rfl, -⟩ := h.unique f.batch h' (own r e).placed (own r' e').placed
      exact (row_unique od.once r r' e e').1
    · have : n = η.batch x.1 := (h' ▸ h).batch
      exact absurd (by rw [this]; exact (own r e).passed) idle
    · have : n = η.batch x'.1 := h'.batch
      exact absurd (by rw [this]; exact (own r' e').passed) idle
    · simp only [Item.block.injEq, Prod.mk.injEq] at h'; exact h'.1.2

end Refine.Serac.Model
