import Lang.ShipKit
import Lang.Types
import Lang.Cost
import Lang.LinkDef
import Moulin.Refines
/-! The static checks of entries follow from one check of each procedure on its own text. -/
namespace Threshold.Lang.Kit

/-- Stmt.ok, where f says which procedures are checked at which level. -/
def okHere (f : Nat → Bool → Bool) : Stmt → Levels → Bool
  | .seq a b, Γ => okHere f a Γ && okHere f b Γ
  | .ite c a b, Γ => c.pub Γ && okHere f a Γ && okHere f b Γ
  | .for _ lo hi body, Γ => lo.pub Γ && hi.pub Γ && okHere f body Γ
  | .call h _ res x args arrs, Γ =>
    bif anyVar Γ h.vars args || anyArr Γ h.params arrs
    then callOk Γ (h.env true) h res x args arrs && f (key h.name) true
    else callOk Γ (h.env false) h res x args arrs && f (key h.name) false
  | s, Γ => s.ok Γ
def okAt (f : Nat → Bool → Bool) (p : Proc) : Bool :=
  (!f (key p.head.name) true || okHere f p.body (p.head.env true)) && (!f (key p.head.name) false || okHere f p.body (p.head.env false))
variable {L : List Proc} (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L)
include h2
theorem ok_of {f : Nat → Bool → Bool} (h1 : ∀ p ∈ L, okAt f p = true) (s : Stmt) (hs : ∀ q ∈ s.direct, q ∈ L) (Γ : Levels)
    (h : okHere f s Γ = true) : s.ok Γ = true := by
  induction s generalizing Γ with
  | seq a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, okHere, Stmt.ok, Bool.and_eq_true] at hs h ⊢
    exact ⟨iha (fun q hq => hs q (.inl hq)) Γ h.1, ihb (fun q hq => hs q (.inr hq)) Γ h.2⟩
  | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, okHere, Stmt.ok, Bool.and_eq_true] at hs h ⊢
    exact ⟨⟨h.1.1, iha (fun q hq => hs q (.inl hq)) Γ h.1.2⟩, ihb (fun q hq => hs q (.inr hq)) Γ h.2⟩
  | «for» i lo hi b ih =>
    simp only [okHere, Stmt.ok, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih hs Γ h.2⟩
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    have k := h1 _ m
    simp only [okAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at k
    simp only [okHere, Stmt.ok] at h ⊢
    cases c : (anyVar Γ g.vars args || anyArr Γ g.params arrs) <;> simp only [c, cond, Bool.and_eq_true] at h ⊢
    · exact ⟨h.1, ih (h2 _ m) _ (k.2.resolve_left (by simp [h.2]))⟩
    · exact ⟨h.1, ih (h2 _ m) _ (k.1.resolve_left (by simp [h.2]))⟩
  | _ => exact h

omit h2 in
/-- cost, where t bounds the cost of each procedure and all outputs have literal lengths. -/
def costHere (t : Nat → Nat) : Stmt → Option Nat
  | .seq a b => (costHere t a).bind fun x => (costHere t b).map (x + ·)
  | .ite _ a b => (costHere t a).bind fun x => (costHere t b).map (max x)
  | .for _ lo hi body => (costHere t body).bind (times lo hi)
  | .call h .. => some (t (key h.name))
  | .xof _ ⟨_, _, .lit n⟩ _ => some ((n + 63) / 64)
  | .xof .. => none
  | _ => some 0
omit h2 in
theorem times_mono {lo hi : Expr} {a b x : Nat} (h : a ≤ b) (e : times lo hi b = some x) : ∃ y, y ≤ x ∧ times lo hi a = some y := by
  cases a with
  | zero => exact ⟨0, Nat.zero_le _, rfl⟩
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      cases hi <;> cases lo <;> simp only [times, Option.some.injEq, reduceCtorEq] at e ⊢ <;>
        exact ⟨_, e ▸ Nat.mul_le_mul_left _ h, rfl⟩
theorem cost_of {t : Nat → Nat} (h1 : ∀ p ∈ L, (costHere t p.body).any (· ≤ t (key p.head.name)) = true) (s : Stmt)
    (hs : ∀ q ∈ s.direct, q ∈ L) (Γ : Sizes) (n : Nat) (h : costHere t s = some n) : ∃ m, m ≤ n ∧ cost Γ s = some m := by
  induction s generalizing Γ n with
  | seq a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, costHere, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs h
    obtain ⟨x, e1, y, e2, rfl⟩ := h
    obtain ⟨x', l1, f1⟩ := iha (fun q hq => hs q (.inl hq)) Γ x e1
    obtain ⟨y', l2, f2⟩ := ihb (fun q hq => hs q (.inr hq)) Γ y e2
    exact ⟨x' + y', by omega, by simp only [cost, f1, f2]; rfl⟩
  | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, costHere, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs h
    obtain ⟨x, e1, y, e2, rfl⟩ := h
    obtain ⟨x', l1, f1⟩ := iha (fun q hq => hs q (.inl hq)) Γ x e1
    obtain ⟨y', l2, f2⟩ := ihb (fun q hq => hs q (.inr hq)) Γ y e2
    exact ⟨max x' y', by omega, by simp only [cost, f1, f2]; rfl⟩
  | «for» i lo hi b ih =>
    simp only [costHere, Option.bind_eq_some_iff] at h
    obtain ⟨x, e1, e2⟩ := h
    obtain ⟨x', l1, f1⟩ := ih hs Γ x e1
    obtain ⟨y, l2, f2⟩ := times_mono l1 e2
    exact ⟨y, l2, by simp only [cost, f1]; exact f2⟩
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    have k := h1 _ m
    cases c : costHere t body with
    | none => rw [c] at k; cases k
    | some y =>
      rw [c] at k
      obtain ⟨y', l, f⟩ := ih (h2 _ m) (g.sizes (arrs.map (·.bound Γ))) y c
      cases h
      exact ⟨y', Nat.le_trans l (of_decide_eq_true k), f⟩
  | xof d dst parts =>
    obtain ⟨a, o, l⟩ := dst
    cases l <;> first | exact ⟨n, Nat.le_refl _, h⟩ | cases h
  | _ => exact ⟨0, Nat.zero_le _, rfl⟩

omit h2 in
/-- No commit, reply or stop, and outputs of literal lengths, on the own text. -/
def calm : Stmt → Bool
  | .seq a b | .ite _ a b => calm a && calm b
  | .for _ _ _ a => calm a
  | .commit .. | .reply .. | .stop => false
  | .xof d x l => (Stmt.xof d x l).linkable
  | _ => true
omit h2 in
/-- The same for the whole tree. -/
def still : Stmt → Bool
  | .seq a b | .ite _ a b => still a && still b
  | .for _ _ _ a | .call _ a .. => still a
  | .commit .. | .reply .. | .stop => false
  | .xof d x l => (Stmt.xof d x l).linkable
  | _ => true
theorem still_of (h1 : ∀ p ∈ L, calm p.body = true) (s : Stmt) (hs : ∀ q ∈ s.direct, q ∈ L) (h : calm s = true) : still s = true := by
  induction s with
  | seq a b iha ihb | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, calm, still, Bool.and_eq_true] at hs h ⊢
    exact ⟨iha (fun q hq => hs q (.inl hq)) h.1, ihb (fun q hq => hs q (.inr hq)) h.2⟩
  | «for» i lo hi b ih => exact ih hs h
  | call g body res x args arrs ih => exact ih (h2 _ (hs _ (List.mem_singleton.2 rfl))) (h1 _ (hs _ (List.mem_singleton.2 rfl)))
  | _ => exact h
omit h2 in
theorem still_noPatch (s : Stmt) (h : still s = true) (top : Bool) : Moulin.noPatch top s = true ∧ s.linkable = true := by
  induction s generalizing top with
  | seq a b iha ihb | ite c a b iha ihb =>
    simp only [still, Moulin.noPatch, Stmt.linkable, Bool.and_eq_true] at h ⊢
    exact ⟨⟨(iha h.1 top).1, (ihb h.2 top).1⟩, (iha h.1 top).2, (ihb h.2 top).2⟩
  | «for» i lo hi b ih => exact ih h top
  | call g body res x args arrs ih => exact ih h false
  | xof d x l => exact ⟨rfl, h⟩
  | commit => cases h
  | _ => exact ⟨rfl, rfl⟩
omit h2 in
/-- noPatch and linkable on the own text of an entry. -/
def bareHere : Stmt → Bool
  | .seq a b | .ite _ a b => bareHere a && bareHere b
  | .for _ _ _ a => bareHere a
  | .call .. => true
  | s => Moulin.noPatch true s && s.linkable
theorem bare_of (h1 : ∀ p ∈ L, calm p.body = true) (s : Stmt) (hs : ∀ q ∈ s.direct, q ∈ L) (h : bareHere s = true) :
    Moulin.noPatch true s = true ∧ s.linkable = true := by
  induction s with
  | seq a b iha ihb | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, bareHere, Moulin.noPatch, Stmt.linkable, Bool.and_eq_true] at hs h ⊢
    have x := iha (fun q hq => hs q (.inl hq)) h.1
    have y := ihb (fun q hq => hs q (.inr hq)) h.2
    exact ⟨⟨x.1, y.1⟩, x.2, y.2⟩
  | «for» i lo hi b ih => exact ih hs h
  | call g body res x args arrs _ =>
    have m := hs _ (List.mem_singleton.2 rfl)
    exact still_noPatch body (still_of h2 h1 body (h2 _ m) (h1 _ m)) false
  | _ => exact Bool.and_eq_true_iff.1 h
omit h2 in
/-- A search tree. -/
inductive Tr (α : Type) where
  | nil
  | node (l : Tr α) (k : Nat) (v : α) (r : Tr α)
omit h2 in
def Tr.find {α : Type} (x : Nat) : Tr α → Option α
  | .nil => none
  | .node l k v r => bif Nat.blt x k then l.find x else bif Nat.blt k x then r.find x else some v
omit h2 in
def Tr.onto {α : Type} : Tr α → List α → List α
  | .nil, t => t
  | .node l _ v r, t => l.onto (v :: r.onto t)
omit h2 in
theorem Tr.mem_onto {α : Type} {x : Nat} {v : α} (T : Tr α) (t : List α) (h : T.find x = some v ∨ v ∈ t) : v ∈ T.onto t := by
  induction T generalizing t with
  | nil => exact h.resolve_left nofun
  | node l k u r ihl ihr =>
    refine ihl _ ?_
    rcases h with h | h
    · unfold Tr.find at h
      cases c : Nat.blt x k <;> simp only [c, cond] at h
      · cases d : Nat.blt k x <;> simp only [d, cond] at h
        · cases h; exact .inr List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ (ihr _ (.inl h)))
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ (ihr _ (.inr h)))
omit h2 in
theorem Tr.found {α : Type} {T : Tr α} {k : α → Nat} {l : List α} (h : l.map (fun q => T.find (k q)) = l.map some) : ∀ q ∈ l, q ∈ T.onto [] :=
  fun q hq => T.mem_onto [] (.inl (List.map_inj_left.1 h q hq))
omit h2 in
/-- Every n-th entry of a list. -/
def part {α : Type} (n : Nat) (l : List α) (k : Nat) : List α := (l.zipIdx.filter (·.2 % n == k)).map (·.1)
omit h2 in
theorem mem_part {α : Type} {n : Nat} (hn : 0 < n) {l : List α} {x : α} (hx : x ∈ l) : ∃ k, k < n ∧ x ∈ part n l k := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  exact ⟨i % n, Nat.mod_lt _ hn, List.mem_map.2 ⟨(x, i), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hi, beq_self_eq_true _⟩, rfl⟩⟩
omit h2 in
theorem all_parts {α : Type} {l : List α} {f : α → Bool} (h0 : (part 4 l 0).all f = true) (h1 : (part 4 l 1).all f = true)
    (h2 : (part 4 l 2).all f = true) (h3 : (part 4 l 3).all f = true) : ∀ x ∈ l, f x = true := fun x hx => by
  obtain ⟨k, hk, m⟩ := mem_part (n := 4) (by decide) hx
  match k, hk with
  | 0, _ => exact List.all_eq_true.1 h0 x m
  | 1, _ => exact List.all_eq_true.1 h1 x m
  | 2, _ => exact List.all_eq_true.1 h2 x m
  | 3, _ => exact List.all_eq_true.1 h3 x m
omit h2 in
/-- The calls of the procedures l go to the procedures of T. -/
def Calls (T : Tr Proc) (l : List Proc) : Prop :=
  (l.flatMap (·.body.direct)).map (fun q => T.find (key q.head.name)) = (l.flatMap (·.body.direct)).map some
omit h2 in
theorem calls_parts {T : Tr Proc} {l : List Proc} (h0 : Calls T (part 4 l 0)) (h1 : Calls T (part 4 l 1)) (h2 : Calls T (part 4 l 2))
    (h3 : Calls T (part 4 l 3)) : ∀ p ∈ l, ∀ q ∈ p.body.direct, q ∈ T.onto [] := fun p hp q hq => by
  obtain ⟨k, hk, m⟩ := mem_part (n := 4) (by decide) hp
  match k, hk with
  | 0, _ => exact Tr.found h0 q (List.mem_flatMap.2 ⟨p, m, hq⟩)
  | 1, _ => exact Tr.found h1 q (List.mem_flatMap.2 ⟨p, m, hq⟩)
  | 2, _ => exact Tr.found h2 q (List.mem_flatMap.2 ⟨p, m, hq⟩)
  | 3, _ => exact Tr.found h3 q (List.mem_flatMap.2 ⟨p, m, hq⟩)
end Threshold.Lang.Kit
