import Refine.SeedEngineFirm.Proof.Account.Lanes
import Refine.SeedEngine.Proof.Full.Least
/-! # Books keep their form under sums and inputs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book overTwo IsPile ArePiles)
variable {R : Type} [CommRing R]

/-- u has the form of r. -/
def SameRows (r u : Rows R) : Prop := u.lin.length = r.lin.length ∧ u.left.length = r.left.length ∧ u.right.length = r.right.length ∧
  u.ends = r.ends ∧ u.inputs = r.inputs
def SameGrid (g u : Grid) : Prop := (u.outer = g.outer ∧ u.rows = g.rows ∧ u.cols = g.cols ∧ u.inner = g.inner ∧ u.ends = g.ends ∧ u.reads = g.reads) ∧
  u.left.length = g.left.length ∧ u.right.length = g.right.length ∧ u.lin.length = g.lin.length
def SameStar (s u : Star) : Prop := u.m = s.m ∧ u.lin.length = s.lin.length ∧
  u.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)) = s.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)) ∧ u.rights.map List.length = s.rights.map List.length
structure Same (y u : Book) : Prop where
  rows : SameRows y.k u.k ∧ SameRows y.f u.f ∧ SameRows y.p u.p ∧ SameRows y.a u.a ∧ SameRows y.b u.b ∧ SameRows y.g u.g
  parts : List.Forall₂ SameStar y.stars u.stars ∧ List.Forall₂ SameGrid y.grids u.grids
  rest : u.shorts = y.shorts ∧ u.spent = y.spent
variable {r u : Rows R} {y z : Book}
theorem SameRows.ok (h : SameRows r u) (o : r.Ok) : u.Ok := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Rows.Ok at *
  rwa [h1, h2, h3, h4, h5]
theorem SameRows.closed (h : SameRows r u) (o : r.Closed) : u.Closed := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Rows.Closed Rows.start at *
  rwa [h1, h2, h4]
theorem SameStar.ok {s u : Star} (h : SameStar s u) (o : s.Ok) : u.Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨o1, o2, o3, o4, o5⟩ := o
  have l : u.rights.length = s.rights.length := by simpa using congrArg List.length h4
  refine ⟨h1 ▸ o1, h2 ▸ o2, (by simpa using congrArg List.length h3 : _ = _) ▸ o3, fun r hr => ?_, fun a ha => ?_⟩
  · obtain ⟨r', hr', e⟩ := List.mem_map.1 (h4 ▸ List.mem_map_of_mem (f := List.length) hr)
    exact e ▸ o4 r' hr'
  · obtain ⟨b, hb, e⟩ := List.mem_map.1 (h3 ▸ List.mem_map_of_mem (f := fun a : ℕ × ℕ × List (Lam 17) => (a.1, a.2.1, a.2.2.length)) ha)
    simp only [Prod.mk.injEq] at e
    have c := congrArg (·.getD a.2.1 0) h4
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at c
    have d := o5 b hb
    rw [e.1, e.2.1, e.2.2] at d
    refine ⟨h1 ▸ h2 ▸ d.1, l ▸ d.2.1, d.2.2.trans ?_⟩
    simpa [List.getD_eq_getElem?_getD, d.2.1, l ▸ d.2.1] using c.symm
theorem map_same {α β : Type} {S : α → α → Prop} {a b : List α} (h : List.Forall₂ S a b) {f : α → β} (e : ∀ x y, S x y → f y = f x) :
    b.map f = a.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, e _ _ h, ih]
theorem mem_same {α : Type} {S : α → α → Prop} {a b : List α} (h : List.Forall₂ S a b) {x} (hx : x ∈ b) : ∃ w ∈ a, S w x := by
  induction h with
  | nil => cases hx
  | cons h _ ih => exact (List.mem_cons.1 hx).elim (fun e => ⟨_, by simp, e ▸ h⟩) fun c => (ih c).imp fun _ c => ⟨by simp [c.1], c.2⟩
theorem Same.sizes (h : Same y z) : z.sizes = y.sizes := by
  obtain ⟨⟨a1, a2, -, -, a3⟩, ⟨b1, b2, -, -, b3⟩, ⟨c1, c2, -, -, c3⟩, ⟨d1, d2, -, -, d3⟩, ⟨e1, e2, -, -, e3⟩, f1, f2, -, -, f3⟩ := h.rows
  simp only [Book.sizes, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3,
    map_same h.parts.2 (f := (·.lin.length)) fun _ _ c => c.2.2.2, map_same h.parts.2 (f := fun g => g.outer * g.inner) fun _ _ c => by rw [c.1.1, c.1.2.2.2.1],
    map_same h.parts.1 (f := (·.lin.length)) fun _ _ c => c.2.1,
    map_same h.parts.1 (f := (·.rights.flatten.length)) fun _ _ c => by simp only [List.length_flatten, c.2.2.2]]
theorem Same.entries (h : Same y z) : entries z = entries y := by
  simp only [SeedEngineFirm.entries, h.sizes, h.rest.1, h.rest.2, h.parts.1.length_eq, h.parts.2.length_eq,
    map_same h.parts.2 (f := fun g => g.left.length + g.right.length) fun _ _ c => by rw [c.2.1, c.2.2.1],
    map_same h.parts.1 (f := fun s => (s.lefts.map (·.2.2.length)).sum) fun _ _ c => by
      simpa [Function.comp_def] using congrArg (fun l => (l.map (·.2.2)).sum) c.2.2.1]
theorem Same.ok (h : Same y z) (o : y.Ok) : z.Ok := by
  obtain ⟨a, b, c, d, e, f⟩ := h.rows
  refine ⟨⟨a.ok o.rows.1, b.ok o.rows.2.1, c.ok o.rows.2.2.1, d.ok o.rows.2.2.2.1, e.ok o.rows.2.2.2.2.1, f.ok o.rows.2.2.2.2.2⟩,
    ⟨fun s hs => ?_, fun g hg => ?_, by rw [h.rest.1, h.rest.2, c.1]; exact o.parts.2.2⟩, h.entries.trans_lt o.size⟩
  · obtain ⟨w, hw, c⟩ := mem_same h.parts.1 hs
    exact c.ok (o.parts.1 w hw)
  · obtain ⟨w, hw, ⟨c1, c2, c3, c4, c5, c6⟩, c7, c8, c9⟩ := mem_same h.parts.2 hg
    have := o.parts.2.1 w hw
    unfold Grid.Ok at *
    rwa [c1, c2, c3, c4, c5, c6, c7, c8, c9, h.rest.1]
theorem Same.closed (h : Same y z) (o : y.Closed) : z.Closed :=
  ⟨h.rows.1.closed o.1, h.rows.2.1.closed o.2.1, h.rows.2.2.1.closed o.2.2.1, h.rows.2.2.2.1.closed o.2.2.2.1, h.rows.2.2.2.2.1.closed o.2.2.2.2.1,
    h.rows.2.2.2.2.2.closed o.2.2.2.2.2⟩

theorem rows_add (o : r.Ok) (o' : u.Ok) (c : r.Closed) (c' : u.Closed) (e : r.ends = u.ends) : SameRows r (r.add u) := by
  have l : u.lin.length = r.lin.length := by rw [← o.1, ← o'.1, e]
  have k : u.left.length = r.left.length := by rw [← c, ← c', Rows.start, Rows.start, l, e]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> simp [Rows.add, l, k, ← o.2.1, ← o'.2.1]
theorem zip_same {α β : Type} {S : α → α → Prop} {f : α → α → α} {g : α → β} {p : α → Prop} (h : ∀ x y, p x → p y → g x = g y → S x (f x y)) :
    ∀ {a b : List α}, (∀ x ∈ a, p x) → (∀ x ∈ b, p x) → a.map g = b.map g → List.Forall₂ S a (List.zipWith f a b)
  | [], _, _, _, _ => .nil
  | _ :: _, [], _, _, e => by simp at e
  | x :: a, y :: b, ha, hb, e => .cons (h x y (ha x (by simp)) (hb y (by simp)) (List.cons.inj e).1)
    (zip_same h (fun x c => ha x (by simp [c])) (fun x c => hb x (by simp [c])) (List.cons.inj e).2)
theorem zip_map {α β : Type} {f : α → α → α} {g : α → β} (h : ∀ x y, g x = g y → g (f x y) = g x) :
    ∀ {a b : List α}, a.map g = b.map g → (List.zipWith f a b).map g = a.map g
  | [], _, _ => rfl
  | _ :: _, [], e => by simp at e
  | x :: a, y :: b, e => by rw [List.zipWith_cons_cons, List.map_cons, h x y (List.cons.inj e).1, zip_map h (List.cons.inj e).2, List.map_cons]
theorem same_add {m : ℕ} (o : y.Ok) (o' : z.Ok) (c : y.Closed) (c' : z.Closed) (e : y.shape = z.shape) (hm : ∀ s ∈ y.stars, s.m = m)
    (hm' : ∀ s ∈ z.stars, s.m = m) : Same y (y.add z) := by
  simp only [Book.shape, Prod.mk.injEq, List.cons.injEq] at e
  obtain ⟨-, -, -, ⟨e1, e2, e3, e4, e5, e6, -⟩, e7, e8⟩ := e
  refine ⟨⟨rows_add o.rows.1 o'.rows.1 c.1 c'.1 e1, rows_add o.rows.2.1 o'.rows.2.1 c.2.1 c'.2.1 e2, rows_add o.rows.2.2.1 o'.rows.2.2.1 c.2.2.1 c'.2.2.1 e3,
    rows_add o.rows.2.2.2.1 o'.rows.2.2.2.1 c.2.2.2.1 c'.2.2.2.1 e4, rows_add o.rows.2.2.2.2.1 o'.rows.2.2.2.2.1 c.2.2.2.2.1 c'.2.2.2.2.1 e5,
    rows_add o.rows.2.2.2.2.2 o'.rows.2.2.2.2.2 c.2.2.2.2.2 c'.2.2.2.2.2 e6⟩, ⟨zip_same (p := fun s => s.m = m ∧ 0 < m) ?_
      (fun s hs => ⟨hm s hs, hm s hs ▸ degree_pos (o.parts.1 s hs).1⟩) (fun s hs => ⟨hm' s hs, hm' s hs ▸ degree_pos (o'.parts.1 s hs).1⟩) e7,
    zip_same (p := fun g => g.left.length = g.rows * g.inner * g.outer ∧ g.right.length = g.cols * g.inner * g.outer ∧
      g.lin.length = g.rows * g.cols * g.outer) ?_ (fun g hg => have := o.parts.2.1 g hg; ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩)
      (fun g hg => have := o'.parts.2.1 g hg; ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩) e8⟩, rfl, rfl⟩
  · rintro s u ⟨rfl, p⟩ ⟨e, -⟩ c
    simp only [e, Prod.mk.injEq, Nat.mul_right_inj p.ne'] at c
    refine ⟨rfl, by simp [Star.add, c.1], zip_map (fun x y e => ?_) ?_, zip_map (fun x y e => by simp [e]) ?_⟩
    · simp only [Prod.mk.injEq] at e
      simp [e.2.2]
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ p] using congrArg (List.map fun a : ℕ × ℕ × ℕ => (a.1, a.2.1, a.2.2 / s.m)) c.2.1
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ p] using congrArg (List.map (· / s.m)) c.2.2
  · rintro g u ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ c
    simp only [Prod.mk.injEq, List.cons.injEq] at c
    obtain ⟨⟨c1, c2, c3, c4, -⟩, -⟩ := c
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [Grid.add, *], by simp [Grid.add, *], by simp [Grid.add, *]⟩
theorem rows_enter (r : Rows R) (e : List R) : SameRows r (r.enter e) := by
  unfold Rows.enter
  generalize r.inputs.zipIdx = l
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | append_singleton l a ih => rw [List.foldl_concat]; exact ⟨(List.length_modify ..).trans ih.1, ih.2.1, List.length_set.trans ih.2.2.1, ih.2.2.2⟩
theorem same_enter (o : y.Ok) {s : List Fs} (hs : s.length = y.shorts) (e) : Same y (y.enter s e) := by
  refine ⟨⟨rows_enter .., rows_enter .., ?_, rows_enter .., rows_enter .., rows_enter ..⟩, ⟨List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl⟩
  · obtain ⟨a, b⟩ := rows_enter { y.p with lin := y.spent.foldl (fun l a => l.modify a.1 (· + inP (s.getD a.2.1 0 * a.2.2))) y.p.lin } e.p
    refine ⟨a.trans ?_, b⟩
    generalize y.spent = l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih => rw [List.foldl_concat]; simpa using ih
  · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun g hg => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩)
    · have := (o.parts.2.1 g hg).2.2.2.2.2.2.2
      cases c : g.reads <;> simp only [Grid.enter, c, Option.elim]
      have := this _ c
      simp; omega
    · have := (o.parts.2.1 g hg).2.2.2.2.2.2.1
      cases c : g.ends <;> simp only [Grid.enter, c, Option.elim]
      have := this _ c
      simp; omega
theorem shortInner_length (o : y.Ok) : y.shortInner.length = y.shorts := by
  have := o.parts.2.1
  unfold Book.shortInner
  generalize y.grids = l at this
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    have ih := ih fun g hg => this g (by simp [hg])
    have := (this g (by simp)).2.2.2.2.2.2.1
    rw [List.foldl_concat]
    generalize List.foldl _ _ l = u at ih
    cases c : g.ends <;> simp only [Option.elim]
    · exact ih
    have := this _ c
    simp [Grid.values, ih]; omega

/-! ## Claims with products -/
theorem more_length {β : Type} {C : Checks R} {t n} {step : β → List R → Check.Parts R → Check.Parts R} {f : β → ℕ}
    (h : ∀ a w p, (step a w p).yw.length = p.yw.length + f a) : ∀ (l : List β) c c', Book.more C t n step l c = some c' →
    c'.1.yw.length = c.1.yw.length + (l.map f).sum
  | [], c, c', e => by cases e; rfl
  | a :: l, c, c', e => by
    obtain ⟨b, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e1
    rw [more_length h l _ c' e2, h, List.map_cons, List.sum_cons, Nat.add_assoc]
theorem drawn_length {C : Checks R} {t i c} (o : r.Ok) (e : Book.drawn C r t i = some c) : c.1.yw.length = r.left.length := by
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact o.2.1.symm
theorem ended_nil {T : Type} {C : Field R T} {u c x n} (h : IsPile C u (Book.ended c x)) (e : c.yw.length = n) : (Book.ended c x).xw = [] ↔ n = 0 := by
  have := h.2.2.2.2.2.1
  unfold Book.ended at *
  split_ifs at this ⊢ with a
  · simp only [a, List.length_nil, true_iff] at this ⊢; omega
  · have := List.length_pos_iff.2 a
    simp at *; omega
/-- The claims with no product are those of the rings with no level. -/
def Busy (s : Shape) (c : Prove.Six Check.Parts) : Prop := ∀ i < 6, pick (fun _ _ p => p.xw = []) c i ↔ s.blocks[i]! = []
theorem blocks_at (y : Book) {i : ℕ} (hi : i < 6) : y.blocks[i]! = if (y.sizes[i]!)[1]! = 0 then [] else Full.least (y.sizes[i]!)[1]! 0 := by
  interval_cases i <;> rfl
theorem blocks_nil (y : Book) {i : ℕ} (hi : i < 6) : y.blocks[i]! = [] ↔ (y.sizes[i]!)[1]! = 0 := by
  rw [blocks_at y hi]
  split_ifs with c
  · exact iff_of_true rfl c
  · have := Full.depth_pos (Nat.pos_of_ne_zero c) 0
    rw [← Full.least_length] at this
    exact iff_of_false (List.length_pos_iff.1 this) c
theorem weigh_busy (o : y.Ok) {t i x c j ζ u} {s : Shape} (hs : s.blocks = y.blocks) (e : y.weigh t i x = some (c, j, ζ)) (h : ArePiles u c) : Busy s c := by
  simp only [Book.weigh, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨k, e1, f, e2, p, ⟨p₀, e3, e4⟩, a₀, e5, a, e6, b, e7, g, e8, rfl, -⟩ := e
  have l4 := more_length (f := fun g => g.outer * g.inner) (fun _ _ _ => by simp [Grid.weigh, Nat.mul_comm]) _ _ _ e4
  have l6 := more_length (f := (·.rights.flatten.length)) (fun _ _ _ => by simp [Star.weigh]) _ _ _ e6
  rw [drawn_length o.rows.2.2.1 e3] at l4
  rw [drawn_length o.rows.2.2.2.1 e5] at l6
  intro i hi
  rw [hs, blocks_nil y hi]
  interval_cases i
  exacts [ended_nil h.1 (drawn_length o.rows.1 e1), ended_nil h.2.1 (drawn_length o.rows.2.1 e2), ended_nil h.2.2.1 l4, ended_nil h.2.2.2.1 l6,
    ended_nil h.2.2.2.2.1 (drawn_length o.rows.2.2.2.2.1 e7), ended_nil h.2.2.2.2.2 (drawn_length o.rows.2.2.2.2.2 e8)]
theorem next_busy {C : Checks R} {p : Check.Parts R} {b : ℕ} (hb : 0 < b) (h : p.xw ≠ []) (kept z) : (p.next C b false kept z).xw ≠ [] := by
  have := List.length_pos_iff.2 h
  have : 0 < upto p.xw.length b := Nat.div_pos (by omega) hb
  rw [← List.length_pos_iff]
  simp [Check.Parts.next, Check.Parts.size, Check.Parts.far, this]

end Refine.SeedEngineFirm.Proof.Account
