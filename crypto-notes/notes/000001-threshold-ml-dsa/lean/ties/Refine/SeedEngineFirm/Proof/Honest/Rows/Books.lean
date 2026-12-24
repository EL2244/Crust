import Refine.SeedEngineFirm.Proof.Honest.Rows.Cat
import Refine.SeedEngineFirm.Proof.Honest.Rows.Seen
/-! # Books of one shape whose sum is zero -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book Grid Star)
variable {a b : Book} {s : List Fs}

theorem map_of_rel {α β γ : Type} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') {f : α → γ} {g : β → γ}
    (e : ∀ x y, r x y → f x = g y) : l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons c _ ih => rw [List.map_cons, List.map_cons, e _ _ c, ih]
theorem rel_of_map {α γ : Type} {l l' : List α} {f : α → γ} (e : l.map f = l'.map f) {φ : α → α → α} {r : α → α → Prop}
    (h : ∀ x ∈ l, ∀ y ∈ l', φ x y ∈ List.zipWith φ l l' → f x = f y → r x y) : List.Forall₂ r l l' := by
  induction l generalizing l' with
  | nil => obtain rfl := List.map_eq_nil_iff.1 e.symm; exact .nil
  | cons x l ih =>
    obtain _ | ⟨y, l'⟩ := l'
    · cases e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    exact .cons (h x (by simp) y (by simp) (by simp) e1) (ih e2 fun u hu v hv m => h u (by simp [hu]) v (by simp [hv]) (by simp [m]))
theorem mem_zip_rel {α : Type} {r : α → α → Prop} {l l' : List α} (h : List.Forall₂ r l l') {φ : α → α → α} {z} (m : z ∈ List.zipWith φ l l') :
    ∃ x y, r x y ∧ z = φ x y := by
  induction h with
  | nil => cases m
  | cons c _ ih => exact (List.mem_cons.1 m).elim (⟨_, _, c, ·⟩) ih
theorem left_rel {α : Type} {r : α → α → Prop} {l l' : List α} (h : List.Forall₂ r l l') : (∀ x ∈ l, ∃ y, r x y) ∧ ∀ y ∈ l', ∃ x, r x y := by
  induction h with
  | nil => simp
  | cons c _ ih => exact ⟨List.forall_mem_cons.2 ⟨⟨_, c⟩, ih.1⟩, List.forall_mem_cons.2 ⟨⟨_, c⟩, ih.2⟩⟩
/-- The rules on a star but for its size. -/
def StarFine (s : Star) : Prop := Degree s.m ∧ 0 < s.lin.length ∧ (∀ r ∈ s.rights, 0 < r.length ∧ 256 ∣ r.length) ∧
  ∀ a ∈ s.lefts, a.1 + 256 ≤ s.m * s.lin.length ∧ a.2.1 < s.rights.length ∧ a.2.2.length = (s.rights.getD a.2.1 []).length
/-- Two stars or grids of one shape whose sum is zero. -/
def Stars (x y : Star) : Prop := (StarFine x ∧ StarFine y) ∧ (x.m = y.m ∧ x.lin.length = y.lin.length ∧
  x.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)) = y.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)) ∧
  x.rights.map (·.length) = y.rights.map (·.length)) ∧ ∀ p < x.lin.length, (x.add y).value p = 0
def Grids (s : List Fs) (g h : Grid) : Prop := (g.Ok s.length ∧ h.Ok s.length) ∧
  ([g.outer, g.rows, g.cols, g.inner], g.ends, g.reads) = ([h.outer, h.rows, h.cols, h.inner], h.ends, h.reads) ∧ ∀ v ∈ ((g.add h).enter s).values, v = 0
/-- The terms that inputs give to rows modulo p. -/
def spentOf (l : List (ℕ × ℕ × Fs)) (s : List Fs) : List (ℕ × P26) := l.map fun a => (a.1, inP (s.getD a.2.1 0 * a.2.2))
/-- The books a and b have one shape, s are the inner values modulo p of their sum, and the sum is zero. -/
structure Pair (a b : Book) (s : List Fs) : Prop where
  short : s = (a.add b).shortInner ∧ s.length = a.shorts ∧ a.shorts = b.shorts ∧ a.spent = b.spent ∧ ∀ e ∈ a.spent, e.2.1 < s.length
  k : Good a.k b.k []
  f : Good a.f b.f []
  p : Good a.p b.p (spentOf a.spent s)
  two : Good a.a b.a []
  b' : Good a.b b.b []
  g : Good a.g b.g []
  stars : List.Forall₂ Stars a.stars b.stars
  grids : List.Forall₂ (Grids s) a.grids b.grids
theorem grid_lengths {g h : Grid} {n m} (a : g.Ok n) (b : h.Ok m)
    (e : ([g.outer, g.rows, g.cols, g.inner], g.ends, g.reads) = ([h.outer, h.rows, h.cols, h.inner], h.ends, h.reads)) :
    g.lin.length = h.lin.length ∧ g.left.length = h.left.length ∧ g.right.length = h.right.length := by
  simp only [Prod.mk.injEq, List.cons.injEq] at e
  obtain ⟨⟨e1, e2, e3, e4, -⟩, -⟩ := e
  rw [a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, e1, e2, e3, e4]
  exact ⟨rfl, rfl, rfl⟩
theorem fine_of {R : Type} {r : Rows R} (h : r.Ok) (c : r.Closed) : Fine r := ⟨⟨h.1, h.2.1, h.2.2.2.1, c⟩, h.2.2.2.2⟩
theorem ok_of {R : Type} {r : Rows R} (h : Fine r) (c : r.lin.length + r.left.length + r.inputs.length < cap) : r.Ok := ⟨h.1.1, h.1.2.1, c, h.1.2.2.1, h.2⟩
theorem bump_spent (y : Book) (s : List Fs) (e) : (y.enter s e).p = (bump y.p (spentOf y.spent s)).enter e.p := by
  rw [bump, spentOf, List.foldl_map]; rfl
theorem pair_of (h : Clear a b) : ∃ s, Pair a b s := by
  obtain ⟨A, A', B, B', ⟨sh, sm, si⟩, z⟩ := h
  simp only [Book.shape, Prod.mk.injEq, List.cons.injEq] at sh si
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := sh
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := z
  have gr : List.Forall₂ (fun g h => (g.Ok a.shorts ∧ h.Ok a.shorts) ∧ _ ∧ g.add h ∈ List.zipWith Grid.add a.grids b.grids) a.grids b.grids :=
    rel_of_map s5 fun x hx y hy m e => ⟨⟨A.parts.2.1 x hx, s1 ▸ B.parts.2.1 y hy⟩, e, m⟩
  have len : (a.add b).shortInner.length = a.shorts := by
    refine List.foldlRecOn (motive := fun l : List Fs => l.length = a.shorts) _ _ List.length_replicate fun l q g hg => ?_
    obtain ⟨x, y, ⟨o, e, -⟩, rfl⟩ := mem_zip_rel gr hg
    cases c : (x.add y).ends with
    | none => exact q
    | some n =>
      have := o.1.2.2.2.2.2.2.1 n c
      have := (grid_lengths o.1 o.2 e).1
      simp [Grid.values, Grid.add, q]; omega
  refine ⟨_, ⟨rfl, len, s1, s2, fun e he => len ▸ (A.parts.2.2 e he).2⟩,
    ⟨⟨fine_of A.rows.1 A'.1, fine_of B.rows.1 B'.1⟩, ⟨s3.1, si.1⟩, nofun, z1⟩,
    ⟨⟨fine_of A.rows.2.1 A'.2.1, fine_of B.rows.2.1 B'.2.1⟩, ⟨s3.2.1, si.2.1⟩, nofun, z2⟩,
    ⟨⟨fine_of A.rows.2.2.1 A'.2.2.1, fine_of B.rows.2.2.1 B'.2.2.1⟩, ⟨s3.2.2.1, si.2.2.1⟩, fun e he => ?_, ?_⟩,
    ⟨⟨fine_of A.rows.2.2.2.1 A'.2.2.2.1, fine_of B.rows.2.2.2.1 B'.2.2.2.1⟩, ⟨s3.2.2.2.1, si.2.2.2.1⟩, nofun, z4⟩,
    ⟨⟨fine_of A.rows.2.2.2.2.1 A'.2.2.2.2.1, fine_of B.rows.2.2.2.2.1 B'.2.2.2.2.1⟩, ⟨s3.2.2.2.2.1, si.2.2.2.2.1⟩, nofun, z5⟩,
    ⟨⟨fine_of A.rows.2.2.2.2.2 A'.2.2.2.2.2, fine_of B.rows.2.2.2.2.2 B'.2.2.2.2.2⟩, ⟨s3.2.2.2.2.2.1, si.2.2.2.2.2.1⟩, nofun, z6⟩, ?_,
    gr.imp fun g h c => ⟨len ▸ c.1, c.2.1, z8 _ (List.mem_map_of_mem c.2.2)⟩⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    exact (A.parts.2.2 u hu).1
  · exact (bump_spent (a.add b) _ _ ▸ z3 :)
  · have both : a.stars.map (fun s => (s.m, s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length))) =
        b.stars.map fun s => (s.m, s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length)) := by
      have := congrArg₂ List.zip sm s4
      rwa [List.zip_map', List.zip_map'] at this
    refine rel_of_map both (φ := Star.add) fun x hx y hy m e => ?_
    obtain ⟨a1, a2, -, a3⟩ := A.parts.1 x hx
    obtain ⟨b1, b2, -, b3⟩ := B.parts.1 y hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    have pos := degree_pos a1
    rw [← e1] at e2 e3 e4
    have l := Nat.eq_of_mul_eq_mul_left pos e2
    refine ⟨⟨⟨a1, a2, a3⟩, b1, b2, b3⟩, ⟨e1, l, ?_, ?_⟩, fun p hp => z7 _ m p (by simp [Star.add]; omega)⟩
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ pos] using congrArg (List.map fun u : ℕ × ℕ × ℕ => (u.1, u.2.1, u.2.2 / x.m)) e3
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ pos] using congrArg (List.map (· / x.m)) e4
theorem star_ok {x : Star} (h : StarFine x) (c : (x.lefts.map (·.2.2.length)).sum < cap) : x.Ok := by
  refine ⟨h.1, h.2.1, lt_of_le_of_lt ?_ c, h.2.2⟩
  rw [← List.length_map (f := (·.2.2.length))]
  refine List.length_le_sum_of_one_le _ fun n hn => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
  obtain ⟨-, a, e⟩ := h.2.2.2 u hu
  rw [e, List.getD_eq_getElem _ _ a]
  exact (h.2.2.1 _ (List.getElem_mem a)).1
theorem book_ok {y : Book} (c : entries y < cap) (r : Fine y.k ∧ Fine y.f ∧ Fine y.p ∧ Fine y.a ∧ Fine y.b ∧ Fine y.g) (st : ∀ x ∈ y.stars, StarFine x)
    (g : ∀ x ∈ y.grids, x.Ok y.shorts) (sp : ∀ e ∈ y.spent, e.1 < y.p.lin.length ∧ e.2.1 < y.shorts) : y.Ok ∧ y.Closed := by
  have c' := c
  simp only [entries, Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at c'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
  exact ⟨⟨⟨ok_of r1 (by omega), ok_of r2 (by omega), ok_of r3 (by omega), ok_of r4 (by omega), ok_of r5 (by omega), ok_of r6 (by omega)⟩,
    ⟨fun x hx => star_ok (st x hx) (lt_of_le_of_lt (List.single_le_sum (by simp) _
      (List.mem_map_of_mem (f := fun s : Star => (s.lefts.map (·.2.2.length)).sum) hx)) (by omega)), g, sp⟩, c⟩,
    r1.1.2.2.2, r2.1.2.2.2, r3.1.2.2.2, r4.1.2.2.2, r5.1.2.2.2, r6.1.2.2.2⟩
theorem Good.lengths {R : Type} [CommRing R] {r t : Rows R} {sp} (h : Good r t sp) : r.lin.length = t.lin.length ∧ r.left.length = t.left.length :=
  let ⟨a, b, _⟩ := same_lengths h.fine.1 h.fine.2 h.same.1; ⟨a, b⟩
theorem Pair.clear (h : Pair a b s) (ca : entries a < cap) (cb : entries b < cap) : Clear a b := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.short
  have sp (e) (he : e ∈ a.spent) : e.1 < a.p.lin.length := h.p.more _ (List.mem_map_of_mem he)
  have A := book_ok ca ⟨h.k.fine.1, h.f.fine.1, h.p.fine.1, h.two.fine.1, h.b'.fine.1, h.g.fine.1⟩
    (fun x hx => let ⟨_, c⟩ := (left_rel h.stars).1 x hx; c.1.1) (fun x hx => let ⟨_, c⟩ := (left_rel h.grids).1 x hx; s2 ▸ c.1.1)
    fun e he => ⟨sp e he, s2 ▸ s5 e he⟩
  have B := book_ok cb ⟨h.k.fine.2, h.f.fine.2, h.p.fine.2, h.two.fine.2, h.b'.fine.2, h.g.fine.2⟩
    (fun x hx => let ⟨_, c⟩ := (left_rel h.stars).2 x hx; c.1.2) (fun x hx => let ⟨_, c⟩ := (left_rel h.grids).2 x hx; s3 ▸ s2 ▸ c.1.2)
    fun e he => ⟨h.p.lengths.1 ▸ sp e (s4 ▸ he), s3 ▸ s2 ▸ s5 e (s4 ▸ he)⟩
  refine ⟨A.1, A.2, B.1, B.2, ⟨?_, map_of_rel h.stars fun _ _ c => c.2.1.1, ?_⟩, h.k.nil, h.f.nil, ?_, h.two.nil, h.b'.nil, h.g.nil, fun z hz p hp => ?_,
    fun z hz => ?_⟩
  · have g1 := map_of_rel h.grids (f := (·.lin.length)) (g := (·.lin.length)) fun _ _ c => (grid_lengths c.1.1 c.1.2 c.2.1).1
    have g2 := map_of_rel h.grids (f := fun g => g.outer * g.inner) (g := fun g => g.outer * g.inner) fun _ _ c => by
      have := c.2.1; simp only [Prod.mk.injEq, List.cons.injEq] at this; rw [this.1.1, this.1.2.2.2.1]
    have g3 := map_of_rel h.grids fun _ _ c => c.2.1
    have t1 := map_of_rel h.stars (f := (·.lin.length)) (g := (·.lin.length)) fun _ _ c => c.2.1.2.1
    have t2 := map_of_rel h.stars (f := (·.rights.flatten.length)) (g := (·.rights.flatten.length)) fun _ _ c => by
      rw [List.length_flatten, List.length_flatten]; exact congrArg _ c.2.1.2.2.2
    have t3 := map_of_rel h.stars
      (f := fun s => (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length)))
      (g := fun s => (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length))) fun x y c => by
      obtain ⟨-, ⟨e1, e2, e3, e4⟩, -⟩ := c
      have q3 := congrArg (List.map fun u : ℕ × ℕ × ℕ => (u.1, u.2.1, y.m * u.2.2)) e3
      have q4 := congrArg (List.map (y.m * ·)) e4
      simp only [List.map_map, Function.comp_def] at q3 q4
      rw [e1, e2, q3, q4]
    simp only [Book.shape, Book.sizes, g1, g2, g3, t1, t2, t3, s3, s4, h.k.same, h.f.same, h.p.same, h.two.same, h.b'.same, h.g.same,
      h.k.lengths, h.f.lengths, h.p.lengths, h.two.lengths, h.b'.lengths, h.g.lengths]
  · simp only [h.k.same, h.f.same, h.p.same, h.two.same, h.b'.same, h.g.same]
  · exact (bump_spent (a.add b) _ _).symm ▸ s1 ▸ h.p.nil
  · obtain ⟨x, y, c, rfl⟩ := mem_zip_rel h.stars hz
    exact c.2.2 p (by simp [Star.add] at hp; omega)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x, y, c, rfl⟩ := mem_zip_rel h.grids hu
    exact s1 ▸ c.2.2

/-! ## Further rows -/
theorem Grids.more {g h : Grid} (c : Grids s g h) (t : List Fs) : Grids (s ++ t) g h := by
  have ok {g : Grid} (o : g.Ok s.length) : g.Ok (s ++ t).length := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := o
    exact ⟨a1, a2, a3, a4, a5, a6, fun n hn => (a7 n hn).trans (by simp), fun n hn => (a8 n hn).trans (by simp)⟩
  refine ⟨⟨ok c.1.1, ok c.1.2⟩, c.2.1, ?_⟩
  obtain ⟨l1, -, l2⟩ := grid_lengths c.1.1 c.1.2 c.2.1
  have : (g.add h).enter (s ++ t) = (g.add h).enter s := by
    unfold Grid.enter
    congr 1
    · refine elim_congr fun n hn => List.ext_getElem ?_ fun i h1 _ => ?_ <;> have := c.1.1.2.2.2.2.2.2.2 n hn
      · simp [Grid.add]; omega
      · simp only [Grid.add, List.length_take, List.length_zipWith] at h1
        simp [List.getElem_append_left (show n + i < s.length by omega)]
    · refine elim_congr fun n hn => List.ext_getElem ?_ fun i h1 _ => ?_ <;> have := c.1.1.2.2.2.2.2.2.1 n hn
      · simp [Grid.add]; omega
      · simp only [Grid.add, List.length_zipWith] at h1
        simp [List.getElem_append_left (show n + i < s.length by omega)]
  rw [this]; exact c.2.2
/-- A further grid, with the inputs t that it makes. -/
theorem Pair.grid (h : Pair a b s) {g g' : Grid} {t : List Fs} (c : Grids (s ++ t) g g')
    (e : g.ends = none ∧ t = [] ∨ g.ends = some a.shorts ∧ t = (g.add g').values) :
    Pair { a with grids := a.grids ++ [g], shorts := a.shorts + t.length } { b with grids := b.grids ++ [g'], shorts := b.shorts + t.length } (s ++ t) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.short
  refine ⟨⟨?_, by simp [s2], by simp [s3], s4, fun e he => (s5 e he).trans_le (by simp)⟩, h.k, h.f, ?_, h.two, h.b', h.g, h.stars,
    List.rel_append (h.grids.imp fun _ _ c => c.more t) (.cons c .nil)⟩
  · have gen (l : List Grid) (hl : ∀ x ∈ l, ∀ n ∈ x.ends, n + x.lin.length ≤ a.shorts) (u z : List Fs) (hu : u.length = a.shorts) :
        l.foldl (fun l g => g.ends.elim l fun a => l.take a ++ g.values ++ l.drop (a + g.lin.length)) (u ++ z) =
          l.foldl (fun l g => g.ends.elim l fun a => l.take a ++ g.values ++ l.drop (a + g.lin.length)) u ++ z := by
      induction l generalizing u with
      | nil => rfl
      | cons x l ih =>
        rw [List.foldl_cons, List.foldl_cons, ← ih (fun y hy => hl y (by simp [hy]))] <;> cases c : x.ends <;> simp only [Option.elim]
        · have := hl x (by simp) _ c
          rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.append_assoc _ _ z]
        · exact hu
        · have := hl x (by simp) _ c
          simp [Grid.values, hu]; omega
    simp only [Book.shortInner, Book.add, List.zipWith_append h.grids.length_eq, List.foldl_append, List.replicate_add] at s1 ⊢
    rw [gen _ (fun x hx n hn => ?_) _ _ List.length_replicate, ← s1]
    · rcases e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [Grid.add, e, ← s2, Grid.values]
    · obtain ⟨u, v, c, rfl⟩ := mem_zip_rel h.grids hx
      exact le_trans (by simp [Grid.add]) (s2 ▸ c.1.1.2.2.2.2.2.2.1 n hn)
  · rw [show spentOf a.spent (s ++ t) = spentOf a.spent s from List.map_congr_left fun e he => by
      simp [List.getElem?_append_left (s5 e he)]]
    exact h.p
theorem Pair.star (h : Pair a b s) {x y : Star} (c : Stars x y) : Pair { a with stars := a.stars ++ [x] } { b with stars := b.stars ++ [y] } s :=
  ⟨h.short, h.k, h.f, h.p, h.two, h.b', h.g, List.rel_append h.stars (.cons c .nil), h.grids⟩
/-- Further rows modulo p, with the inputs that join them. -/
theorem Pair.spend (h : Pair a b s) {t u : Rows P26} {l : List (ℕ × ℕ × Fs)} (c : Good t u (spentOf l s)) (hl : ∀ e ∈ l, e.2.1 < s.length) :
    Pair { a with p := cat a.p t, spent := a.spent ++ l.map fun e => (a.p.lin.length + e.1, e.2) }
      { b with p := cat b.p u, spent := b.spent ++ l.map fun e => (b.p.lin.length + e.1, e.2) } s := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.short
  refine ⟨⟨s1, s2, s3, by rw [s4, h.p.lengths.1], fun e he => ?_⟩, h.k, h.f, ?_, h.two, h.b', h.g, h.stars, h.grids⟩
  · rcases List.mem_append.1 he with he | he
    · exact s5 e he
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
      exact hl v hv
  · simpa [spentOf, Function.comp_def] using h.p.cat c

end Refine.SeedEngineFirm.Honest.Rows
