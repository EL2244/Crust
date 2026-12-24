import Refine.SeedEngineFirm.Proof.Honest.Account.Codes
import Refine.SeedEngineFirm.Proof.Account.Books
/-! # Books of one shape -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account
variable {ι α β R : Type} [CommRing R] {y z : Book}

theorem rel_of_map {a b : List α} {f : α → β} (h : a.map f = b.map f) : List.Forall₂ (fun x y => x ∈ a ∧ y ∈ b ∧ f x = f y) a b :=
  List.forall₂_iff_get.2 ⟨by simpa using congrArg List.length h, fun i h1 h2 => ⟨List.get_mem .., List.get_mem .., by
    simpa [h1, h2] using congrArg (·[i]?) h⟩⟩
theorem same_rows {r u : Rows R} (o : r.Ok) (o' : u.Ok) (c : r.Closed) (c' : u.Closed) (e : r.ends = u.ends) (i : r.inputs = u.inputs) : SameRows r u := by
  have l : u.lin.length = r.lin.length := by rw [← o.1, ← o'.1, e]
  have k : u.left.length = r.left.length := by rw [← c, ← c', Rows.start, Rows.start, l, e]
  exact ⟨l, k, by rw [← o.2.1, ← o'.2.1, k], e.symm, i.symm⟩
theorem same_of (o : y.Ok) (o' : z.Ok) (c : y.Closed) (c' : z.Closed) (e : SameShape y z) : Same y z := by
  obtain ⟨e, m, i⟩ := e
  simp only [Book.shape, Prod.mk.injEq, List.cons.injEq] at e i
  obtain ⟨-, s1, s2, ⟨e1, e2, e3, e4, e5, e6, -⟩, e7, e8⟩ := e
  obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := i
  refine ⟨⟨same_rows o.rows.1 o'.rows.1 c.1 c'.1 e1 i1, same_rows o.rows.2.1 o'.rows.2.1 c.2.1 c'.2.1 e2 i2,
    same_rows o.rows.2.2.1 o'.rows.2.2.1 c.2.2.1 c'.2.2.1 e3 i3, same_rows o.rows.2.2.2.1 o'.rows.2.2.2.1 c.2.2.2.1 c'.2.2.2.1 e4 i4,
    same_rows o.rows.2.2.2.2.1 o'.rows.2.2.2.2.1 c.2.2.2.2.1 c'.2.2.2.2.1 e5 i5,
    same_rows o.rows.2.2.2.2.2 o'.rows.2.2.2.2.2 c.2.2.2.2.2 c'.2.2.2.2.2 e6 i6⟩, ⟨?_, (rel_of_map e8).imp ?_⟩, s1.symm, s2.symm⟩
  · have := congrArg₂ List.zip m e7
    simp only [List.zip_map'] at this
    refine (rel_of_map this).imp ?_
    rintro s u ⟨hs, -, c⟩
    have p := degree_pos (o.parts.1 s hs).1
    simp only [Prod.mk.injEq] at c
    obtain ⟨e, c⟩ := c
    simp only [← e, Nat.mul_right_inj p.ne'] at c
    refine ⟨e.symm, c.1.symm, ?_, ?_⟩
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ p] using congrArg (List.map fun a : ℕ × ℕ × ℕ => (a.1, a.2.1, a.2.2 / s.m)) c.2.1.symm
    · simpa [Function.comp_def, Nat.mul_div_cancel_left _ p] using congrArg (List.map (· / s.m)) c.2.2.symm
  · rintro g u ⟨hg, hu, c⟩
    obtain ⟨-, -, -, a1, a2, a3, -⟩ := o.parts.2.1 g hg
    obtain ⟨-, -, -, b1, b2, b3, -⟩ := o'.parts.2.1 u hu
    simp only [Prod.mk.injEq, List.cons.injEq] at c
    obtain ⟨⟨c1, c2, c3, c4, -⟩, c5, c6⟩ := c
    exact ⟨⟨c1.symm, c2.symm, c3.symm, c4.symm, c5.symm, c6.symm⟩, by simp [*], by simp [*], by simp [*]⟩
theorem same_dims (h : Same y z) : dims z = dims y := by
  obtain ⟨a, b, c, d, e, f⟩ := h.rows
  simp only [dims, a.1, b.1, c.1, d.1, e.1, f.1, map_same h.parts.2 (f := fun g => g.rows * g.outer) fun _ _ c => by rw [c.1.1, c.1.2.1],
    map_same h.parts.1 (f := fun s => 1 + upto s.lin.length 256) fun _ _ c => by rw [c.2.1]]
theorem same_shape (h : Same y z) : shapeOf z = shapeOf y := by simp only [shapeOf, Book.blocks, h.sizes, h.rest.1]
theorem Shaped.same {s} (hs : Shaped s y) (h : Same y z) : Shaped s z := by simpa only [Shaped, Book.blocks, h.sizes, h.rest.1] using hs
theorem Shaped.inputs {s} (hs : Shaped s y) : s.inputs[0]! = y.shorts ∧
    Both (fun _ i r _ => r.inputs.length = s.inputs[1 + i]!) (rowsOf y) (rowsOf y) := by
  rw [hs.2.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Two books and their sum -/
def sums : Six fun R => (Tri → R) → Prop := ⟨Adds, Adds, Adds, Adds, Adds, Adds⟩
theorem modsSum : Mods Adds sums := ⟨linAdds, ⟨linAdds, linAdds, linAdds, linAdds, linAdds, linAdds⟩, fun a h => by
  simp only [sums, Adds, inP] at h ⊢; rw [h, map_add]⟩
instance : Nonempty Tri := ⟨.one⟩
theorem rows_sum {r : Tri → Rows R} (h : SameRows (r .one) (r .two)) (e : r .sum = (r .one).add (r .two)) : RowsIn Adds r :=
  ⟨⟨_, _, fun l => by cases l; exacts [⟨rfl, rfl⟩, h.2.2.2, e ▸ ⟨rfl, rfl⟩]⟩, .adds h.1.symm (e ▸ rfl), .adds h.2.1.symm (e ▸ rfl), .adds h.2.2.1.symm (e ▸ rfl)⟩
theorem book_sum (h : Same y z) : BookIn Adds sums (Tri.of y z (y.add z)) := by
  obtain ⟨a, b, c, d, e, f⟩ := h.rows
  refine ⟨⟨rows_sum a rfl, rows_sum b rfl, rows_sum c rfl, rows_sum d rfl, rows_sum e rfl, rows_sum f rfl⟩, .three h.parts.1 rfl fun s h e => ?_,
    .three h.parts.2 rfl fun g h e => ?_, y.spent, fun l => by cases l; exacts [rfl, h.rest.2, rfl]⟩
  · refine ⟨⟨_, fun l => by cases l; exacts [rfl, h.1, e ▸ rfl]⟩, .adds h.2.1.symm (e ▸ rfl), .three (rel_of_map h.2.2.1.symm) (congrArg Star.lefts e) fun a c e => ?_,
      .three (rel_of_map h.2.2.2.symm) (congrArg Star.rights e) fun a c e => .adds c.2.2 e⟩
    simp only [Prod.mk.injEq] at c
    exact ⟨⟨_, _, fun l => by cases l; exacts [⟨rfl, rfl⟩, ⟨c.2.2.1.symm, c.2.2.2.1.symm⟩, e ▸ ⟨rfl, rfl⟩]⟩, .adds c.2.2.2.2 (e ▸ rfl)⟩
  · exact ⟨⟨_, _, _, _, _, _, fun l => by cases l; exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h.1, e ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]⟩,
      .adds h.2.2.2.symm (e ▸ rfl), .adds h.2.1.symm (e ▸ rfl), .adds h.2.2.1.symm (e ▸ rfl)⟩
theorem same_sum (h : Same y z) : Same y (y.add z) := by
  have one {R : Type} [CommRing R] {r u : Rows R} (h : SameRows r u) : SameRows r (r.add u) := by simp [SameRows, Rows.add, h.1, h.2.1, h.2.2.1]
  have zip {α : Type} {S : α → α → Prop} {f : α → α → α} {a b} (h : List.Forall₂ S a b) (e : ∀ x y, S x y → S x (f x y)) :
      List.Forall₂ S a (List.zipWith f a b) := by induction h <;> simp [*]
  obtain ⟨a, b, c, d, e, f⟩ := h.rows
  refine ⟨⟨one a, one b, one c, one d, one e, one f⟩, ⟨zip h.parts.1 fun s u c => ⟨rfl, by simp [Star.add, c.2.1], zip_map (fun x y e => ?_) c.2.2.1.symm,
    zip_map (fun x y e => by simp [e]) c.2.2.2.symm⟩, zip h.parts.2 fun g u c => ?_⟩, rfl, rfl⟩
  · simp only [Prod.mk.injEq] at e
    simp [e.2.2]
  · simp [SameGrid, Grid.add, c.2]

/-! ## Books whose cells lie in families -/
/-- Lists of one length. -/
abbrev Even (y : ι → List α) : Prop := Each (fun _ => True) y
theorem even {y : ι → List R} {n} (h : ∀ l, (y l).length = n) : Even y := .of_getD n 0 h fun _ _ => trivial
theorem Each.of_map {y : ι → List α} {y₀ : List α} {f : α → β} (h : ∀ l, (y l).map f = y₀.map f) : Each (fun a => ∃ b, ∀ l, f (a l) = b) y :=
  (Each.of_rel (T := fun a b => f b = f a) fun l => (rel_of_map (h l).symm).imp fun _ _ c => c.2.2.symm).mono fun _ ⟨_, _, e⟩ => ⟨_, e⟩
theorem Each.lift {P : (ι → R) → Prop} {y : ι → List R} (h : Even y) (e : ∀ i, P fun l => (y l).getD i 0) : Each P y :=
  let ⟨n, hn⟩ := h.length; .of_getD n 0 hn fun i _ => e i
theorem Each.split {P : (ι → R) → Prop} {a b c : ι → List R} (h : Each P fun l => a l ++ b l ++ c l) (ha : Even a) (hb : Even b) :
    Each P a ∧ Each P b ∧ Each P c := by
  obtain ⟨n, hn⟩ := (ha.append hb).length
  obtain ⟨m, hm⟩ := ha.length
  have := h.of_append hn
  exact ⟨(this.1.of_append hm).1, (this.1.of_append hm).2, this.2⟩
theorem rows_even {r₀ : Rows R} {r : ι → Rows R} (h : ∀ l, SameRows r₀ (r l)) : Even fun l => (r l).lin ++ (r l).left ++ (r l).right :=
  ((even fun l => (h l).1).append (even fun l => (h l).2.1)).append (even fun l => (h l).2.2.1)
theorem rows_in {M : (ι → R) → Prop} {r₀ : Rows R} {r : ι → Rows R} (h : ∀ l, SameRows r₀ (r l))
    (e : Each M fun l => (r l).lin ++ (r l).left ++ (r l).right) : RowsIn M r :=
  ⟨⟨_, _, fun l => (h l).2.2.2⟩, e.split (even fun l => (h l).1) (even fun l => (h l).2.1)⟩
theorem book_in {S : (ι → Fs) → Prop} {M : Six fun R => (ι → R) → Prop} {y : ι → Book} (h : ∀ l, Same z (y l))
    (hs : ∀ n, S fun l => ((cells (y l)).getD 3 (.K, .none)).2.ss.getD n 0)
    (hm : Both (fun C i M _ => ∀ n, M fun l => (C.values ((cells (y l)).getD (if i < 3 then i else i + 1) (.K, .none)).2).getD n 0) M M) : BookIn S M y := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm
  simp only [cells, fieldL, Nat.reduceAdd, Nat.reduceLT, if_false, List.getD_cons_succ, List.getD_cons_zero, Vec.ls_two] at a4 a5
  have G := (Each.of_rel fun l => (h l).parts.2).mono (Q := GridIn fun _ => True) fun g ⟨_, _, c⟩ =>
    ⟨⟨_, _, _, _, _, _, fun l => (c l).1⟩, even fun l => (c l).2.2.2, even fun l => (c l).2.1, even fun l => (c l).2.2.1⟩
  have T := (Each.of_rel fun l => (h l).parts.1).mono (Q := StarIn fun _ => True) fun s ⟨_, _, c⟩ => by
    exact ⟨⟨_, fun l => (c l).1⟩, even fun l => (c l).2.1, (Each.of_map fun l => (c l).2.2.1).mono fun a ⟨b, e⟩ =>
      ⟨⟨b.1, b.2.1, fun l => e l ▸ ⟨rfl, rfl⟩⟩, even (n := b.2.2) fun l => e l ▸ rfl⟩, (Each.of_map fun l => (c l).2.2.2).mono fun a ⟨_, e⟩ => even e⟩
  have g (g : ι → Grid) (h : GridIn (fun _ => True) g) : Even fun l => (g l).lin ++ (g l).left ++ (g l).right := (h.2.1.append h.2.2.1).append h.2.2.2
  have lefts {s : ι → Star} (h : StarIn (fun _ => True) s) : Even fun l => (s l).lefts.flatMap (·.2.2) := h.2.2.1.flatMap fun _ c => c.2
  have t (s : ι → Star) (h : StarIn (fun _ => True) s) : Even fun l => (s l).lin ++ (s l).lefts.flatMap (·.2.2) ++ (s l).rights.flatten :=
    (h.2.1.append (lefts h)).append (by simpa only [List.flatMap_id'] using h.2.2.2.flatMap (f := fun _ a => a) fun _ c => c)
  have ra := rows_even fun l => (h l).rows.2.2.2.1
  obtain ⟨n, hn⟩ := ra.length
  have A := ((ra.append (T.flatMap t)).lift a4).of_append hn
  refine ⟨⟨rows_in (fun l => (h l).rows.1) ((rows_even fun l => (h l).rows.1).lift a1), rows_in (fun l => (h l).rows.2.1) ((rows_even fun l => (h l).rows.2.1).lift a2),
    rows_in (fun l => (h l).rows.2.2.1) ((rows_even fun l => (h l).rows.2.2.1).lift a3), rows_in (fun l => (h l).rows.2.2.2.1) A.1,
    rows_in (fun l => (h l).rows.2.2.2.2.1) ((rows_even fun l => (h l).rows.2.2.2.2.1).lift a5),
    rows_in (fun l => (h l).rows.2.2.2.2.2) ((rows_even fun l => (h l).rows.2.2.2.2.2).lift a6)⟩,
    (T.of_flatMap (fun s c => (t s c).length) A.2).mono fun s ⟨c, e⟩ => ?_,
    (G.of_flatMap (fun a c => (g a c).length) ((G.flatMap g).lift hs)).mono fun a ⟨c, e⟩ => ⟨c.1, e.split c.2.1 c.2.2.1⟩, _, fun l => (h l).rest.2⟩
  obtain ⟨e1, e2, e3⟩ := e.split c.2.1 (lefts c)
  simp only [← List.flatMap_id'] at e3
  exact ⟨c.1, e1, (c.2.2.1.of_flatMap (fun _ c => c.2.length) e2).mono fun _ c => ⟨c.1.1, c.2⟩,
    (c.2.2.2.of_flatMap (f := fun a => a) (fun _ c => c.length) e3).mono fun _ c => c.2⟩

end Refine.SeedEngineFirm.Honest.Account
