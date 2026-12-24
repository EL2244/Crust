import Refine.SeedEngineFirm.Statement.Sheet
import Refine.SeedEngineFirm.Proof.Prove.Grow
/-! # Books keep their rules while rows grow -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
variable {R T : Type} [CommRing R]

/-- The rules on rows but for their number. -/
def Fine (r : Rows R) : Prop := r.ends.length = r.lin.length ∧ r.left.length = r.right.length ∧
  (r.ends ++ [r.left.length]).Pairwise (· ≤ ·) ∧ ∀ a ∈ r.inputs, a.1 < r.lin.length ∧ a.2 < r.left.length
def size (r : Rows R) : ℕ := r.lin.length + r.left.length + r.inputs.length
/-- u keeps these rules, and has no fewer rows, products and inputs than r. -/
def Longer (r u : Rows R) : Prop := (Fine r → Fine u) ∧ r.lin.length ≤ u.lin.length ∧ size r ≤ size u
variable {r u v : Rows R}
theorem fine (h : r.Ok) : Fine r := ⟨h.1, h.2.1, h.2.2.2⟩
theorem Fine.ok (h : Fine r) (b : size r < cap) : r.Ok := ⟨h.1, h.2.1, b, h.2.2⟩
theorem Fine.room (h : Fine r) {n : ℕ} (b : size r + n < 2 ^ 56) : Prove.Room r n := ⟨b, h.1, h.2.1⟩
theorem Longer.refl (r : Rows R) : Longer r r := ⟨id, le_rfl, le_rfl⟩
theorem Longer.trans (h : Longer r u) (h' : Longer u v) : Longer r v := ⟨h'.1 ∘ h.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem longer_product (r : Rows R) (a b : R) : Longer r (r.product a b) := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, by simp [Rows.product, h2], ?_, fun c hc => ?_⟩, le_rfl, by simp [size, Rows.product]⟩
  · simp only [Rows.product, List.pairwise_append, List.length_append] at h3 ⊢
    exact ⟨h3.1, by simp, fun x hx y hy => (h3.2.2 x hx _ (List.mem_singleton_self _)).trans (by simp at hy; omega)⟩
  · have := h4 c hc
    simp only [Rows.product, List.length_append]; omega
theorem longer_row (r : Rows R) (a : R) : Longer r (r.row a) := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨by simp [Rows.row, h1], h2, ?_, fun c hc => ?_⟩, by simp [Rows.row], by simp [size, Rows.row]⟩
  · refine List.pairwise_append.2 ⟨h3, by simp, fun x hx y hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    rcases List.mem_append.1 hx with c | c
    exacts [(List.pairwise_append.1 h3).2.2 x c _ (by simp [Rows.row]), (List.mem_singleton.1 c).le]
  · have := h4 c hc
    simp only [Rows.row, List.length_append]; omega
theorem longer_fold {α : Type} {f : Rows R → α → Rows R} (h : ∀ r a, Longer r (f r a)) (l : List α) (r : Rows R) : Longer r (l.foldl f r) := by
  induction l generalizing r with
  | nil => exact .refl r
  | cons a l ih => exact (h r a).trans (ih _)
theorem longer_append (r : Rows R) (y) : Longer r (r.append y) := (longer_fold (fun r (p : R × R) => longer_product r p.1 p.2) _ r).trans (longer_row ..)
theorem longer_rows (r : Rows R) (l) : Longer r (rowsOn r l) := longer_fold longer_row l r
theorem closed_row (h : Fine r) (a : R) : (r.row a).Closed := by
  simp [Rows.Closed, Rows.start, Rows.row, List.getD_eq_getElem?_getD, ← h.1]
theorem closed_append (h : Fine r) (y) : (r.append y).Closed := closed_row ((longer_fold (fun r (p : R × R) => longer_product r p.1 p.2) _ r).1 h) _
theorem closed_fold {α : Type} {f : Rows R → α → Rows R} (h : ∀ r a, Longer r (f r a)) (c : ∀ r a, Fine r → (f r a).Closed) (l : List α)
    (hr : Fine r) (hc : r.Closed) : (l.foldl f r).Closed := by
  induction l generalizing r with
  | nil => exact hc
  | cons a l ih => exact ih ((h r a).1 hr) (c r a hr)
theorem closed_rows (hr : Fine r) (hc : r.Closed) (l) : (rowsOn r l).Closed := closed_fold longer_row (fun _ a h => closed_row h a) l hr hc
theorem size_rows (r : Rows R) (l) : size (rowsOn r l) = size r + l.length ∧ (rowsOn r l).lin.length = r.lin.length + l.length := by
  induction l generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih => have := ih (r.row a); simp only [rowsOn, List.foldl_cons, size, Rows.row, List.length_append, List.length_cons] at this ⊢; simp at this; omega
theorem size_products (r : Rows R) (l : List (R × R)) : size (l.foldl (fun r p => r.product p.1 p.2) r) = size r + l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp [size, Rows.product]; omega

/-- The rows of one ring in a book of the code and in its reading. -/
structure Shelf (C : Field R T) (get : check.prove.Book → check.prove.Rows T) (set : check.prove.Book → check.prove.Rows T → check.prove.Book)
    (see : Book → Rows R) (put : Book → Rows R → Book) : Prop where
  read : ∀ {b y}, IsBook b y → IsRows C (get b) (see y)
  write : ∀ {b y r u}, IsBook b y → IsRows C r u → IsBook (set b r) (put y u)
  lens : (∀ b r, get (set b r) = r) ∧ (∀ b r r', set (set b r) r' = set b r') ∧ (∀ b, set b (get b) = b) ∧
    (∀ y u, see (put y u) = u) ∧ (∀ y u u', put (put y u) u' = put y u') ∧ ∀ y, put y (see y) = y
  count : ∀ y u, entries (put y u) + size (see y) = entries y + size u ∧ size (see y) ≤ entries y
  parts : ∀ y u, (put y u).stars = y.stars ∧ (put y u).grids = y.grids ∧ (put y u).shorts = y.shorts ∧ (put y u).spent = y.spent
  ok : ∀ {y : Book}, y.Ok → (see y).Ok
  closed : ∀ {y : Book}, y.Closed → (see y).Closed
  keeps : ∀ {y : Book}, y.Ok → ∀ u : Rows R, u.Ok → (see y).lin.length ≤ u.lin.length → let z := put y u
    (z.k.Ok ∧ z.f.Ok ∧ z.p.Ok ∧ z.a.Ok ∧ z.b.Ok ∧ z.g.Ok) ∧
      (∀ s ∈ z.stars, s.Ok) ∧ (∀ g ∈ z.grids, g.Ok z.shorts) ∧ ∀ a ∈ z.spent, a.1 < z.p.lin.length ∧ a.2.1 < z.shorts
  closes : ∀ {y : Book}, y.Closed → ∀ u : Rows R, u.Closed → (put y u).Closed
theorem rows_two {m n : ℕ} {r y} : IsRows (fieldL m n) r y ↔ IsRows (overTwo n) r y := by
  unfold IsRows Field.Are; dsimp only [overTwo, fieldL]; rfl
theorem holds_two {m n : ℕ} {d y} : (fieldL m n).Holds d y ↔ (overTwo n).Holds d y := by
  unfold Field.Holds Field.Are; dsimp only [overTwo, fieldL]; rfl
theorem shelfK : Shelf fieldK (·.k) (fun b u => { b with k := u }) (·.k) fun y u => { y with k := u } where
  read h := h.rows.1
  write h hr := ⟨⟨hr, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.1
  closed h := h.1
  keeps h u hu le := ⟨⟨hu, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts⟩
  closes h u hu := ⟨hu, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem shelfF : Shelf fieldF (·.f) (fun b u => { b with f := u }) (·.f) fun y u => { y with f := u } where
  read h := h.rows.2.1
  write h hr := ⟨⟨h.rows.1, hr, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.2.1
  closed h := h.2.1
  keeps h u hu le := ⟨⟨h.rows.1, hu, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts⟩
  closes h u hu := ⟨h.1, hu, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem shelfP : Shelf fieldP (·.p) (fun b u => { b with p := u }) (·.p) fun y u => { y with p := u } where
  read h := h.rows.2.2.1
  write h hr := ⟨⟨h.rows.1, h.rows.2.1, hr, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.2.2.1
  closed h := h.2.2.1
  keeps h u hu le := ⟨⟨h.rows.1, h.rows.2.1, hu, h.rows.2.2.2.1, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts.1, h.parts.2.1,
    fun a ha => ⟨(h.parts.2.2 a ha).1.trans_le le, (h.parts.2.2 a ha).2⟩⟩
  closes h u hu := ⟨h.1, h.2.1, hu, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem shelfA (m : ℕ) : Shelf (fieldL m 17) (·.a) (fun b u => { b with a := u }) (·.a) fun y u => { y with a := u } where
  read h := rows_two.2 h.rows.2.2.2.1
  write h hr := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, rows_two.1 hr, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.2.2.2.1
  closed h := h.2.2.2.1
  keeps h u hu le := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, hu, h.rows.2.2.2.2.1, h.rows.2.2.2.2.2⟩, h.parts⟩
  closes h u hu := ⟨h.1, h.2.1, h.2.2.1, hu, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem shelfB : Shelf (overTwo 22) (·.b) (fun b u => { b with b := u }) (·.b) fun y u => { y with b := u } where
  read h := h.rows.2.2.2.2.1
  write h hr := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, hr, h.rows.2.2.2.2.2⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.2.2.2.2.1
  closed h := h.2.2.2.2.1
  keeps h u hu le := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, hu, h.rows.2.2.2.2.2⟩, h.parts⟩
  closes h u hu := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hu, h.2.2.2.2.2⟩
theorem shelfG : Shelf fieldG (·.g) (fun b u => { b with g := u }) (·.g) fun y u => { y with g := u } where
  read h := h.rows.2.2.2.2.2
  write h hr := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, hr⟩, h.parts, h.shorts⟩
  lens := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  count y u := by simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
  parts y u := ⟨rfl, rfl, rfl, rfl⟩
  ok h := h.rows.2.2.2.2.2
  closed h := h.2.2.2.2.2
  keeps h u hu le := ⟨⟨h.rows.1, h.rows.2.1, h.rows.2.2.1, h.rows.2.2.2.1, h.rows.2.2.2.2.1, hu⟩, h.parts⟩
  closes h u hu := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hu⟩

variable {C : Field R T} {get set see put} (S : Shelf C get set see put) {s : Sheet} {p : Page} {y : Book}
include S
theorem Shelf.grows (h : Longer (see y) u) : entries y ≤ entries (put y u) := by have := S.count y u; have := h.2.2; omega
theorem Shelf.fits (b : entries (put y u) < 2 ^ 30) : size u < 2 ^ 30 := by have := (S.count (put y u) u).2; rw [S.lens.2.2.2.1] at this; omega
theorem Shelf.good (h : y.Ok) (l : Longer (see y) u) (b : entries (put y u) < 2 ^ 30) : (put y u).Ok :=
  have := S.keeps h u ((l.1 (fine (S.ok h))).ok ((S.fits b).trans (by rw [cap_eq]; norm_num))) l.2.1
  ⟨this.1, this.2, b.trans (by rw [cap_eq]; norm_num)⟩
theorem Shelf.sheet (h : IsSheet s p) {r} (hr : IsRows C r u) (l : Longer (see p.book) u) (c : u.Closed) (b : entries (put p.book u) < 2 ^ 30) :
    IsSheet { s with book := set s.book r } { p with book := put p.book u } :=
  ⟨h.fixed, S.write h.book.1 hr, S.good h.book.2.1 l b, S.closes h.book.2.2.1 u c, (S.parts p.book u).1 ▸ h.book.2.2.2⟩
theorem Shelf.sheet' (h : IsSheet s p) {b} (hb : IsBook b (put p.book u)) (l : Longer (see p.book) u) (c : u.Closed)
    (e : entries (put p.book u) < 2 ^ 30) : IsSheet { s with book := b } { p with book := put p.book u } :=
  ⟨h.fixed, hb, S.good h.book.2.1 l e, S.closes h.book.2.2.1 u c, (S.parts p.book u).1 ▸ h.book.2.2.2⟩
omit S in
theorem noted (h : IsSheet s p) {v : alloc.vec.Vec U8} {b : Bytes} (e : bytes v.val = bytes s.named.val ++ b) :
    IsSheet { s with named := v } (p.note b) := ⟨⟨h.fixed.1, h.fixed.2.1, h.fixed.2.2.1, e.trans (congrArg (· ++ b) h.fixed.2.2.2)⟩, h.book⟩

end Refine.SeedEngineFirm.Proof.Sheet
