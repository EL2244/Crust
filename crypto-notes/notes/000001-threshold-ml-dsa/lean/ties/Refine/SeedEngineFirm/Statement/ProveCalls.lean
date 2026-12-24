import Refine.SeedEngineFirm.Statement.Prove
import Rust.SeedEngineAccount.Funs
/-! # The calls of check/prove.rs -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last)
namespace Prove

/-! ## Readings -/
section Ring
variable {R T : Type} [CommRing R] (C : Field R T)
def IsRows (r : check.prove.Rows T) (y : Rows R) : Prop := C.Are r.lin.val y.lin ∧ C.Are r.left.val y.left ∧ C.Are r.right.val y.right ∧
  nats r.ends.val = y.ends ∧ r.inputs.val.map (fun a => (a.1.val, a.2.val)) = y.inputs
/-- c holds a claim with no groups. -/
def IsPile (c : check.prove.Pile T) (p : Parts R) : Prop := p.xs = [] ∧ p.ys = [] ∧ C.Are c.x.val p.xw ∧ C.Are c.y.val p.yw ∧ C.Is c.z p.z ∧
  p.xw.length = p.yw.length ∧ p.xw.length < 2 ^ 40
end Ring
def Shorts (l : List U32) (y : List Fs) : Prop := RedS l ∧ l.map resS = y
def IsGrid (g : check.prove.Grid) (y : Grid) : Prop := nats g.sizes.val = [y.outer, y.rows, y.cols, y.inner] ∧ Shorts g.left.val y.left ∧
  Shorts g.right.val y.right ∧ Shorts g.lin.val y.lin ∧ g.ends.map (·.val) = y.ends ∧ g.reads.map (·.val) = y.reads
/-- m planes hold these points modulo 2^17. -/
def Points (m : ℕ) (l : List U64) (y : List (Lam 17)) : Prop := l.length = m * y.length ∧ pointsZ m 17 m y.length l = y
def IsStar (s : check.prove.Star) (y : Star) : Prop := IsSmall s.e y.m ∧ Points y.m s.lin.val y.lin ∧
  List.Forall₂ (fun a b => a.1.val = b.1 ∧ a.2.1.val = b.2.1 ∧ Points y.m a.2.2.val b.2.2) s.lefts.val y.lefts ∧
  List.Forall₂ (fun a b => Points y.m a.val b) s.rights.val y.rights
structure IsBook (b : check.prove.Book) (y : Book) : Prop where
  rows : IsRows fieldK b.k y.k ∧ IsRows fieldF b.f y.f ∧ IsRows fieldP b.p y.p ∧ IsRows (overTwo 17) b.a y.a ∧ IsRows (overTwo 22) b.b y.b ∧
    IsRows fieldG b.g y.g
  parts : List.Forall₂ IsStar b.stars.val y.stars ∧ List.Forall₂ IsGrid b.grids.val y.grids
  shorts : b.shorts.val = y.shorts ∧ List.Forall₂ (fun a c => a.1.val = c.1 ∧ a.2.1.val = c.2.1 ∧ IsS a.2.2 c.2.2) b.spent.val y.spent
def ArePiles (c : check.prove.Piles) (p : Six Parts) : Prop := IsPile fieldK c.k p.k ∧ IsPile fieldF c.f p.f ∧ IsPile fieldP c.p p.p ∧
  IsPile (overTwo 17) c.a p.a ∧ IsPile (overTwo 22) c.b p.b ∧ IsPile fieldG c.g p.g
/-- One vector for each ring. An empty one may be absent. -/
def Given {R T : Type} (C : Field R T) (d : store.Data) (y : List R) : Prop := C.Holds d y ∨ d = .None ∧ y = []
def Each (rel : ∀ {R T : Type}, Field R T → store.Data → List R → Prop) (d : List store.Data) (y : Six List) : Prop :=
  ∃ k f p a b g, d = [k, f, p, a, b, g] ∧ rel fieldK k y.k ∧ rel fieldF f y.f ∧ rel fieldP p y.p ∧ rel (overTwo 17) a y.a ∧
    rel (overTwo 22) b y.b ∧ rel fieldG g y.g
/-- The words of all values of a book, with their rings. -/
def constants (b : check.prove.Book) : List (Ring × (store.Data → Prop)) :=
  let all {T : Type} (data : alloc.vec.Vec T → store.Data) (l : List T) (d : store.Data) := ∃ v, d = data v ∧ v.val = l
  let rows {T : Type} (data : alloc.vec.Vec T → store.Data) (r : check.prove.Rows T) := all data (r.lin.val ++ r.left.val ++ r.right.val)
  [(.K, rows .K b.k), (.F, rows .F b.f), (.P26, rows .P b.p)] ++
    b.grids.val.map (fun g => (.Short, all .Residues (g.lin.val ++ g.left.val ++ g.right.val))) ++
    [(.L 17#usize, rows .L b.a), (.L 22#usize, rows .L b.b), (.Large6, rows .Large b.g)] ++
    b.stars.val.map fun s => (.Z 17#usize, all .Wide (s.lin.val ++ s.lefts.val.flatMap (·.2.2.val) ++ s.rights.val.flatMap (·.val)))

/-! ## Claims -/
/-- product and row give the number of what they add. -/
def GrowsOn {R T : Type} [CommRing R] (C : Field R T) (I : zeroize.DefaultIsZeroes T) : Prop := ∀ r y, IsRows C r y → y.Ok →
  (∀ a b, C.good a → C.good b → check.prove.Rows.product I r a b ⦃ n r' => n.val = y.left.length ∧ IsRows C r' (y.product (C.el a) (C.el b)) ⦄) ∧
  (∀ a, C.good a → check.prove.Rows.row I r a ⦃ n r' => n.val = y.lin.length ∧ IsRows C r' (y.row (C.el a)) ⦄) ∧
  ∀ i k, check.prove.Rows.input I r i k ⦃ r' => IsRows C r' (y.input i.val k.val) ⦄
/-- **Rows grow by products, ends and inputs.** -/
def Grows : Prop := Words64 → GrowsOn fieldK k.K.Insts.ZeroizeDefaultIsZeroes ∧ GrowsOn fieldF fq.F.Insts.ZeroizeDefaultIsZeroes ∧
  GrowsOn fieldP fp.P.Insts.ZeroizeDefaultIsZeroes ∧ (∀ n, GrowsOn (overTwo n) lam.Lam.Insts.ZeroizeDefaultIsZeroes) ∧
  GrowsOn fieldG large.Six.Insts.ZeroizeDefaultIsZeroes

/-- **lay adds lane a + l to point (a + l) mod len, times a power of z,** at every width. -/
def Lays : Prop := Words64 → ∀ e m, IsSmall e m → ∀ (points x : Slice U64) (a : Usize) len count, 0 < len → points.val.length = m * len →
  x.val.length = m * count → a.val + count ≤ m * len → check.prove.lay e points x a ⦃ r => r.val.length = m * len ∧ ∀ w ≤ 64, ∀ p < len,
    laneG m w len r.val p = laneG m w len points.val p +
      ∑ l ∈ Finset.range count with (a.val + l) % len = p, genG m w ^ ((a.val + l) / len) * laneG m w count x.val l ⦄

/-- **The calls on a book.** weigh returns if the stream holds enough good strings. -/
def Books : Prop := Words64 → check.prove.Book.Insts.CoreDefaultDefault.default ⦃ b => IsBook b .empty ⦄ ∧ ∀ b y, IsBook b y → y.Ok →
  check.prove.Book.sizes b ⦃ r => r.val.map (nats ·.val) = y.sizes ⦄ ∧ check.prove.Book.blocks b ⦃ r => r.val.map (nats ·.val) = y.blocks ⦄ ∧
  (∀ b' y', IsBook b' y' → y'.Ok → check.prove.Book.like b b' ⦃ r => (r = true ↔ y.shape = y'.shape) ⦄ ∧
    (y.shape = y'.shape → y.stars.map (·.m) = y'.stars.map (·.m) → check.prove.Book.add b b' ⦃ r => IsBook r (y.add y') ⦄)) ∧
  check.prove.Book.constants b ⦃ r => List.Forall₂ (fun a c => a.1 = c.1 ∧ c.2 a.2) r.val (constants b) ⦄ ∧
  check.prove.Book.inner b ⦃ r => ∃ s d, r.val = .Residues s :: d ∧ Shorts s.val y.shortInner ∧ Each Field.Holds d y.inner ⦄ ∧
  (∀ (inputs : Slice store.Data) s d z e, inputs.val = s :: d → (∃ l, s = .Residues l ∧ Shorts l.val z) ∨ s = .None ∧ z = [] → z.length = y.shorts → Each Given d e →
    List.Forall₂ (· ≤ ·) (y.sizes.map (·[2]!)) [e.k.length, e.f.length, e.p.length, e.a.length, e.b.length, e.g.length] →
    check.prove.Book.enter b inputs ⦃ r => IsBook r (y.enter z e) ⦄) ∧
  check.prove.Book.holds b ⦃ r => (r = true ↔ y.Zero) ⦄ ∧
  ∀ st t i (last : Array store.Data 6#usize) x₀ without c j ζ, y.Closed → Gives st t i → Each Given last.val x₀ →
    (∀ n ∈ ([x₀.k.length, x₀.f.length, x₀.p.length, x₀.a.length, x₀.b.length, x₀.g.length].zip y.sizes), n.2[1]! ≠ 0 → n.1 ≠ 0) →
    y.weigh t i x₀ = some (c, j, ζ) →
    check.prove.Book.weigh b st last without ⦃ r st' => ArePiles r c ∧ Gives st' t j ⦄

/-- The calls on the claim of ring number n, which get reads and set replaces. At a coin that is a node it stays as it was. -/
def PileOn {R T : Type} [CommRing R] (C : Field R T) (n : Usize) (get : check.prove.Piles → check.prove.Pile T)
    (set : check.prove.Piles → check.prove.Pile T → check.prove.Piles) : Prop := ∀ c p, IsPile C (get c) p →
  (p.xw ≠ [] → check.prove.Piles.left c n ⦃ d => C.Holds d [p.xw.getD 0 0] ⦄ ∧ ∀ b : Usize, 2 ≤ b.val → b.val ≤ 8 →
    check.prove.Piles.values c n b ⦃ d => C.Holds d (p.values C.toChecks b.val) ⦄ ∧
    ∀ kept y st t i z j, C.Holds kept y → y.length = 2 * b.val - 2 → Gives st t i → C.draw t 1 i = some (z, j) →
      check.prove.Piles.fold c n kept st ⦃ r c' st' => Gives st' t j ∧ if Meets C.nodes (z.getD 0 0) then r = false ∧ c' = c else
        r = true ∧ ∃ u, c' = set c u ∧ IsPile C u (p.next C.toChecks b.val false y (z.getD 0 0)) ⦄) ∧
  ∀ d x shadow st t i y j, Given C d x → (p.xw ≠ [] → x ≠ []) → Gives st t i → delta C.toChecks p (x.getD 0 0) shadow t i = some (y, j) →
    check.prove.Piles.delta c n d shadow st ⦃ r st' => C.Holds r [y] ∧ Gives st' t j ⦄
/-- **The levels and the end of an account,** ring by ring. -/
def Piled : Prop := Words64 → PileOn fieldK 0#usize (·.k) (fun c u => { c with k := u }) ∧ PileOn fieldF 1#usize (·.f) (fun c u => { c with f := u }) ∧
  PileOn fieldP 2#usize (·.p) (fun c u => { c with p := u }) ∧ PileOn (overTwo 17) 3#usize (·.a) (fun c u => { c with a := u }) ∧
  PileOn (overTwo 22) 4#usize (·.b) (fun c u => { c with b := u }) ∧ PileOn fieldG 5#usize (·.g) fun c u => { c with g := u }

/-- The call on a check in one ring, whose rows get reads and set replaces. A slot with groups is refused. -/
def ToldOn {R T : Type} [CommRing R] (C : ℕ → Field R T) (get : check.prove.Book → check.prove.Rows T)
    (set : check.prove.Book → check.prove.Rows T → check.prove.Book) : Prop :=
  ∀ (b : check.prove.Book) (u : check.prove.Told) x y (σ : ℕ → Slots.Claims R) (rest : ℕ → List R) (o : ℕ → R),
  let P := u.plan; let t := u.test; let C := C (deg P); let n := t.levels.val.length
  let coin (l : ℕ) := (C.draw (Slots.coins t u.views u.check.val (l + 1)) 1 0).map (·.1.getD 0 0)
  let claims (l : ℕ) := ∀ k ≤ l, Slots.after C P t x u.views u.check.val true k = some (σ k)
  IsRows C (get b) y → y.Ok → y.Closed → y.lin.length + y.left.length + y.inputs.length < 2 ^ 30 → Slots.TestOk C P t → Stands P u.store x →
  Slots.RowsThere P t x → u.j.val < P.terms.n.val → t.weighed.val + n < u.views.val.length →
  (∀ l < n, Slots.KeptThere P t x l ∧ (∃ a ∈ (step P (nats t.levels.val)[l]!).mask,
    IsWire P a.val C.whole (2 * Slots.blocks t l - 2) ∧ (x.points a.val).There) ∧ (rest l).length = 2 * Slots.blocks t l - 2) →
  (∀ a ∈ t.lasts.val, (x.points a.blind.val).There) → (∀ a, some a ∈ t.rows.val → (x.points a.val).There) →
  (∀ i ≤ n + t.lasts.val.length, ∃ d, u.rest.val[i]? = some d ∧ C.Holds d (rest i) ∧ rest i ≠ []) →
  (∀ i < t.lasts.val.length, ∃ d, u.opened.val[i]? = some d ∧ C.Holds d [o i]) → claims 0 →
  if n ≠ 0 ∧ ∃ i ∈ nats t.small.val, (line P i).form.products.val ≠ [] then check.prove.Book.told b u ⦃ r b' => r = .Err .Order ∧ b' = b ⦄
  else (∀ l < n, claims l → (∀ k < l, ∀ z ∈ coin k, ¬ Meets C.nodes z) → (∃ z ∈ coin l, Meets C.nodes z) → check.prove.Book.told b u ⦃ r b' =>
      r = .Err .Test ∧ ∃ v, b' = set b v ∧ IsRows C v (levels C P t x u.j.val σ rest (l + 1) y) ⦄) ∧
    (claims n → (∀ k < n, ∀ z ∈ coin k, ¬ Meets C.nodes z) → check.prove.Book.told b u ⦃ r b' => r = .Ok () ∧ ∃ v, b' = set b v ∧
      IsRows C v (tally C P t x u.j.val rest ((σ n).map (· x.points)) o u.shadow (levels C P t x u.j.val σ rest n y)) ⦄)
/-- **The rows of a check.** Other rings are refused. -/
def Tolds : Prop := Words64 → ToldOn (fun _ => fieldK) (·.k) (fun b v => { b with k := v }) ∧ ToldOn (fun _ => fieldF) (·.f) (fun b v => { b with f := v }) ∧
  ToldOn (fun _ => fieldP) (·.p) (fun b v => { b with p := v }) ∧ ToldOn (fieldL · 17) (·.a) (fun b v => { b with a := v }) ∧
  ∀ b (u : check.prove.Told), u.test.ring ∉ [Ring.K, .F, .P26, .L 17#usize] → check.prove.Book.told b u = .ok (.Err .Order, b)

end Prove
end Refine.SeedEngineFirm
