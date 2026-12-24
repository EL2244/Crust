import NistP.Small.Aeneas.Extra.BatchApi
import NistP.Small.Aeneas.Extra.BatchItems
import NistP.Small.Extra.Group
/-! # A group of claims on the crate's memory: what its parts take and leave -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch
variable {C : Curve} (K : Kit C) {L : Usize}

/-- What the parts of a group are given -/
structure Kitted (L : Usize) (p : curve.public.Plan) (words : Slice U64) : Prop where
  good : K.Good
  fine : Fine K
  plan : Planned K p words
  further : Further C K.D K.X (system.Field.run K.f) K.free
  rooms : Rooms K
  size : L.val = C.bytes
  curve : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66
  filled : ∀ j ∈ List.range' 7 12, K.D.extras.getD j [] ≠ [] ∨ j = 13 ∧ C.bits = 384
  entry : K.D.form.entry ≤ 22
  twice : K.D.form.entry = 2 * K.D.form.limbs
  le : Rising K
  apart : ∀ a < 600, ∀ c ∈ K.D.form.element a, 504 ≤ c ∧ c < 7704

/-- The numbers y v q of the spare claims -/
def Spared (C : Curve) (L : Usize) (y : ℕ → ℕ → ℕ) : Prop := (∀ v : Usize, v.val < 8 → curve.public.spare L v ⦃ a => ∀ q < 6, beNat (strings a q) = y v.val q ⦄) ∧
  Batch.At (y 0) 2 C.G ∧ ∀ v < 8, v ≠ 0 → y v 4 < C.n ∧ y v 5 = 0 ∧ Batch.At (y v) 2 ((y v 4 : C.S) • C.G)

/-- The elements from x on, in class c, and from y on hold the pairs l. -/
def Els (m : machine.Memory) (c x y : ℕ) (l : List (C.F × C.F)) : Prop := ∀ j (h : j < l.length), El K m c (x + j) l[j].1 ∧ El K m 1 (y + j) l[j].2
structure Flagged (m : machine.Memory) (off met : C.F) : Prop where
  constant : Constant K.D m K.free
  zero : El K m K.D.zeros 0 0
  one : El K m 0 1 1
  off : El K m 1 12 off
  met : El K m 1 13 met
def summed (D : Dump) : List Dump.Item := Dump.result.take 2 ++ [.element 4 (tight D) 22, .element 5 (tight D) 23]
/-- X, N, F² and F³ -/
def Summed (m : machine.Memory) (v : C.F × C.F) (E : C.F) : Prop := El K m 2 2 v.1 ∧ El K m 1 3 v.2 ∧ El K m (tight K.D) 4 (E ^ 2) ∧ El K m (tight K.D) 5 (E ^ 3)

/-- The claims have the numbers x, and the teeth give the points of c.tooth. -/
structure Toothed (C : Curve) (c : Case) (x : ℕ → ℕ) (claims : Slice (curve.public.Claim L)) (t : curve.public.Teeth) : Prop where
  count : c.count = claims.length
  few : c.all ≤ 24
  numbers : ∀ i (h : i < claims.val.length), ∀ q < 6, x (c.source i q) = beNat (strings claims.val[i] q)
  ranged : ∀ i < c.count, Ranged C c x i
  rows : t.rows.val = c.rows
  point : ∀ q : Usize, q.val < 200 → curve.public.Teeth.point t claims q ⦃ a => beNat (half a 0) = x (c.tooth q.val) ∧ beNat (half a 1) = x (c.tooth q.val + 1) ∧ x (c.tooth q.val) < C.p ∧ x (c.tooth q.val + 1) < C.p ⦄

def drawnOf (random : Slice (Std.Array U8 16#usize)) (i : ℕ) : Bytes := ((random.val[i]?).map fun z => bl z.val).getD []
/-- The strings have the numbers bits. -/
def Signed (signs : List (Std.Array U8 L)) (n : ℕ) (bits : ℕ → ℕ) : Prop := signs.length = 168 ∧ ∀ q < n, ∀ h : q < signs.length, beNat (bl signs[q].val) = bits q

def Weighs (L : Usize) (p : curve.public.Plan) (words : Slice U64) : Prop := ∀ m (claims : Slice (curve.public.Claim L)) random (signs : Slice (Std.Array U8 L)),
  Constant K.D m K.free → claims.length ≤ 83 → random.length = claims.length → signs.val = .replicate 168 (Array.repeat L 0#u8) →
  curve.public.Plan.impl.weigh p words m claims random signs ⦃ y => y.2.2.length = signs.length ∧ match y.1 with
    | .Err _ => ∃ a ∈ claims.val, ¬ True' C a
    | .Ok t => Constant K.D y.2.1 K.free ∧ ∃ c x, ∃ half : ℕ → ℕ, Basis C c x (drawnOf random) ∧ Toothed C c x claims t ∧ Signed y.2.2.val (7 * c.all) (Batch.bitsOf K.D.consts c (drawnOf random) half) ∧ (∀ j, half j < C.n) ∧
      ∀ q, 2 * (half q : C.S) = (if q = 0 then 1 - 2 * 2 ^ (8 * C.bytes) + ∑ i ∈ range (7 * (c.all - c.rows)), (weightOf K.D.consts c (drawnOf random) i : C.S) * x (c.source i 4) else 0) -
        ∑ i ∈ range (7 * (c.all - c.rows)) with c.keyOf i = q, (weightOf K.D.consts c (drawnOf random) i : C.S) * x (c.source i 5) ⦄

/-- The room has the tables tab. -/
def Stored (t : List U64) (n : ℕ) (tab : ℕ → List (C.F × C.F)) : Prop := ∀ r < n, (tab r).length = 64 ∧ ∀ e (h : e < (tab r).length), Roomed K t (64 * r + e) (tab r)[e]

/-- The loop over the tables -/
def Tables (L : Usize) (p : curve.public.Plan) (words : Slice U64) : Prop := ∀ m (room : Slice U64) (claims : Slice (curve.public.Claim L)) t c x (n g all : Usize),
  Toothed C c x claims t → Flagged K m 0 1 → El K m (tight K.D) 4 1 → El K m (tight K.D) 5 1 → 33792 ≤ room.length → g.val = side K.D.consts → all.val = c.all → n.val = (c.all + g.val - 1) / g.val →
  curve.public.Plan.sum_loop0 { start := 0#usize, «end» := n } p.f p.b p.start p.weigh p.end p.ahead words m room claims t.keys t.rows t.first g all ⦃ y => y.2.length = room.length ∧
    ∃ off met tab, Flagged K y.1 off met ∧ El K y.1 (tight K.D) 4 1 ∧ El K y.1 (tight K.D) 5 1 ∧ Stored K y.2.val c.all tab ∧ (off = 0 ↔ ∀ q < teeth K.D.consts c, ∃ P : C.Point, Batch.At x (c.tooth q) P) ∧
      ∀ T : ℕ → C.Point, (∀ q < teeth K.D.consts c, Batch.At x (c.tooth q) (T q)) → met ≠ 0 → Tabs c tab T ⦄

/-- The loop over the bands -/
def Bands (L : Usize) (p : curve.public.Plan) (words : Slice U64) : Prop := ∀ m (room : Slice U64) (signs : Std.Array (Std.Array U8 L) 168#usize) (c : Case) bits tab off met (A : C.Point) v (n rows all : Usize) (wide : U64),
  c.all ≤ 24 → Signed signs.val (7 * c.all) bits → Stored K room.val c.all tab → 33792 ≤ room.length → Flagged K m off met → Summed K m v 1 → Over 1 A v → wide.val < 16 →
  rows.val = c.rows → all.val = c.all → n.val = 8 * C.bytes / strip K.D.consts →
  curve.public.Plan.sum_loop1 119#usize { start := 0#usize, «end» := n } p.f p.b p.start p.weigh p.end p.ahead words m room p.f signs rows n wide all ⦃ y =>
    ∃ met' E v', Flagged K y off met' ∧ Summed K y v' E ∧ (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Arrived (climb (column K.D.consts c bits T) (8 * C.bytes) A) E v') ⦄

end NistP.Small.Aeneas
