import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Extra.Batch
import NistP.Small.Extra.Claim
/-! # check_claims: what it promises, and what it takes of a layout (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.SmallBase Finset
variable [Routines] {C : Curve} (K : Kit C) {L : Usize}

/-- The strings of a claim: x and y of A, x and y of R, s and h -/
def strings (a : curve.public.Claim L) (q : ℕ) : Bytes := [half a.key 0, half a.key 1, half a.r 0, half a.r 1, bl a.s.val, bl a.h.val].getD q []
def True' (C : Curve) (a : curve.public.Claim L) : Prop := Claim C (strings a 0) (strings a 1) (strings a 2) (strings a 3) (strings a 4) (strings a 5)
/-- All claims name points and have s and h below n, and the sum of [s]G − [h]A − R with the weights 2^l − 1 − 2ρ is zero. -/
def Weighted (C : Curve) (l : List (curve.public.Claim L)) (ρ : ℕ → ℕ) : Prop := ∃ A R : ℕ → C.Point,
  (∀ i (h : i < l.length), Names C (strings l[i] 0) (strings l[i] 1) (A i) ∧ Names C (strings l[i] 2) (strings l[i] 3) (R i) ∧ beNat (strings l[i] 4) < C.n ∧ beNat (strings l[i] 5) < C.n) ∧
  ∑ i : Fin l.length, weightAt 0 (2 * stripOf C.bits) (ρ i) • ((beNat (strings l[i] 4) : C.S) • C.G - (beNat (strings l[i] 5) : C.S) • A i - R i) = 0
/-- The first claim of group j, in groups of at most 83 -/
def groupAt (count j : ℕ) : ℕ := let g := (count + 82) / 83; count / g * j + (j - (g - count % g))
def group {α : Type} (l : List α) (j : ℕ) : List α := (l.take (groupAt l.length (j + 1))).drop (groupAt l.length j)

/-- With room and as many random strings as claims, true claims pass, and what passes meets the equation in each group. -/
def Checked (C : Curve) (room : Slice U64) (claims : List (curve.public.Claim L)) (random : List (Std.Array U8 16#usize)) (r : Res Unit) : Prop :=
  if 33792 ≤ room.length ∧ random.length = claims.length then ((∀ a ∈ claims, True' C a) → r = .Ok ()) ∧
    (r = .Ok () → ∀ j < (claims.length + 82) / 83, Weighted C (group claims j) fun i => (((group random j)[i]?).map fun z => beNat (bl z.val)).getD 0)
  else r = .Err ()

/-- The class of the x of heads and of picked points, and of F² and F³, in Dump.batch -/
def tight (D : Dump) : ℕ := if (D.form.bits, D.form.limbs) = (384, 8) ∨ D.form.limbs = 11 then 0 else 1
def Rising : Prop := K.X.le 0 2 = true ∧ K.X.le 0 K.D.form.entryClass = true ∧ K.X.le 0 (tight K.D) = true ∧ K.X.le (tight K.D) 1 = true

/-- Public entry e of the words t is the pair v. -/
def Roomed (t : List U64) (e : ℕ) (v : C.F × C.F) : Prop :=
  K.X.rep 0 (words (wl t) (List.range' (K.D.form.entry * e) K.D.form.limbs)) v.1 ∧ K.X.rep 0 (words (wl t) (List.range' (K.D.form.entry * e + K.D.form.limbs) K.D.form.limbs)) v.2

/-- table and pick on public entries, for runs of elements below 600 -/
structure Rooms : Prop where
  table : ∀ (x n : machine.Run) (first : Usize) (m : machine.Memory) (t : Slice U64) (l : List (C.F × C.F)), x.n.val = l.length → n.n = x.n → x.at.val + l.length ≤ 600 → n.at.val + l.length ≤ 600 →
    K.D.form.entry * (first.val + l.length) ≤ t.length →
    (∀ j (h : j < l.length), K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element (x.at.val + j))) l[j].1 ∧ K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element (n.at.val + j))) l[j].2) →
    field.Field.table K.f m x n t first 0#usize false ⦃ t' => t'.length = t.length ∧ (∀ j (h : j < l.length), Roomed K t'.val (first.val + j) l[j]) ∧
      t'.val.take (K.D.form.entry * first.val) = t.val.take (K.D.form.entry * first.val) ⦄
  pick : ∀ (x n : machine.Run) (size : Usize) (m : machine.Memory) (t : Slice U64) (l : List (C.F × C.F)), size.val = 1 ∨ size.val = 64 → l.length = size.val → n.n = x.n → x.n.val ≤ 96 → x.at.val + x.n.val ≤ n.at.val →
    n.at.val + x.n.val ≤ 600 → K.D.form.entry * size.val ≤ t.length → (∀ e (h : e < l.length), Roomed K t.val e l[e]) →
    field.Field.pick K.f m x n t size 0#usize ⦃ m' => (∀ j < x.n.val, let d := (m.val[250 + j / 4]!).val / 2 ^ (16 * (j % 4)) % 2 ^ 15; d / 2 < size.val →
        K.X.rep 0 (words (wl m'.val) (K.D.form.element (x.at.val + j))) ((ops C).entry l d).1 ∧ K.X.rep 1 (words (wl m'.val) (K.D.form.element (n.at.val + j))) ((ops C).entry l d).2) ∧
      (∀ c < 504, m'.val[c]? = m.val[c]?) ∧ ∀ e < 600, e < x.at.val ∨ x.at.val + x.n.val ≤ e ∧ e < n.at.val ∨ n.at.val + x.n.val ≤ e → ∀ c ∈ K.D.form.element e, m'.val[c]? = m.val[c]? ⦄

end NistP.Small.Aeneas
