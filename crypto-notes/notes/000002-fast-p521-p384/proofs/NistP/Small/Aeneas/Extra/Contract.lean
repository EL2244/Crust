import NistP.Small.Aeneas.Api
/-! # What the further calls take of a machine, and what an Extra holds (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

variable (C : Curve) (D : Dump) (X : Format C.p)

/-- Run i ends, keeps what it is to keep, and shows what Says promises. -/
def Performs (run : Mach) (free : List ℕ) (i : ℕ) : Prop := ∀ prog m t a b out ι, Asked D (D.run i) prog m t a b out free →
  (∀ g ∈ (D.run i).given, g.Holds X ι (argsOf (D.run i) m t a b)) → Meets C D.consts ι i → run prog m t (a, b) out ⦃ y => y.2.2.length = out.length ∧
    (∀ c ∈ (D.run i).keeps, y.2.1.val[c]? = m.val[c]?) ∧ (¬ (D.run i).secret → Constant D y.2.1 free) ∧ ∃ r, Shows X (resultsOf (D.run i) y) (D.run i).want r ∧ Says C D.consts ι i r ⦄

/-- The runs of the further calls, beside the one that reads eight digests -/
def further : List ℕ := List.range' 20 20 ++ [44, 45, 46] ++ List.range' 50 12 ++ [97]

structure Further (run : Mach) (free : List ℕ) : Prop where
  runs : ∀ i ∈ further, Performs C D X run free i
  digests : ∀ l ≤ 65, Performs C { D with stride := l } X run free 98

variable [Routines] {C} (K : Kit C) {L : Usize}

/-- The plan has the field, 4b, the starts of the programs of the dump in words, and the numbers for batches. -/
structure Planned (p : curve.public.Plan) (words : Slice U64) : Prop where
  field : p.f = K.f
  b : num p.b.val = K.D.b
  programs : ∀ j < 34, K.D.extras.getD j [] <+: (nl words.val).drop (p.start.val[j]!).val
  weigh : p.weigh.val.map (num ·.val) = [C.n + 1 - 2 ^ (if C.bits = 521 then 176 else 192), 2 ^ (128 * ((C.bytes + 7) / 8) - 1) % C.n]
  last : num p.end.val < C.n ∧ 2 * (num p.end.val : C.S) = 1 - 2 * 2 ^ (8 * C.bytes)
  ahead : num p.ahead.val = K.D.consts.offset 2

structure Extended (e : curve.public.Extra L) : Prop where
  curve : Made K e.of
  plan : Planned K e.plan e.programs

end NistP.Small.Aeneas
