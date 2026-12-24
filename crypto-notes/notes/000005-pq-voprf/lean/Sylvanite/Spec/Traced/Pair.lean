import Meta.Num
import Sylvanite.Spec.Lemmas.Traced.More
import Sylvanite.Gen.T.Hasher
/-! Two hash layers with the same types whose traces agree on arguments of equal lengths. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Leak

structure Ops (s : HashState) where
  new : Result s.State
  absorb : s.State → Slice U8 → Result s.State
  absorb_word : s.State → U64 → Result s.State
  finish : s.State → Result s.Reader
  block : s.State → Result (Array U64 17#usize)
  squeeze : s.Reader → Slice U8 → Result (s.Reader × Slice U8)
  hash_block : U64 → Slice U64 → Slice U64 → Result (Array U64 17#usize)
  hash4 : Array U64 4#usize → Slice (Array U64 4#usize) → Result (Array (Array U64 num(digestWords)#usize) 4#usize)
  block4 : U64 → Array U64 num(digestWords)#usize → Array U64 4#usize → Array U64 4#usize →
    Result (Array (Array U64 4#usize) 25#usize)

@[reducible] def Ops.hasher {s} (o : Ops s) : Hasher := { o with toHashState := s }
@[reducible] def Ops.of (h : Hasher) : Ops h.toHashState := { h with }

/-- The traces of the functions of a hash layer, in the order of `Hasher`. -/
abbrev HashTr (s : HashState) :=
  Trace × (s.State → Slice U8 → Trace) × (s.State → U64 → Trace) × (s.State → Trace) × (s.State → Trace) ×
  (s.Reader → Slice U8 → Trace) × (U64 → Slice U64 → Slice U64 → Trace) ×
  (Array U64 4#usize → Slice (Array U64 4#usize) → Trace) ×
  (U64 → Array U64 num(digestWords)#usize → Array U64 4#usize → Array U64 4#usize → Trace) × Unit

structure Pair where
  s : HashState
  (o o' : Ops s)
  (d d' : HashTr s)
  RS : Rel s.State
  RR : Rel s.Reader
  new : J RS o.new d.1 o'.new d'.1
  absorb : ∀ h h' x x', RS h h' → RSlice Top x x' → J RS (o.absorb h x) (d.2.1 h x) (o'.absorb h' x') (d'.2.1 h' x')
  absorb_word : ∀ h h' x x', RS h h' →
    J RS (o.absorb_word h x) (d.2.2.1 h x) (o'.absorb_word h' x') (d'.2.2.1 h' x')
  finish : ∀ h h', RS h h' → J RR (o.finish h) (d.2.2.2.1 h) (o'.finish h') (d'.2.2.2.1 h')
  block : ∀ h h', RS h h' → J Top (o.block h) (d.2.2.2.2.1 h) (o'.block h') (d'.2.2.2.2.1 h')
  squeeze : ∀ h h' x x', RR h h' → RSlice Top x x' →
    J (RProd RR (RSlice Top)) (o.squeeze h x) (d.2.2.2.2.2.1 h x) (o'.squeeze h' x') (d'.2.2.2.2.2.1 h' x')
  hash_block : ∀ t t' a a' b b', RSlice Top a a' → RSlice Top b b' →
    J Top (o.hash_block t a b) (d.2.2.2.2.2.2.1 t a b) (o'.hash_block t' a' b') (d'.2.2.2.2.2.2.1 t' a' b')
  hash4 : ∀ t t' a a', RSlice Top a a' →
    J Top (o.hash4 t a) (d.2.2.2.2.2.2.2.1 t a) (o'.hash4 t' a') (d'.2.2.2.2.2.2.2.1 t' a')
  block4 : ∀ t t' a a' b b' c c',
    J Top (o.block4 t a b c) (d.2.2.2.2.2.2.2.2.1 t a b c) (o'.block4 t' a' b' c') (d'.2.2.2.2.2.2.2.2.1 t' a' b' c')

set_option warn.classDefReducibility false
def Pair.left (p : Pair) : Hasher := p.o.hasher
def Pair.right (p : Pair) : Hasher := p.o'.hasher

end Sylvanite.Leak
