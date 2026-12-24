import Sylvanite.Spec.Lemmas.Traced.Fwd
/-!
The judgment for simulators, `F R m t s`: if `m` returns, then `s` returns a related value and the trace `t`, and uses
up the values that `t` declassifies. Also `Ok`, `Total`, and `PairF`, a pair of hash layers whose traces declassify
nothing, with its second layer as a simulator (`PairF.sd`).
-/
open Aeneas Aeneas.Std Result sylvanite_core
set_option linter.dupNamespace false

namespace Sylvanite.Leak

def F {α : Type} (R : Rel α) (m : Result α) (t : Trace) (s : Sim α) : Prop :=
  ∀ a p, m = ok a → ∃ b, s (pubs t ++ p) = ok (b, t, p) ∧ R a b

def Ok {α : Type} (m m' : Result α) : Prop := ∀ a, m = ok a → ∃ b, m' = ok b
def Total {α : Type} (m : Result α) : Prop := ∃ a, m = ok a

/-- A pair whose traces declassify nothing and whose second layer returns when the first does. -/
structure PairF extends Pair where
  q_new : pubs (d.1 ) = []
  ok_new : Ok (o.new ) (o'.new )
  q_absorb : ∀ h x, pubs (d.2.1 h x) = []
  ok_absorb : ∀ h h' x x', RS h h' → RSlice Top x x' → Ok (o.absorb h x) (o'.absorb h' x')
  q_absorb_word : ∀ h x, pubs (d.2.2.1 h x) = []
  ok_absorb_word : ∀ h h' x x', RS h h' → Ok (o.absorb_word h x) (o'.absorb_word h' x')
  q_finish : ∀ h, pubs (d.2.2.2.1 h) = []
  ok_finish : ∀ h h', RS h h' → Ok (o.finish h) (o'.finish h')
  q_block : ∀ h, pubs (d.2.2.2.2.1 h) = []
  ok_block : ∀ h h', RS h h' → Ok (o.block h) (o'.block h')
  q_squeeze : ∀ h x, pubs (d.2.2.2.2.2.1 h x) = []
  ok_squeeze : ∀ h h' x x', RR h h' → RSlice Top x x' → Ok (o.squeeze h x) (o'.squeeze h' x')
  q_hash_block : ∀ t a b, pubs (d.2.2.2.2.2.2.1 t a b) = []
  ok_hash_block : ∀ t t' a a' b b', RSlice Top a a' → RSlice Top b b' → Ok (o.hash_block t a b) (o'.hash_block t' a' b')
  q_hash4 : ∀ t a, pubs (d.2.2.2.2.2.2.2.1 t a) = []
  ok_hash4 : ∀ t t' a a', RSlice Top a a' → Ok (o.hash4 t a) (o'.hash4 t' a')
  q_block4 : ∀ t a b c, pubs (d.2.2.2.2.2.2.2.2.1 t a b c) = []
  ok_block4 : ∀ t t' a a' b b' c c', Ok (o.block4 t a b c) (o'.block4 t' a' b' c')

/-- The second layer as a simulator. -/
def PairF.sd (p : PairF) :=
  (Sim.prim (p.o'.new ) (p.d'.1 ),
   fun h x => Sim.prim (p.o'.absorb h x) (p.d'.2.1 h x),
   fun h x => Sim.prim (p.o'.absorb_word h x) (p.d'.2.2.1 h x),
   fun h => Sim.prim (p.o'.finish h) (p.d'.2.2.2.1 h),
   fun h => Sim.prim (p.o'.block h) (p.d'.2.2.2.2.1 h),
   fun h x => Sim.prim (p.o'.squeeze h x) (p.d'.2.2.2.2.2.1 h x),
   fun t a b => Sim.prim (p.o'.hash_block t a b) (p.d'.2.2.2.2.2.2.1 t a b),
   fun t a => Sim.prim (p.o'.hash4 t a) (p.d'.2.2.2.2.2.2.2.1 t a),
   fun t a b c => Sim.prim (p.o'.block4 t a b c) (p.d'.2.2.2.2.2.2.2.2.1 t a b c), ())

end Sylvanite.Leak
