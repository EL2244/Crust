import Meta.Hide
import Sylvanite.Spec.Traced.SpongeTr
import Sylvanite.Spec.Traced.Marks
import Sylvanite.Spec.Traced.PairFOracle
import Sylvanite.Spec.Traced.Verifiers
/-!
The traces of the sponge and of the Keccak permutation under hidden dictionaries, and small facts on hidden traces.
-/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
hide_theorems sponge.Shake256.new sponge.Shake256.absorb sponge.Shake256.absorb_word sponge.Shake256.finish
  sponge.Shake256.block sponge.Shake256Reader.squeeze sponge.hash_block sponge.hash4 sponge.block4
  keccak.f1600 keccak.f1600x4

namespace Sylvanite.Leak
open Impl Cost Final Hash

theorem hd_asks (a b) : Hd (asks a b) (asks a b) := (Hd.ops a).append (.cons _ rfl (Hd.ops 17))

theorem noughts_eq {α : Type} (x : α) {a b : Slice α} (e : a.length = b.length) : noughts x a = noughts x b :=
  (Slice.eq_iff _ _).2 (by simpa [noughts, List.map_const'] using e)

theorem keccak_unhashed : (∀ a, Hd (Of.sylvanite_core.Perm.keccak_rs.tr.1 a) (Of.sylvanite_core.Perm.keccak_rs.tr.1 a)) ∧
    (∀ a, Hd (Of.sylvanite_core.Perm.keccak_rs.tr.2.1 a) (Of.sylvanite_core.Perm.keccak_rs.tr.2.1 a)) ∧ True :=
  ⟨fun a => (Of.sylvanite_core.keccak.f1600.hide a).call, fun a => (Of.sylvanite_core.keccak.f1600x4.hide a).call,
    trivial⟩

theorem J.retrace {α : Type} {R : Rel α} {m m' : Result α} {t t' u u'} (j : J R m t m' t') (q : pubs t = [])
    (e : u = u') : J R m u m' u' := fun a a' h h' => .inr ⟨e, ((j a a' h h').resolve_left (Div.loud q)).2⟩

end Sylvanite.Leak
