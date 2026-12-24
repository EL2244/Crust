import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Proof.Leak.Final.Follow
import Sylvanite.Proof.Leak.Final.Claims
import Sylvanite.Proof.Impl.HashPerm
import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Proof.Math.Sponge.Transfer
import Sylvanite.Proof.Math.Sponge.QSecure
/-! The API with its traces, src/sponge.rs included, over a permutation in place of Keccak-f[1600]. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Hash Fips202
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (id : U8) (o : Mode)

theorem modeOn_hasher {O O' L} (h : Hashing O) (h' : Hashing O') (e : h.toHasher = h'.toHasher) {d d'}
    (e' : HEq d d') (S : Scheme Bytes (RB Bytes Block) L) : modeOn h d id o S = modeOn h' d' id o S := by
  cases h; cases h'; cases e; cases e'; rfl

variable {D id} {cx : params_ctx.Ctx} {lo hi c : ℕ} (m : @ModeMatches Dict.sponge _ _ _ _ _ _ _ _ D cx lo hi c)
include m

theorem refines_over {f O Pm d} (e : spongeBlock f = O) (h : Paced f Pm d) :
    Nonempty ((modeOn (.cast e (@Hashing.sponge f Pm)) (@Of.sylvanite_core.Hasher.sponge_rs.tr Pm.toPerm d)
      cx.s.id o D.specL).Refines (D.specL.addLeak (completeP cx P lo hi c o)) O) := by
  subst e
  obtain ⟨_, ⟨x⟩⟩ := m o (spongeBlock f)
  exact ⟨(x.again (followsIn h cx.s.id o)).refines⟩

theorem perm_refines (π) : Nonempty ((tracedPerm D cx.s.id o π).Refines
    (D.specL.addLeak (completeP cx P lo hi c o)) (Shake.sponge.hash π)) :=
  refines_over o m (Shake.spongeBlock_onLanes π) (paced_zero (.oracle _))

theorem shipsTraced : RefinesTraced D o cx lo hi c ∧ ShipsTraced D cx.s.id o := by
  have r : Nonempty ((tracedShipped D cx.s.id o).Refines
      (D.specL.addLeak (completeP cx P lo hi c o)) (Shake.sponge.hash Shake.keccakPerm)) := by
    rw [tracedShipped, ← modeOn_hasher _ _ _ Hashing.shake Hashing.over_keccak HEq.rfl]
    exact refines_over o m (Shake.spongeBlock_onLanes _) (paced_keccak Permuting.keccakPerm rfl)
  exact ⟨⟨Shake.hash_keccak ▸ r, perm_refines o m⟩, (r.some.play (Shake.sponge.under_fixed _) _).trans
      ((perm_refines o m _).some.play (Shake.sponge.under_fixed _) _).symm,
    fun W => (r.some.play (Shake.sponge.qunder_fixed W _) _).trans
      ((perm_refines o m _).some.play (Shake.sponge.qunder_fixed W _) _).symm⟩

end Sylvanite.Impl.Code
