import Sylvanite.Spec.Cost.Claims
import Sylvanite.Spec.Cost.LayerCache
import Sylvanite.Spec.Cost.LayerGuess
import Sylvanite.Spec.Cost.LayerForger
import Sylvanite.Spec.Cost.LayerVictim
import Sylvanite.Spec.Final.Data
/-!
The machines of code/reduce for a suite, built from layers that turn adversaries into forgers against one key, and the
same machines for adversaries with other leakage.
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Cost
open Final Model Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

def u128 (n : ℕ) : U128 := ⟨BitVec.ofNat _ n⟩

def Told.relabel {Leak Leak'} (f : Leak → Leak') : ∀ q : Told, q.Out Leak → q.Out Leak'
  | .pw q, r => q.relabel f r
  | .set _, r => r

section
variable (id : U8) (cx : params_ctx.Ctx)

/-- From a forger against many keys to one against key number `i`. -/
noncomputable def oneKey (i : ℕ) (A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)) : Forger (C.suite N) :=
  (cacheLayer cx).run ((guessLayer id (u128 i)).run fun _ => A)

/-- The same from a POPRF adversary. -/
noncomputable def viaForger {α} (u i : ℕ) (A : timed.Adv Srv (Srv.Ans ℕ) (Option α)) : Forger (C.suite N) :=
  oneKey id cx i ((forgerLayer cx (u128 u) α).run (fun _ => A) ())

noncomputable def machines (conf : ℕ → ℕ → omu.Conf) : Machines (C.suite N) ℕ where
  o := encD
  cx := cx
  conf := conf
  omu i A := oneKey id cx i (some <$> A)
  prf u i A := viaForger id cx u i (some <$> A)
  pw u i A := viaForger id cx u i ((victimLayer cx _).run (fun _ => some <$> A) ())
end

/-- For adversaries that expect the leakage `f l`. -/
noncomputable def Machines.seeing {Z Leak Leak'} (M : Machines Z Leak) (f : Leak → Leak') : Machines Z Leak' :=
  { M with
    omu := fun i A => M.omu i (Model.seeing (Srv.relabel f) A)
    prf := fun u i A => M.prf u i (Model.seeing (Srv.relabel f) A)
    pw := fun u i A => M.pw u i (Model.seeing (Told.relabel f) A) }

end Sylvanite.Cost
