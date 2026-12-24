import Signer.WrapIdeal
import Leaky.RedDef
/-! The propositions that the reductions decide by classical logic have bounded tests. The definitions below are compiled, so they
use no choice. -/
namespace MlDsa.Signer.Decided
open Skel Skel.Q Spec
open Problems (Y Env Mat Rho Sol)
open Sig.Polys (Rq)
open Cover (Rets)

/-- One pass over the streams. -/
def short {α : Type} (A : List (List α)) : Decidable (Short A) := by unfold Short; infer_instance
/-- One pass over the coefficients. -/
def hint (ct₀ r : Nat → Rq) : Decidable (hintOk ct₀ r) := by unfold hintOk; infer_instance
/-- The names of signing calls: 32 bytes and a string. -/
def name : DecidableEq (Seed × Bytes) := fun a b =>
  decidable_of_iff ((∀ i, a.1 i = b.1 i) ∧ a.2 = b.2) ⟨fun h => Prod.ext (funext h.1) h.2, fun h => h ▸ ⟨fun _ => rfl, rfl⟩⟩
/-- 256 coefficients. -/
def ring : DecidableEq Rq := fun a b =>
  decidable_of_iff (∀ j, j < 256 → (a.coeff j).val = (b.coeff j).val)
    ⟨fun h => Sig.NP.ext_coeff fun j hj => Fin.ext (h j hj), fun h _ _ => h ▸ rfl⟩
/-- x solves some instance, so its w1 is in range at all places. -/
def Sound (x : Sol) : Prop := ∃ A t c, x.Ok A t c
/-- For such an x, three bounded tests remain. -/
def solves (A : Mat) (t) (c) (x : Sol) (h : Sound x) : Decidable (x.Ok A t c) := by
  have := ring
  unfold Sol.Ok
  exact decidable_of_iff' _ (and_iff_right (h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.1))

theorem claim_ok (E : Env) (k r) : Rets (·.Ok (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC r.1.2.2.nat))) (claim E k r) := by
  unfold claim
  split
  · next e => exact Cover.rets_map _ fun μ => Problems.PK.solOf_ok E k _ e μ
  · exact Cover.rets_fail _
theorem claim_sound (E : Env) (k r) : Rets Sound (claim E k r) := (claim_ok E k r).mono fun _ h => ⟨_, _, _, h⟩
/-- **The distinguishers test only such x.** -/
theorem simulate_sound (A : Adv) (x : Env × Orc.Pad × Rho) (t) :
    Rets (Sound ·.1) (simulate A x t) ∧ Rets (Sound ·.1) (Leaky.simulate A x t) :=
  ⟨Sd.rets_via (Cover.rets_bind _ fun r => claim_sound _ _ r) _ _, Sd.rets_via (Cover.rets_bind _ fun r => claim_sound _ _ r) _ _⟩
/-- **A call of the tables in superposition is the permutation of basis states that it names**: the test in insOf passes. -/
theorem land_call {G : Reg XQ Y} {Q A α : Type} (E : Env) (pad : Orc.Pad) (u) (k : QP G Q A α) :
    ∃ I : Ins (reg G) Unit, land E pad (.qry u k) = .meas I (fun _ => .qry [] (land E pad k)) ∧ I.l = [()] ∧
      ∀ v, (reg G).app (I.M ()) v = fun b => v ((Orc.known E pad (G.pt b)).elim b (G.act · b)) :=
  ⟨_, rfl, Sd.Hd.ins_perm (R := reg G) (Quant.Up.turn_turn (R := G) E pad), fun v => by
    rw [Quant.Up.insOf_M]; exact Quant.Up.app_perm (G := reg G) (Quant.Up.turn (R := G) E pad) v⟩
end MlDsa.Signer.Decided
