import Sylvanite.Spec.Ind.Claims
import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Spec.Traced.Final.QClaims
/-! The arguments of `Blinding`, or of another `form` of claims on clients, in each model. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme Ind
variable {P : Params} {C : Consts P} (form : Form Final.Bytes (RB Final.Bytes Block)) (n : Numbers) (verifiable : Prop)

section
variable {Leak : Type} {S : Scheme Final.Bytes (RB Final.Bytes Block) Leak} (X : S.ClientSim) (c : ℕ)

/-- With a random oracle; `c` is the price of completing a trace. -/
def IndRom (Γ : Play Rom Leak) : Prop :=
  form X Γ (fun e lim B => withCore X e lim B true) (fun A a _ => AtClients A a) (fun a => (a.told c).work)
    (fun q _ T => n.client q T) (fun _ => 0) verifiable fun R _ => R / 2 ^ n.e

/-- With a quantum random oracle. -/
def IndQrom (w : ℕ) {M : Reg Final.Bytes} (Γ : Play (Qrom M) Leak) : Prop :=
  form X Γ (fun e lim B => withCore X e lim B true) (fun A a _ => AtClients A a) (fun a => (a.told c).work)
    (fun q a T => n.qsessions q ((a.told c).light w) T) (fun _ => 0) verifiable fun R _ => n.qtries R

/-- With only Keccak-f ideal. The ideal world has a random oracle and the sponge simulator. -/
def IndPerm (l : ℕ) (Γ : Play Rpm Leak) : Prop :=
  form X Γ (fun e lim B => withCore X e lim (viaSim l B) true) (AtClientsP l) (fun a => (a.told c).work)
    (fun q _ T => n.client q T) slack verifiable fun R _ => R / 2 ^ n.e

end

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {cl : ClientCfg P K} {k : KeyCfg P}
  (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx) (lo hi c : ℕ)

def IndT [Dict] : Prop := ∀ m : Mode,
  IndRom form n verifiable (D.simL.addLeak (completeIn cx P lo hi c m)) c (tracedPlay D cx m)
def QIndT [Dict] (w : ℕ) (M : Reg Final.Bytes) : Prop := ∀ m : Mode,
  IndQrom form n verifiable (D.simL.addLeak (completeIn cx P lo hi c m)) c w (qtracedPlay D cx M m)
def IndP (l : ℕ) : Prop := ∀ m : Mode,
  IndPerm form n verifiable (D.simL.addLeak (completeP cx P lo hi c m)) c l (tracedPermPlay D cx.s.id m)
end Sylvanite.Impl.Code
