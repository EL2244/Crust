import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Spec.Leak.Data
/-!
The claims of Spec/Leak/ExtraClaims.lean when only Keccak-f[1600] is ideal. The price of an honest
call in `N` also covers the hash calls that complete its leakage.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme

variable {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)] (c l : ℕ) (Γ : Play Rpm Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim) (L : S.Last)
  (Y : Simulator Rom Rom Leak) (C : Z.Setup) (k : Numbers) (red : Forgers Z Leak)

/-- `SecureP`, with `c` more hash calls counted for each check of a request and `8 c` for a key. -/
structure SecurePAt : Prop where
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ ∀ sk t x,
    ((S.evaluate sk t x).eval H).map Prod.snd =
      ((L.point sk t x).eval H).map (Option.map fun q => L.out q (H q))
  /-- `2 ^ 22` pays for the last test of the forgery. -/
  omu : ∀ A n N T, AtServersP l A n N → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    (n.told c).work ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key (viaSim l A))) n.key T +
      slack (N + 2 ^ 22) ∧ Uses C (red.omu n.key (viaSim l A)) T n.eval n.check
  poprf : ∀ A n N T, AtServersP l A n N → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
    gap (Γ.servers A) (S.ideal ((Shake.sponge.emul l).simulator Y) A true) ≤
      k.server (against C (red.prf n.key (viaSim l A))) n.key T + k.client n.session T + slack N ∧
      Uses C (red.prf n.key (viaSim l A)) T n.eval (n.told c).hash
  omuAll : ∀ A n N T, AtServersP l A n N → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.omuAll n.key (viaSim l A))) n.key T +
      k.client n.session T + slack (N + 2 ^ 22) ∧
      Uses C (red.omuAll n.key (viaSim l A)) T n.eval (n.told c).hash
  password : ∀ g p A n N T, WithinP l A Pw.srvCalls Pw.cliCalls n N → 0 < n.key →
    (n.told c).work + 6 * (n.told c).hash ≤ T →
    Γ.pw g p A ≤ p + k.server (against C (red.pw n.key g p (viaSim l A))) n.key T +
      k.client n.session T + k.client n.start T + slack N ∧
      Uses C (red.pw n.key g p (viaSim l A)) T n.eval (n.told c).hash
  popriv1 : ∀ A n N T, WithinP l A Pop1.calls (fun _ => []) n N → (n.told c).work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T + 2 * slack N
  priv : ∀ A n N T, AtClientsP l A n N → (n.told c).work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T + 2 * slack N
  sim : ∀ lim A n N T, AtClientsP l A n N → (n.told c).work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim (viaSim l A) true) ≤
      k.client n.start T + slack N
  key : ∀ A n N T, AtClientsP l A n N → (n.told c).work ≤ T → Γ.key A ≤ k.client 0 T + slack N

/-- `VerifiableP`, likewise. -/
structure VerifiablePAt : Prop where
  verif : ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
  uniq : ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
  exact : ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R (viaSim l A) true) ≤
      R / 2 ^ k.e + k.client n.start T + slack N
  popriv2 : ∀ (R : ℕ) A n N T, WithinP l A (fun _ => []) Pop2.calls n N → (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
  batch : ∀ (R m b b' : ℕ) A n N T, b < m → b' < m → WithinP l A (fun _ => []) Batch.calls n N →
    (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤
      R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n N T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → WithinP l A (fun _ => []) Unlink.calls n N →
    (n.told c).work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T) + slack N

end Sylvanite.Final

namespace Sylvanite.Final.Data
open Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) {Leak : Type}
  (E : View → Comp Bytes (Bridge.RB Bytes Block) (Sylvanite.Leak.Shown → Leak)) (c l : ℕ)
  (Γ : Play Rpm Leak) (n : Numbers)

/-- For the parties of Spec/Leak/Data.lean, with their leakage completed by `E`. -/
def SecurePT [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] : Prop :=
  SecurePAt (Z := C.suite _) c l Γ (D.specL.addLeak E) (D.simL.addLeak E) (D.lastL.addLeak E)
    ((D.specL.simulator D.lastL D.simL (M := Rom)).addLeak E)
    (D.setup fun _ _ => pure (emptyTag, [])) n (D.redL.own.told D.specL E)

def VerifiablePT : Prop := VerifiablePAt c l Γ (D.specL.addLeak E) (D.simL.addLeak E) n

end Sylvanite.Final.Data
