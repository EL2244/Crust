import Meta.Num
import Sylvanite.Spec.Leak.QExtra
import Sylvanite.Spec.Final.QClaimsSearch
/-!
The claims of Spec/Final/QClaims.lean with `c` more hash calls counted for each check of a
request and `8 c` for a key.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum
variable {Leak : Type} {M : Reg Bytes} (c : ℕ) (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim) (k : Numbers) (w : ℕ)
  {Z : Suite} [Nonempty (Fin Z.P.m)]

def QUnforgeableAt {R : Type 1} [QRed R Z]
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → R) (g : ℕ) : Prop :=
  ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    (n.told c).hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T →
    Γ.servers (S.omu A) ≤ k.qserver g (QRed.adv (red n.key A) T) n.key n.eval (n.told c).sharp T ∧
      QRed.uses (red n.key A) n.eval n.check T

structure QPrivateAt : Prop where
  /-- The free parts of the games mean what they should, for every hash function. -/
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → (n.told c).work + 2 ^ 11 * n.session ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.qmade n.session ((n.told c).light w) T
  priv : ∀ A n T, AtClients A n → (n.told c).work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.qsessions n.start ((n.told c).light w) T
  sim : ∀ lim A n T, AtClients A n → (n.told c).work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim A true) ≤ k.qsessions n.start ((n.told c).light w) T
  key : ∀ A n T, AtClients A n → (n.told c).work ≤ T → Γ.key A ≤ k.qsessions 0 ((n.told c).light w) T

structure QVerifiableAt : Prop where
  verif : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ k.qtries R + k.qsessions n.start ((n.told c).light w) T
  uniq : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ k.qtries R + k.qsessions n.start ((n.told c).light w) T
  exact : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R A true) ≤
      k.qtries R + k.qsessions n.start ((n.told c).light w) T
  popriv2 : ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      k.qtries R + 2 * k.qsessions n.start ((n.told c).light w) T
  batch : ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n →
    (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ k.qtries R + 2 * k.qsessions n.start ((n.told c).light w) T
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n →
    (n.told c).work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (k.qtries R + k.qsessions n.start ((n.told c).light w) T)

end Sylvanite.Final
