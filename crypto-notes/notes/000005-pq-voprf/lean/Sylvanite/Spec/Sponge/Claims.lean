import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Sponge.Lift
import Sylvanite.Spec.Sponge.Keccak
/-!
The claims when only Keccak-f[1600] is ideal. The bounds are those of
Spec/Final/Claims for the adversary `viaSim l A`, plus `slack N` for each world that is played with
the permutation. In the ideal worlds of `poprf`, `sim` and `exact` the hash function is a random
oracle and the sponge simulator answers the permutation.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme

/-- SHAKE256 over a random permutation, which the adversary may call in both directions. -/
noncomputable abbrev Rpm : Model Bytes (Bridge.RB Bytes Block) := Shake.sponge.rpm

variable {G : Type} {RG : G → Type} {α Leak : Type}

/-- `A` with the sponge simulator for `l` blocks answering its calls of the permutation. -/
noncomputable abbrev viaSim (l : ℕ) (A : Rpm.Adv G RG α) : Rom.Adv G RG α :=
  (Shake.sponge.emul l).adv A

/-- The price of a call of the servers, in calls of the permutation. -/
def Srv.keccaks : Srv → ℕ
  | .key (some (_, label)) => 2 ^ 57 + label.length / 136
  | _ => 2 ^ 57

/-- Counts the labels with which a key derivation may hash more than `l` blocks. -/
def Srv.long (l : ℕ) : Srv → ℕ
  | .key (some (_, label)) => if l < label.length / 136 + 2 then 1 else 0
  | _ => 0

/-- `A` stays within `n`, where a call of the permutation counts as a hash call. `N` bounds its calls
of the permutation, plus the blocks that it hashes, plus `2 ^ 57` for each call of an honest party.
That price covers the party and its share of the game's final checks, in a form of the
specification that hashes only short strings and plays as the code does over every permutation.
The hash inputs and labels of `A` fit in `l` blocks; longer strings it can hash through the
permutation. All bounds hold whatever the answers are, so `A` must test the length of an answer
before it hashes it. -/
structure WithinP (l : ℕ) (A : Rpm.Adv G RG α) (s : G → List Srv) (c : G → List (Cli Unit))
    (n : Count) (N : ℕ) : Prop extends Within A s c n where
  keccaks : A.Cost (Sum.elim Shake.sponge.calls fun q =>
    ((s q).map Srv.keccaks).sum + 2 ^ 57 * (c q).length) N
  short : A.Cost (Sum.elim (Shake.sponge.long l) fun q => ((s q).map (Srv.long l)).sum) 0

abbrev AtServersP {RG' : Srv → Type} (l : ℕ) (A : Rpm.Adv Srv RG' α) :=
  WithinP l A ([·]) fun _ => []
abbrev AtClientsP {I} {RG' : Cli I → Type} (l : ℕ) (A : Rpm.Adv (Cli I) RG' α) :=
  WithinP l A (fun _ => []) ([·.shape])

noncomputable def slack (N : ℕ) : ℝ≥0∞ := N ^ 2 / 2 ^ 512

variable {Z : Suite} [Nonempty (Fin Z.P.m)] (l : ℕ) (Γ : Play Rpm Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim) (L : S.Last)
  (Y : Simulator Rom Rom Leak) (C : Z.Setup) (red : Reductions Z Leak) (k : Numbers)

structure SecureP : Prop where
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ ∀ sk t x,
    ((S.evaluate sk t x).eval H).map Prod.snd =
      ((L.point sk t x).eval H).map (Option.map fun q => L.out q (H q))
  /-- `2 ^ 22` pays for the last test of the forgery. -/
  omu : ∀ A n N T, AtServersP l A n N → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    n.work ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key (viaSim l A))) n.key T +
      slack (N + 2 ^ 22) ∧ Uses C (red.omu n.key (viaSim l A)) T n.eval n.check
  poprf : ∀ A n N T, AtServersP l A n N → 0 < n.key → n.work + 6 * n.hash ≤ T →
    gap (Γ.servers A) (S.ideal ((Shake.sponge.emul l).simulator Y) A true) ≤
      k.server (against C (red.prf n.key (viaSim l A))) n.key T + k.client n.session T + slack N ∧
      Uses C (red.prf n.key (viaSim l A)) T n.eval n.hash
  omuAll : ∀ A n N T, AtServersP l A n N → 0 < n.key → n.work + 6 * n.hash ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.prf n.key (S.omu (viaSim l A)))) n.key T +
      k.client n.session T + slack (N + 2 ^ 22) ∧
      Uses C (red.prf n.key (S.omu (viaSim l A))) T n.eval n.hash
  password : ∀ g p A n N T, WithinP l A Pw.srvCalls Pw.cliCalls n N → 0 < n.key →
    n.work + 6 * n.hash ≤ T →
    Γ.pw g p A ≤ p + k.server (against C (red.pw n.key g p (viaSim l A))) n.key T +
      k.client n.session T + k.client n.start T + slack N ∧
      Uses C (red.pw n.key g p (viaSim l A)) T n.eval n.hash
  popriv1 : ∀ A n N T, WithinP l A Pop1.calls (fun _ => []) n N → n.work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T + 2 * slack N
  priv : ∀ A n N T, AtClientsP l A n N → n.work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T + 2 * slack N
  sim : ∀ lim A n N T, AtClientsP l A n N → n.work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim (viaSim l A) true) ≤
      k.client n.start T + slack N
  key : ∀ A n N T, AtClientsP l A n N → n.work ≤ T → Γ.key A ≤ k.client 0 T + slack N

structure VerifiableP : Prop where
  verif : ∀ (R : ℕ) A n N T, AtClientsP l A n N → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
  uniq : ∀ (R : ℕ) A n N T, AtClientsP l A n N → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
  exact : ∀ (R : ℕ) A n N T, AtClientsP l A n N → n.work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R (viaSim l A) true) ≤
      R / 2 ^ k.e + k.client n.start T + slack N
  popriv2 : ∀ (R : ℕ) A n N T, WithinP l A (fun _ => []) Pop2.calls n N → n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
  batch : ∀ (R m b b' : ℕ) A n N T, b < m → b' < m → WithinP l A (fun _ => []) Batch.calls n N →
    n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤
      R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n N T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → WithinP l A (fun _ => []) Unlink.calls n N →
    n.work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T) + slack N

end Sylvanite.Final
