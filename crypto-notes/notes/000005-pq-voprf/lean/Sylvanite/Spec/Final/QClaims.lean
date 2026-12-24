import Sylvanite.Spec.Final.Data
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.PlayReductions
import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
/-!
The form of the claims in the quantum random-oracle model. The games and the counts are
those of Claims.lean; `n.hash` counts superposition queries too.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum

/-- The adversary holds the register `M` and queries the oracle on strings in superposition. -/
noncomputable abbrev Qrom (M : Reg Bytes) := qrom (Bridge.RB Bytes Block) M

/-- The count for key soundness and seeds: as `work`, but with `2 ^ w` for a session and `2 ^ 15`
for a Finalize. -/
def Count.light (n : Count) (w : ℕ) : ℕ :=
  n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 12 * (n.eval + n.load) + 2 ^ 5 * (n.value + n.check) +
    2 ^ w * (n.session + n.start) + 2 ^ 15 * (n.close + n.finish) + 2 ^ 10

/-- The cost of simulating `q` client sessions. -/
noncomputable def Numbers.qsessions (k : Numbers) (q h T : ℕ) : ℝ≥0∞ :=
  q / 2 ^ k.b + q * (q + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + 35 * h ^ 2 / 2 ^ num(level) + T ^ 3 / 2 ^ num(digestBits - 16)

/-- The same under keys from KeyGen, which need no proof. -/
noncomputable def Numbers.qmade (k : Numbers) (q h T : ℕ) : ℝ≥0∞ :=
  q / 2 ^ k.b + q * (q + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + q * h / 2 ^ num(digestBits / 2 - 9) + T ^ 3 / 2 ^ num(digestBits - 16)

/-- The gain from `R` rejected responses. -/
noncomputable def Numbers.qtries (k : Numbers) (R : ℕ) : ℝ≥0∞ := R * (513 / 512) / 2 ^ k.e

/-- A weighted count of the calls that can complete a bad challenge of a client proof or guess a
symbol. -/
def Count.sharp (n : Count) : ℕ := n.hash + 8 * n.eval + n.check

/-- The bound for servers with `u` keys and `e` requests; `a` is the advantage against the
assumptions, `h` is `Count.sharp`, `T` bounds all calls, and `rt` is the square root. -/
noncomputable def Numbers.qserver (k : Numbers) (g : ℕ) (a : ℝ≥0∞) (u e h T : ℕ) : ℝ≥0∞ :=
  u * (rt (k.K * a + g * h ^ 2 / 2 ^ num(level) + T / 2 ^ num(level - 15) + T ^ 3 / 2 ^ num(digestBits - 13)) +
    12 * T * rt e / 2 ^ num(digestBits / 2) + T / 2 ^ num(digestBits / 2 - 11) + 1 / 2 ^ 116) ^ 2

/-- Descriptions `r` of programs that attack the assumptions of `Z`: their advantage, and what they
use for `e` requests and `v` tests, when the forger's count is `T`. -/
class QRed (R : Type 1) (Z : outParam Suite) where
  adv : R → ℕ → ℝ≥0∞
  uses : R → (e v T : ℕ) → Prop

variable {Leak : Type} {M : Reg Bytes} (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim) (k : Numbers) (w : ℕ)

/-- One-more unforgeability, without direct evaluations or honest sessions. `red` names the
programs that attack Module-LWE and the PRF. -/
def QUnforgeable {Z : Suite} {R : Type 1} [QRed R Z]
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → R) (g : ℕ) : Prop :=
  ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T →
    Γ.servers (S.omu A) ≤ k.qserver g (QRed.adv (red n.key A) T) n.key n.eval n.sharp T ∧
      QRed.uses (red n.key A) n.eval n.check T

/-- What clients have in all suites. -/
structure QPrivate : Prop where
  /-- The free parts of the games mean what they should, for every hash function. -/
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work + 2 ^ 11 * n.session ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.qmade n.session (n.light w) T
  priv : ∀ A n T, AtClients A n → n.work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.qsessions n.start (n.light w) T
  sim : ∀ lim A n T, AtClients A n → n.work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim A true) ≤ k.qsessions n.start (n.light w) T
  key : ∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ k.qsessions 0 (n.light w) T

/-- What they have in the verifiable suites, when they stop after `R` errors. -/
structure QVerifiable : Prop where
  verif : ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ k.qtries R + k.qsessions n.start (n.light w) T
  uniq : ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ k.qtries R + k.qsessions n.start (n.light w) T
  exact : ∀ (R : ℕ) A n T, AtClients A n → n.work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R A true) ≤
      k.qtries R + k.qsessions n.start (n.light w) T
  popriv2 : ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      k.qtries R + 2 * k.qsessions n.start (n.light w) T
  batch : ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n →
    n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ k.qtries R + 2 * k.qsessions n.start (n.light w) T
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n →
    n.work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (k.qtries R + k.qsessions n.start (n.light w) T)

namespace Data
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (f : ℕ → Leak)

def QPrivate : Prop := Final.QPrivate Γ (D.spec.mapLeak f) (D.sim.mapLeak f) k w
def QVerifiable : Prop := Final.QVerifiable Γ (D.spec.mapLeak f) (D.sim.mapLeak f) k w
/-- The games of the specification. -/
noncomputable def qplay (M : Reg Bytes) : Play (Qrom M) Leak := (D.spec.mapLeak f).play D.good (Qrom M)
end Data

/-- The function `H`, with superposition queries. -/
noncomputable def qfixed (H : ∀ q, Bridge.RB Bytes Block q) (M : Reg Bytes) :
    Model Bytes (Bridge.RB Bytes Block) :=
  (fixed H).extend (E := Op _ M) (RE := OpR) (fun e => step Comp.ask (.inl e)) M.init
    (Qrom M).cost

/-- `S H` is played with the function `H`, as in `playMean`. -/
noncomputable def qplayMean (S : (∀ q, Bridge.RB Bytes Block q) →
      Scheme Bytes (Bridge.RB Bytes Block) Leak)
    (good : Bytes → Bytes → Comp Bytes (Bridge.RB Bytes Block) Bool) (M : Reg Bytes) :
    Play (Qrom M) Leak where
  servers A := mean fun H => ((S H).play good (qfixed H M)).servers A
  clients lim A := mean fun H => ((S H).play good (qfixed H M)).clients lim A
  pw g p A := mean fun H => ((S H).play good (qfixed H M)).pw g p A
  verif lim A := mean fun H => ((S H).play good (qfixed H M)).verif lim A
  uniq lim A := mean fun H => ((S H).play good (qfixed H M)).uniq lim A
  key A := mean fun H => ((S H).play good (qfixed H M)).key A

end Sylvanite.Final
