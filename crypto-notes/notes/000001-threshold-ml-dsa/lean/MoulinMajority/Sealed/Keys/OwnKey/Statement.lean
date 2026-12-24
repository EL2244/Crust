import MoulinMajority.Sealed.Keys.Stored.Statement
/-! # Key runs under the sealed layer: approvals excuse a message under their own public key alone

The goal of `Keys/Layer` excuses a message once a signing set has approved it on a stored sharing with the number of the same key generation. It does not compare the
public keys. The goal here also asks for the same seed ρ and the same full vector t, which fix the public key of FIPS 204. Two stored sharings with one number and two public keys are torn
(`Keys/Stored`), so the stricter goal costs the bound on forgery of `Keys/Claims` plus the bound on torn shares. The terms of the layer then stand twice, beside 2^-329
more for each run and 2^-146 more for each key that the caps allow. All limits of these two files hold here, and `Keys/Algorithm` names the circuit behind the first
term of the quantum bound.

The same public key is not the same committee. A resharing needs no approval in the model, so approvals of any committee to which the network moved the key excuse a
message that no member of the first committee approved. One honest party that stores is enough, those that approve need hold no share, and an old committee
excuses for good, where the specification asks for approvals of a move. Each chance up to 2^-93 meets the quantum bound at 2^128 calls in 2^32 layers. This bound is empty once calls times layers reach
2^253, and the classical one from about 2^254.6 calls (by hand). A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key), or keys times classical calls 2^226.
No witness signs under this goal, and no run that separates the two goals is given, so no claim shows that a chance changes. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (holding)
variable {G : Setup} {W : Wire G}

/-- All honest parties of some signing set approved the message, for a stored sharing of the same key generation with the same public key. -/
def ExcusedHere (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) : Prop := ∃ key' S ts, Stored w key' ∧ key'.keyNo = key.keyNo ∧
  (key'.rho, key'.t) = (key.rho, key.t) ∧ S ⊆ G.members key'.committee ∧ G.threshold key'.committee ≤ #S ∧
  ∀ j ∈ S \ G.corrupt, w.Approved j ⟨holding G Unit (formOf W).level [key'] key', S, msg, .attempts ts⟩
def forgedHere (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Budget g.log ∧ Capped g.log)
/-- The chance of such a forgery, and that of torn shares, for one adversary. -/
def forgeryHere (W : Wire G) (A : Threshold.Adversary (layered W) Claim) : ℝ := (model W).adv (.random (Oracle.law G)) G.corrupt forgedHere A
def tearing (W : Wire G) (A : Threshold.Adversary (layered W) Claim) : ℝ := (model W).adv (.random (Oracle.law G)) G.corrupt (fun _ => parted ()) A

/-- The stricter goal is won at least as often, and at most by the chance of torn shares more. -/
def Between : Prop := ∀ (G : Setup) (W : Wire G) A, forgery W A ≤ forgeryHere W A ∧ forgeryHere W A ≤ forgery W A + tearing W A
/-- Against a classical adversary with n calls. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (W : Wire G) n M A, Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let c := n + own G M
  forgeryHere W A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
    checkError G + G.maxKeys / 2 ^ 146 + 2 * addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Claim),
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M; let x := rootTerm v G c M; let e := addedTerm v G c M
  forgeryHere W A.shadow ≤ (√(loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + e) + x) ^ 2 + (√(checkError G + G.maxKeys / 2 ^ 146 + e) + x) ^ 2
/-- The term for torn shares in `Between` is the risk of `Keys/Stored` for the adversary with its output dropped. -/
def TearingIsRisk : Prop := ∀ (G : Setup) (W : Wire G) (A : Threshold.Adversary (layered W) Claim), tearing W A = risk W parted fun i => (fun _ => ()) <$> A i
/-- Such a forgery with at most e forked parties in each session, where f + e is below the threshold, lies within the budget. -/
def BorneHere : Prop := ∀ (G : Setup) (W : Wire G) (e : ℕ → ℕ) A, G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun (f : Claim) g => do
    pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤ forgeryHere W A
/-- The quantum bound is at least 2^-93 at 2^128 calls in 2^32 layers, and at least 1 at 2^128 calls in 2^125 layers. -/
def FloorsHere : Prop := ∀ (G : Setup) (h c M : ℕ) (a b : ℝ), let bound (d : ℕ) := let x := rootTerm (Gains.quantum (2 ^ 128) d h) G c M; (√a + x) ^ 2 + (√b + x) ^ 2
  1 / 2 ^ 93 ≤ bound (2 ^ 32) ∧ 1 ≤ bound (2 ^ 125)
end MoulinMajority.Sealed.Keys
