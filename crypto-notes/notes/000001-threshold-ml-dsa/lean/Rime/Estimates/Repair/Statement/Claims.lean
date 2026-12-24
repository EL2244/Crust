import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Proof.Statement.Cd
/-! # Suites 7 and 11: the claims on the game with the specification's checks, on typed oracles

Rare ties this game to that of Model.Protocol by one term for a zero output. Bound, Counted, Quantum and Sized are the
claims of Proof.Statement and Proof.Statement.Small with this term. The adversary is the same program, so the rows of
the solvers apply as they stand (Solvers). tested and digested are two routes through key generation, which differ in
how a reduction reads corrupt coins.

The right sides end at grid MLWE at the seven rows of suite 7 and at ML-DSA-65's MLWE at the six rows of suite 11, at
SelfTargetMSIS or forgery under a uniform key, at MSIS for the strong win, at forgery of identity keys with an rnd
that the forger names, at IND-CCA of ML-KEM-1024 with the term slip, and at F as a PRF. Corruption is static, helpers
answer only a key that the new device published, and a flag counts as a release. Statement.IdentityClaims carries the
identity terms to EUF-CMA, Statement.Slip bounds slip by two numbers of the KEM, and Statement.Forgery carries the
bounds to the forgery game. Rime/Estimates/Statement.lean joins them and gives the limits. -/
open Rime.Estimates.Recorded Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound
variable [Caps]
open Classical Finset Shared.Games Common
open Rime.Estimates.Keygen (Pos)
/-- The chance of a zero output of the hash among the calls of honest code. -/
def zero {ρ : Row} (W : World ρ.n) (v : Gains) (N : ℕ) : ℝ :=
  max 0 (v.search 1 ((100 * ((Masked.setting ρ W).width + 1) ^ 2 + Rest.Share.work ρ) * (N + 2)) (1 / 2 ^ 256))
/-- Dropping the six checks costs at most zero. -/
def Rare : Prop := EachFlags fun ρ W _ _ _ => ∀ (A : Attacker (Masked.signer ρ W)) v N, v.Bounds Call.isOra A → Sends Call.isOra A N →
  (∀ c, (game _ c).chance A ≤ (Repair.game _ c).chance A + zero W v N) ∧
    (recorded _ Released).chance A ≤ (Recorded.game _ Released).chance A + zero W v N
variable (p : Route)
/-- The three wins, and the win on the challenge hash, are at most the terms at the gains v, plus zero. -/
def Under {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice)
    (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsFlags p C' x c ld A v N + zero W v N) ∧ (recorded _ Released).chance A ≤
    termsFlags p C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384)) + zero W v N
/-- The bound for any gains that the program meets, with at most N moves. -/
def Bound : Prop :=
  EachFlags fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → Under p C' ld x A v N
/-- The bound for a classical program with at most q oracle calls. -/
def Counted : Prop := EachFlags fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  Under p C' ld x A (Gains.counted q) N
/-- The bound for an adversary with q quantum calls in d layers and h classical calls, on the chance of its shadow. -/
def Quantum : Prop := EachFlags fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h →
  Sends Call.isOra A.shadow N → Under p C' ld x A.shadow (Gains.quantum q d h) N
/-- The game answers an oracle call by one call of a random oracle at the same input, with no draw and no change of state. -/
def Host : Prop := ∀ (G : Setting) (T : Signer G) c E z s,
  (game T c).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (recorded T E).host = (game T c).host
/-- Each win has a chance of at most 64 δ + 2^-100, under the premises in the header of Proof.Statement.Small: one run of
key generation by the party h, with no restart, the caps Capped, Moved and Within, lattice advantages under the key of at most δ for
a δ of at least 2^-73, and other advantages of at most δ / 2^29. At δ = 2^-73 this is 2^-67 + 2^-100, which is no
margin, since the caps count no work on lattices. -/
def Sized : Prop := ∀ δ : ℝ, 1 / 2 ^ 73 ≤ δ →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N,
  Fit C' ld → Capped W → Bound.Moved → Keeps A q d h N → ∀ c,
    HardFlags p C' ld c A.shadow (δ / 2 ^ 29) δ → (game _ c).chance A.shadow ≤ 64 * δ + 1 / 2 ^ 100 ∧
      (c = .released → (recorded _ Released).chance A.shadow ≤ 64 * δ + 1 / 2 ^ 100)
/-- The bounds on a route through key generation. -/
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Sized p
/-- The solvers that the terms name, but the key-only forger (End.Rows) and the program of slip, are quantum programs around the adversary, with counted calls (Rows). Names and Sides
give the side conditions of the boxes, the calls of each problem's own oracle and the laws of private oracles. -/
def Solvers : Prop := Rows p ∧ Names ∧ Sides p
/-- The bounds and the solvers on both routes. -/
def Claims : Prop := Rare ∧ Host ∧ Through Bound.tested ∧ Through digested ∧
  Solvers Bound.tested ∧ Solvers digested
end Rime.Estimates.Repair.Plain
