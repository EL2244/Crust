import LowerBounds.Rounds.Statement.Network
/-! # In one round, a coalition that follows the protocol is enough

The birthday forger follows the protocol and only picks its message. In one round (`D = 2`) the forger with a guess can
be made to follow it too. It lets ticks 0 and 1 run untouched, and changes only the coordinator's last step, whose result
no other host sees. If a session signs at a point that was queried at ticks 0 or 1, the coordinator and one signer list
it: the early steps of both come before any word from another host. So the bound on one round holds against parties
that send only what the protocol prescribes, and that know or fix their coins for the session before they pick the
message. It says nothing of an observer who sees coins only when they are drawn. The claims are in the row model and
count calls for a given conversion, which must be efficient. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)

/-- The network after ticks 0 and 1 of a session with deadline 2. -/
def firstTicks (μ : M) (ω : Ω) : Tree (Fin n) W Y (Config n St Msg) := N.upTo μ (N.Useful 2) (N.init ω) 2
/-- The coordinator's last step from there, with its output. What the step sends is left out: a forger that must send it
runs the step once more on the true row. -/
def lastStep (μ : M) (x : Config n St Msg) : Tree Unit W Y (Option (Y × Z)) :=
  (N.step μ N.coord (x.st N.coord) (N.inbox x N.coord)).map fun r => N.out r.1
/-- A host of `F` queries the point `w` at tick 0 or 1. -/
def AsksEarly (F : Fin n → Prop) (μ : M) (ω : Ω) (R : W → Y) (w : W) : Prop :=
  ∃ g, F g ∧ (w, g) ∈ (N.firstTicks μ ω).tr R
/-- The chances of the forgers that change the coordinator's last step alone, summed over the guesses `0, .., q`. -/
def quiet [Fintype Ω] [Fintype W] [Fintype Y] (q : ℕ) (μ : M) : ℝ :=
  ∑ t ∈ range (q + 1), pr fun x : Ω × (W → Y) × (W → Y) => (N.fmt (N.key x.1)).Valid x.2.2
    (redirect (fun _ => False) x.2.1 x.2.2 t (N.lastStep μ ((N.firstTicks μ x.1).run x.2.1)))
end Network

/-- **Someone hashes early.** A session that signs by tick 2 does so at a point that some host queries at tick 0 or 1,
but for the chances of the forgers that change the coordinator's last step alone. -/
def HashesEarly : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (q : ℕ) (E : Ω → (W → Y) → W → Prop) (μ : M),
    (∀ ω R, ((N.session μ (N.Useful 2) (N.init ω) 2).tr R).length ≤ q) →
    N.signs 2 E μ - N.quiet q μ ≤ N.signs 2 (fun ω R w => E ω R w ∧ N.AsksEarly (fun _ => True) μ ω R w) μ

/-- **One round against parties that follow the protocol.** Let there be at least three hosts, and let `η` bound the
forgers that change the coordinator's last step alone. Let each session sign by tick 2 with chance at least `σ`, with a
signature that moves for the coordinator with any other host `g`, if one of the two queries the point at tick 0 or 1.
Let `K` count the useful queries of both, those of the coordinator's last step among them, and let `Q` bound the calls of
set-up and session, which the row model does not count. Then for some `g` the birthday forger that holds the coordinator and `g` costs under
$2^{192}$ calls for each success at ML-DSA-65, unless $K q P / p^2 \gt 2^{154.6}$ with $p = (\sigma - \eta)/(n - 1)$. -/
def Follows65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (K q Q : ℕ)
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let pair : Fin n → Fin n → Prop := fun g h => h = N.coord ∨ h = g
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ g, g ≠ N.coord → N.Bounded 2 (N.others g) (pair g) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 3 ≤ n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs 2 (fun ω R w => ∀ g, g ≠ N.coord → N.AsksEarly (pair g) μ ω R w →
      N.Moves 2 (N.others g) T μ ω R w) μ) →
    (∀ μ, N.quiet q μ ≤ η) → K * q * P / ((σ - η) / (n - 1)) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ g, g ≠ N.coord ∧ ∃ Λ : Lister (N.against 2 (N.others g)) K q,
      Λ.prog = N.lister 2 (N.others g) (pair g) T.cls ∧ (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

end LowerBounds.Rounds
