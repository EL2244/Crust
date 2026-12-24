import Common.Hops.Statement.Solver
import Moulin.Model.ReductionCalls
import MoulinUnaided.Whole.KeyWhole
/-! # Secrecy of an honest party's shares

This module defines a game in which the adversary does not forge. Instead it outputs a guess of the share that an
honest party of a committee holds in a stored share. The adversary names the stored share by its place in the list
only at the end of the game. The claim covers every such stored share. The simulator subtracts its own value of that
share from the guess and divides by the party's Lagrange coefficient. The result is a guess of the signing key, and
the simulator passes it to the ideal signer F_sign. The key guess is correct when the committee has T - 1 corrupt
parties. With fewer corrupt parties, the share is uniform given the view and the key. The bound is that of F_sign plus
the term checks G and a term of 1/q^1280. The term 1/q^1280 pays for a correct guess of a uniform share. The
SelfTargetMSIS term of F_sign is shown to be 0 here. The module also gives the MLWE solver for this game. -/
open Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Common (Gains Sends Layer)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The final output of the adversary in this game. It gives the place `no` of a stored share in the list of stored
shares. It also gives a guess of a share, either `x` modulo P or `y` modulo q. -/
inductive Leak | modP (no : ℕ) (x : Both Fp) | modQ (no : ℕ) (y : Vec 5 Fq)
/-- The win test of the game. The adversary wins if the list holds an entry at place `no` whose party is honest and
belongs to the committee of the stored share. The guess must also equal that party's share, modulo P for `modP` or
modulo q for `modQ`. -/
def leaked : Leak → State G → X Bool
  | .modP no x, s => pure (decide (∃ z ∈ s.stored[no]?, z.1 ∈ G.on z.2.home \ G.C ∧ x = (s.sh z.2 z.1).v.s))
  | .modQ no y, s => pure (decide (∃ z ∈ s.stored[no]?, z.1 ∈ G.on z.2.home \ G.C ∧ y = s.sq z.2 z.1))
/-- The last step of the simulator. It subtracts its own share of the named party from the guess and divides the
difference by the party's Lagrange coefficient in the committee. For a guess modulo q, it computes s2 as t - A s1
after it queries the oracle for A at the seed rho. It then outputs no forgery and adds the resulting key guess to the
key guesses it has already found. -/
def Sim.leak : Leak → Sim G → Boxed Output
  | .modP no x, m => pure ⟨none, (m.s.stored[no]?.map fun z => let y := (lag Fp z.2.home z.1)⁻¹ • (x - (m.s.sh z.2 z.1).v.s)
      (z.2.of, fun i => (y.1 i).valMinAbs, fun i => (y.2 i).valMinAbs)).toList ++ m.found⟩
  | .modQ no y, m => m.s.stored[no]?.elim (pure ⟨none, m.found⟩) fun z => (fun A =>
      let s1 := (lag Fq z.2.home z.1)⁻¹ • (y - m.s.sq z.2 z.1)
      ⟨none, (z.2.of, centred s1, centred (z.2.T - A.app s1)) :: m.found⟩) <$> boxed (call (Ora.a z.2.rho))
def simLeak (G : Setup) : Layer Unit (Call.Reply (G := G)) Leak Unit Proof.Box.Call.Reply Output :=
  { σ := Sim G, Z := Empty, V := Nothing, ν := (sim G).ν, first := (sim G).first, host := (sim G).host
    last := fun o m => below (Sim.leak o m) }
def Simulated' : Prop := ∀ (G : Setup) (A : Attacker G Leak), G.Ok →
  (game leaked).chance A ≤ (Proof.Box.signs G.caps).chance ((simLeak G).run A) + checks G + 1 / q ^ 1280
def Kept (G : Setup) (L : Chain.Constants) (a : ℝ) (v : Gains) (M : ℕ) (A : Attacker G Leak) : Prop := (game leaked).chance A ≤
  checks G + 1 / q ^ 1280 + Chain.bound G.caps L a (v.under id (1024 * (M + 2))) (32 * (M + 2)) ((simLeak G).run A)
def Hidden : Prop := Each fun G L a => (∀ A v M, v.Bounds Call.isOra A → Sends Call.isOra A M → Kept G L a v M A) ∧
  (∀ A n M, (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → Kept G L a (Gains.counted n) M A) ∧
  ∀ (A : Quantum.Attacker Unit (Call G) Call.Reply Leak) n d h M, A.Caps Call.isOra 1 n d h →
    Sends Call.isOra A.shadow M → Kept G L a (Gains.quantum n d h) M A.shadow
open Moulin.Proof.Chain in
def Solved : Prop := ∀ (G : Setup) κ, let C := G.caps
  (∀ A, Shared.Gauss.selfTarget ((toSis C).run ((toCore C).run ((toOne C κ).run ((simLeak G).run A)))) = 0) ∧
  Hop.Solver ((simLeak G).comp ((toOne C κ).comp ((toCore C).comp (toKey C)))) Call.isOra (fun _ => false)
    (fun A => (toKey C).run ((toCore C).run ((toOne C κ).run ((simLeak G).run A))))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) 2 4522 True
def Secret : Prop := Simulated' ∧ Hidden ∧ Solved
end MoulinUnaided.Box
