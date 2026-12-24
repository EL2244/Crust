import SpongeEnd.Stmt
/-! The game with the clock and adaptive corruption, over the permutation. -/
namespace Threshold.Moulin.Perm
open Skel Processor Sponge

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat) (φ : OneOracle.Form)
noncomputable def ticking (W : Num → Com) (C : Clock) := Sponge.wins pinned
  (fun π => adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT (machineP B code at_ π c.2) W C s c.1) (W, start _, {})
  fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2
/-- Ticks are free, and the coins of a start have 8 bytes more than the seed. -/
def untimed (f : CmdOn ι → Nat) : TimedOn ι → Nat
  | (.tick _, _) => 0
  | (.base (.start p e d a b inp seed), x) => f (.start p e d a b inp (seed ++ .replicate 8 0), x)
  | (.base c, x) => f (c, x)
/-- As SecureOnTG. -/
def SecureT (red : Nat → (Num → Com) → Clock → AdvP (Adaptive (TimedOn ι)) (Ans ⊕ Loot Lang.Store) → Size → Nat → Red OpenAt) : Prop :=
  ∀ m W C A z l ν, (∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) → Stays W m → 0 < C.per →
    Keeps B code (fun f => Adaptive.cost (untimed f)) A z l → Under φ (ticking B code at_ W C A) (red m W C A z l) m z l ν
end Threshold.Moulin.Perm
