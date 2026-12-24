import Fips.Keccak
import Game.Oracles
/-! The model of the random permutation: states, the sponge over a permutation, the law of the permutation, and games. -/
namespace MlDsa.Sponge
open Skel Classical
open Problems (Y)

/-- The state of 200 bytes. -/
abbrev St := Keccak.St
def mix (s : St) (b : Bytes) : St := fun i => s i ^^^ .ofNat 256 (b.getD i 0)
def rate : Dom → Nat | .shake128 => 168 | _ => 136
def padded (d : Dom) (M : Bytes) : Bytes := Keccak.pad (rate d) 0x1F M
/-- The two functions, with π in the place of Keccak-f[1600]. -/
def sponge (π : St → St) : XQ → Y := fun (d, M, j) i => Keccak.over π (rate d) 0x1F M (64 * j + i)
/-- Keccak-f[1600] on bytes. -/
def keccakF : St → St := Keccak.onBytes

/-- The uniform law on the permutations. -/
noncomputable def perms : Dist (St → St) :=
  .unif ((FinSum.univ (St → St)).filter fun π => ∀ x y, π x = π y → x = y)
/-- Calls of the permutation (true) and of its inverse (false). -/
abbrev PQ := Bool × St
noncomputable def answer (π : St → St) : PQ → St
  | (true, x) => π x
  | (false, y) => epsilon fun x => π x = y

/-- The chance that A wins the game with these steps, start and test. π is drawn first. A may call it in both directions, the steps
may depend on it, and the two functions are the sponge over it. -/
noncomputable def wins {C R W F : Type} (step : (St → St) → W → C → Orc (R × W)) (w : W)
    (won : F → W → Orc Bool) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Rat :=
  perms.E fun π =>
    let both (w : W) : C ⊕ PQ → Orc ((R ⊕ St) × W)
      | .inl c => (step π w c).map fun r => (.inl r.1, r.2)
      | .inr p => .ret (.inr (answer π p), w)
    (((A.via both w).bind fun r => won r.1 r.2).run (fun (_ : Unit) q => .pure (sponge π q, ())) ()).Pr (·.1)
/-- The term of the sponge for N calls of the permutation. -/
def term (N : Nat) : Rat := ((N : Rat) + 1) / 2 ^ 254 + ((N : Rat) + 1) ^ 2 / 2 ^ 509
def isPerm {C : Type} : C ⊕ PQ → Nat | .inl _ => 0 | .inr _ => 1
/-- A cost of commands, with calls of the permutation free. -/
def onCmd {C : Type} (c : C → Nat) : C ⊕ PQ → Nat | .inl x => c x | .inr _ => 0
/-- Every output has the property P. -/
def Ends {Q A α : Type} (P : α → Prop) : Prog Q A α → Prop
  | .ret a => P a
  | .ask _ k => ∀ a, Ends P (k a)
  | .coin d k => ∀ b, d.Supp b → Ends P (k b)
end MlDsa.Sponge
