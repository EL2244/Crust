import Fips.Lanes
import Calls.Base
/-! The model of the random permutation: states, the sponge over a permutation, the law of the permutation, and games. -/
namespace Threshold.Sponge
open Skel Classical
open E2E (Y)

/-- The state of 200 bytes. -/
abbrev St := Fin 200 → Fin 256
def mix (s : St) (b : Bytes) : St := fun i => s i ^^^ .ofNat 256 (b.getD i 0)
def rate : Dom → Nat | .shake128 => 168 | _ => 136
def padded : Dom → Bytes → Bytes
  | .cshake, M => Keccak.pad 136 0x04 (Keccak.cshakePrefix ++ M)
  | d, M => Keccak.pad (rate d) 0x1F M
/-- The three functions, with π in the place of Keccak-f[1600] (FIPS 202, Algorithm 8). -/
def sponge (π : St → St) : XQ → Y
  | (.cshake, M, j), i => Keccak.over π 136 0x04 (Keccak.cshakePrefix ++ M) (64 * j + i)
  | (d, M, j), i => Keccak.over π (rate d) 0x1F M (64 * j + i)

/-- The uniform law on the permutations that hold the pairs T. -/
noncomputable def perms (T : List (St × St)) : Dist (St → St) :=
  .unif ((MM.univ (St → St)).filter fun π => (∀ x y, π x = π y → x = y) ∧ ∀ e ∈ T, π e.1 = e.2)
/-- Calls of the permutation (true) and of its inverse (false). -/
abbrev PQ := Bool × St
noncomputable def answer (π : St → St) : PQ → St
  | (true, x) => π x
  | (false, y) => epsilon fun x => π x = y

/-- The chance that A wins the game with these steps, start and test. π is drawn first. A may call it in both directions, the steps
may depend on it, and the three functions are the sponge over it. -/
noncomputable def wins {C R W F : Type} (T : List (St × St)) (step : (St → St) → W → C → Orc (R × W)) (w : W)
    (won : F → W → Orc Bool) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Rat :=
  (perms T).E fun π =>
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

/-- The state as 25 words of 8 bytes, the low byte first. -/
def lanesOf (s : St) : Array Nat :=
  Array.ofFn (n := 25) fun j => (List.ofFn (n := 8) fun b => (s ⟨8 * j + b, by omega⟩).val).foldr (· + 256 * ·) 0
/-- Keccak-f[1600] on bytes, and the pair that the code for cSHAKE256 holds as a table: the first block and the state after it. -/
def keccakF : St → St := Keccak.onBytes
def firstBlock : St := mix (fun _ => 0) Keccak.cshakePrefix
def pinned : List (St × St) := [(firstBlock, keccakF firstBlock)]
end Threshold.Sponge
