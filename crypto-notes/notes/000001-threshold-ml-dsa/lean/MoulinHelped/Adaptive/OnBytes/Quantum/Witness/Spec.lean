import MoulinHelped.Adaptive.OnBytes.Quantum.Statement
import MoulinHelped.Adaptive.OnBytes.Witness.Spec
/-! # Witnesses, controls and sizes for the quantum bounds on bytes

These claims show that the premises of the step for ML-KEM can be met with a bound that says something, that the premise on ciphertexts and the
advantages are needed, and how large the terms are. The KEM of the examples is a toy whose ciphertext holds its secret. The adversaries of the
witnesses query the oracles in superposition and let hosts fall, and they start no run.

Limits. A small bound on the advantages is shown at one place alone, where no key generation can start, so the witness lies next to the case of no pair,
in which each adversary meets the premise at 0. No claim shows a small bound for an adversary that relays an honest run. The control is a caller of
ML-KEM and no adversary on bytes. Spread is shown for the toy alone, and for ML-KEM nobody can test it. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Witness
open Classical Common Finset Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols)
open Quantum (Tree Regs)
open MoulinHelped.ByteMove.Wit (plainKem)
open MoulinHelped.Adaptive.OnBytes.Witness (twice twiceKit peek)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β Q : Type} {R : Q → Type} {S : Regs}

/-! ## The premises are met -/
/-- Each call of the program meets ok. -/
def Only (ok : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask x k => ok x ∧ ∀ r, Only ok (k r)
/-- Each classical call and each query of the tree meets ok. -/
def TreeOnly (ok : Q → Prop) : Tree S Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, TreeOnly ok (k b) | .ask x k => ok x ∧ ∀ r, TreeOnly ok (k r) | .act _ _ k => ∀ o, TreeOnly ok (k o)
  | .layer _ f k => (∀ x, Only ok (f x)) ∧ TreeOnly ok k
/-- A fall, or a call of an oracle other than the PRF at the label of pair keys. -/
def Calm : ByteMove G → Prop | .ora _ | .fall _ => True | .fn f => ∀ key y, f ≠ .prf key (label "pair") y | _ => False
/-- For each adversary the walk holds with the number of pairs for both bounds. With one place, it holds with 0 for both bounds for each adversary
that makes calm calls alone. -/
def Walks : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) (A : Foe G α) (q n J : ℕ) (s : ℝ), 0 < s →
  (⟨s, J, #k.pairs, #k.pairs⟩ : Walk).Holds k last A q n ∧ (places k ≤ 1 → (∀ i, TreeOnly Calm (A.tree i)) → (⟨s, J, 0, 0⟩ : Walk).Holds k last A q n)
/-- The walk of seven steps for depth 2^32. -/
def seven (B B' : ℝ) : Walk := ⟨Real.log (2 ^ 32) / 14, 7, B, B'⟩
/-- The 128 hosts in two committees of `OnBytes/Witness/Spec`, with one place for a ciphertext. -/
def lone : Kit twice := { twiceKit with pairs := {(⟨0, by decide⟩, ⟨1, by decide⟩)}, r := 1 }
/-- One slot, whose input is a bit and whose answer is a bit. -/
abbrev slot : Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- Both inputs with equal weight. -/
def both (z : slot.Basis) : ℂ := if z.2.1 0 = 0 then ((√2)⁻¹ : ℝ) else 0
/-- The hosts of l fall in turn, and the output is o. -/
def fallsThen (o : α) : List (Party G) → Tree slot (ByteMove G) ByteMove.Reply α | [] => .ret o | h :: l => .ask (.fall h) fun _ => fallsThen o l
/-- It queries G at two points in superposition, and then lets the hosts of l fall. -/
def querier (o : α) (l : List (Party G)) : Foe G α := ⟨slot, both, fun _ => .layer univ
  (fun x => .ask (.fn (.g (label "audit") [if x then 1 else 0])) fun u : Stream => .ret ((u 0).val : ZMod 2)) (fallsThen o l)⟩
/-- The toy KEM has its ciphertexts and secrets spread at 2^-256. At 128 hosts in two committees and one place, the adversary that queries G and lets
any hosts fall meets all premises of the bounds at 2^128 queries in 2^32 layers, 2^128 calls and 2^64 moves, with advantages 0. The step for ML-KEM then
adds at most 2^-37 to the root and 2^-108 to the chance. -/
def MetHere : Prop := Spread plainKem (1 / 2 ^ 256) (1 / 2 ^ 256) ∧ ∀ (all : Bool) (o : Win) (l : List (Party twice)), l.length ≤ 2 ^ 64 →
  let c : ℝ := 1 / 2 ^ 256; let n := 2 ^ 128 + calls (2 ^ 64)
  Met (seven 0 0) lone (stock all false) (querier o l) c c (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 64) ∧ Sized twice (moves lone (2 ^ 64)) ∧
    (seven 0 0).root lone c (2 ^ 128) (2 ^ 32) n ≤ 1 / 2 ^ 37 ∧ (seven 0 0).rest lone c c (2 ^ 128) (2 ^ 32) n ≤ 1 / 2 ^ 108

/-! ## Controls -/
/-- A KEM with one ciphertext is spread only at 1 or more, where the bounds say nothing. -/
def OneCiphertext : Prop := ∀ (K : Kem) (y : Bytes) (c s : ℝ), (∀ pk m, (K.enc pk m).1 = y) → Spread K c s → 1 ≤ c
/-- The caller that reads the secret from the ciphertext, as a player of the box with no other oracle. -/
def peeker (k : Kit G) (g h : Party G) : (box k).Player (fun _ : Empty => Unit) Bool :=
  Quantum.Attacker.inside ⟨slot, both, fun _ => Quantum.after ((peek g h).via fun y => .ask (.inl y) .ret) .ret⟩ (toBox k _)
/-- With the toy KEM this player passes its test for sure in the real game of the box, and with chance at most 2^-512 in the table game. So at up to 2^37
places each bound B on the advantages of its solvers is at least 1 - 2^-170, and the step to tables is false without the advantages. -/
def AdvantageNeeded : Prop := ∀ (G : Setup) (k : Kit G) (g h : Party G), k.K = plainKem → (g, h) ∈ k.pairs → k.host h = h → 0 < k.r →
  let P := peeker k g h; let C := pairCells k; let e := Box.State.entry (M := box k)
  Box.chance Box.State.point .closed P (· = true) = 1 ∧ Box.chance (fun s => (C.whole s).entry) .closed P (· = true) ≤ 1 / 2 ^ 512 ∧
  ∀ B, places k ≤ 2 ^ 37 → C.Walks symbols .closed P 1 0 B → C.Walks e .closed P 1 0 B → C.AtCalls e .closed P B → 1 - 1 / 2 ^ 170 ≤ B

/-! ## Sizes -/
/-- The two parts of the step for ML-KEM at 2^128 queries in 2^32 layers, 2^128 calls and 2^64 moves, for ciphertexts spread at 2^-255, secrets at 2^-249
and failures at 2^-174, with up to 2^14 places and up to 2^37 places. -/
def Sizes : Prop := ∀ (G : Setup) (k : Kit G) (B B' c s : ℝ), 0 ≤ B' → B' ≤ 1 → 0 ≤ c → c ≤ 1 / 2 ^ 255 → s ≤ 1 / 2 ^ 249 → k.K.fail ≤ 1 / 2 ^ 174 →
  let w := seven B B'; let n := 2 ^ 128 + calls (2 ^ 64); let root := w.root k c (2 ^ 128) (2 ^ 32) n; let rest := w.rest k c s (2 ^ 128) (2 ^ 32) n
  (places k ≤ 2 ^ 14 → root ≤ 22.52 * √(B + equalKeys k) + 1.6 / 2 ^ 38 ∧ rest ≤ B + 1 / 2 ^ 108 ∧ equalKeys k ≤ 1 / 2 ^ 228) ∧
  (places k ≤ 2 ^ 37 → root ≤ 22.52 * √(B + equalKeys k) + 1.1 / 2 ^ 26 ∧ rest ≤ B + 1 / 2 ^ 85 ∧ equalKeys k ≤ 1 / 2 ^ 182)
end MoulinHelped.Adaptive.OnBytes.Superposed.Witness
