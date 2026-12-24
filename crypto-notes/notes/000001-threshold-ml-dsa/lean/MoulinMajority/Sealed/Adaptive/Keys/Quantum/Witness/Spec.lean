import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Witness.Spec
/-! # Witnesses and sizes for the quantum bounds on key runs under the sealed layer

These claims show that the premises can be met with a bound that says something, that the pace of key runs restricts no adversary at all pairs of machines and r = M, and how large the
terms are. The KEM of the example is a toy whose ciphertext holds its secret. The controls on the box and on Spread are those of `Adaptive/OnBytes/Quantum/Witness`, and hold for each kit.

Limits. A small bound on the advantages is shown at one place alone, where no key run can start, and for adversaries that take no step of a machine. So the witness lies next to the case of no pair, in
which each adversary meets the premise at 0. No claim shows a small bound for an adversary that relays an honest run. Spread is shown for the toy alone, and for ML-KEM nobody can test it. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof
open Quantum (Tree)
open MoulinMajority.ByteMove.Wit (plainKem)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk equalKeys)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (TreeOnly seven)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {W : Gear G}

/-- A fall, a read of the directory, or a call of an oracle other than the PRF under secrets of the KEM. -/
def Calm : Threshold.Move (layered W) → Prop | .step .. | .oracle (.inr (.half ..)) => False | _ => True
/-- For each adversary the walk holds with the number of pairs for both bounds. With one place, it holds with 0 for both bounds for each adversary that makes calm calls alone. -/
def Walks : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) (k : OnBytes.Kit G) (A : Foe W α) (q n J : ℕ) (s : ℝ), 0 < s →
  Holds ⟨s, J, #k.pairs, #k.pairs⟩ k fin A q n ∧ (OnBytes.Superposed.places k ≤ 1 → (∀ i, TreeOnly Calm (A.tree i)) → Holds ⟨s, J, 0, 0⟩ k fin A q n)
/-- The machines of l fall in turn, and the output is o. -/
def fallsThen (o : α) : List (Party G) → Tree OnBytes.Superposed.Witness.slot (Threshold.Move (layered W)) Threshold.Move.Reply α
  | [] => .ret o | j :: l => .ask (.corrupt j) fun _ => fallsThen o l
/-- It queries H at two points in superposition, and then lets the machines of l fall. -/
def querier (W : Gear G) (o : α) (l : List (Party G)) : Foe W α := ⟨OnBytes.Superposed.Witness.slot, OnBytes.Superposed.Witness.both, fun _ => .layer univ
  (fun x => .ask (.oracle (.inl (.inl (.h [if x then 1 else 0])))) fun u : Common.Out => .ret ((u 0).val : ZMod 2)) (fallsThen o l)⟩
/-- At 256 machines in two committees, with the toy KEM and one place, the adversary that queries H and lets any machines fall meets all premises of the bounds at 2^128 queries in 2^32 layers,
2^128 calls and 2^56 moves, with advantages 0. The step for the KEM then adds at most 2^-37 to the root and 2^-108 to the chance. -/
def MetHere : Prop := (∃ W : Gear OnBytes.Witness.twice, W.K = plainKem) ∧ ∀ (α : Type) (W : Gear OnBytes.Witness.twice) (fin : α → Seats W → X Bool) (o : α) (l : List (Party OnBytes.Witness.twice)) p, W.K = plainKem →
  l.length ≤ 2 ^ 56 → let c : ℝ := 1 / 2 ^ 256; let n := 2 ^ 128 + own OnBytes.Witness.twice (2 ^ 56)
  Met (seven 0 0) fin {p} 1 (querier W o l) c c (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 56) ∧
    (seven 0 0).root (kit W {p} 1) c (2 ^ 128) (2 ^ 32) n ≤ 1 / 2 ^ 37 ∧ (seven 0 0).rest (kit W {p} 1) c c (2 ^ 128) (2 ^ 32) n ≤ 1 / 2 ^ 108
/-- Each adversary with M moves is paced at all pairs of machines and r = M. -/
def AllPaced : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (A : Threshold.Adversary (layered W) α) M, Sends Threshold.Move.isOracle A M → Paced A M univ M
/-- The terms at 2^128 queries in 2^32 layers, 2^128 calls, up to 2^59 moves and up to 2^30 machines: those of the layer, and the two parts of the step for the KEM for ciphertexts spread at
2^-255, secrets at 2^-249 and failures at 2^-174, with up to 2^14 places and up to 2^37 places. -/
def Sizes : Prop := ∀ (G : Setup) (M : ℕ), G.n ≤ 2 ^ 30 → M ≤ 2 ^ 59 → let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128); let n := 2 ^ 128 + own G M
  (rootTerm v G (own G M) M ≤ 1 / 2 ^ 97 ∧ addedTerm v G (own G M) M ≤ 1 / 2 ^ 121) ∧
  ∀ (k : OnBytes.Kit G) (B B' c s : ℝ), 0 ≤ B' → B' ≤ 1 → 0 ≤ c → c ≤ 1 / 2 ^ 255 → s ≤ 1 / 2 ^ 249 → k.K.fail ≤ 1 / 2 ^ 174 →
    let w := seven B B'; let root := w.root k c (2 ^ 128) (2 ^ 32) n; let rest := w.rest k c s (2 ^ 128) (2 ^ 32) n
    (OnBytes.Superposed.places k ≤ 2 ^ 14 → root ≤ 22.52 * √(B + equalKeys k) + 1.6 / 2 ^ 38 ∧ rest ≤ B + 1 / 2 ^ 108 ∧ equalKeys k ≤ 1 / 2 ^ 228) ∧
    (OnBytes.Superposed.places k ≤ 2 ^ 37 → root ≤ 22.52 * √(B + equalKeys k) + 1.1 / 2 ^ 26 ∧ rest ≤ B + 1 / 2 ^ 85 ∧ equalKeys k ≤ 1 / 2 ^ 182)
end MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
