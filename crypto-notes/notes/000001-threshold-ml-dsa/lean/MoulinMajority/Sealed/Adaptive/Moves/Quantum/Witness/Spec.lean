import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Witness.Spec
/-! # Witnesses and sizes for the quantum bounds on key runs on bytes

These claims show that the premises can be met at all pairs of machines with a bound that says something, that the pace of key runs restricts no adversary at r = M, and how large the terms are.
The KEM of the example is a toy whose ciphertext holds its secret. The controls on the box and on Spread are those of `Adaptive/OnBytes/Quantum/Witness`, and hold for each kit.

Limits. A small bound on the advantages is shown for adversaries that take no step of a machine and never read the PRF at the label of pair keys. No claim shows a small bound for an adversary that relays an honest run.
Spread is shown for the toy alone, and for ML-KEM nobody can test it. `Sizes` bounds the terms at 2^17, 2^39 and 2^75 places, which hold r = 2, r = 2^23 and r = M among 256 machines. It leaves the advantages open, so the tables of
`Moves/Quantum/Statement` are by hand. At 2^75 places the term for unused places alone adds about 2^-7 to the root (by hand). -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof
open Quantum (Tree)
open MoulinMajority.ByteMove.Wit (plainKem)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk equalKeys)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (TreeOnly seven)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- A fall, a read of the directory, or a call of an oracle other than the PRF at the label of pair keys. -/
def Calm : Threshold.Move (onBytes T K G) → Prop | .step .. => False | .oracle z => ∀ key y, z ≠ .inr (.inl (.prf key (label "pair") y)) | _ => True
/-- For each adversary the walk holds with the number of pairs for both bounds. For a KEM whose secret is its coins, it holds with 0 for both bounds for each adversary that makes calm calls alone. -/
def Walks : Prop := ∀ (G : Setup) (α : Type) (T : Site) (K : MoulinMajority.Kem) (fin : α → Seats (gear K G) → X Bool) (k : Adaptive.OnBytes.Kit G) (A : Foe T K G α) (q n J : ℕ) (s : ℝ), 0 < s →
  Holds ⟨s, J, #k.pairs, #k.pairs⟩ k fin A q n ∧ ((∀ y m, (k.K.enc y m).2 = m) → (∀ i, TreeOnly Calm (A.tree i)) → Holds ⟨s, J, 0, 0⟩ k fin A q n)
/-- The machines of l fall in turn, and the output is o. -/
def fallsThen (o : α) : List (Party G) → Tree Adaptive.OnBytes.Superposed.Witness.slot (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α
  | [] => .ret o | j :: l => .ask (.corrupt j) fun _ => fallsThen o l
/-- It queries XOF at two points in superposition, and then lets the machines of l fall. -/
def querier (T : Site) (K : MoulinMajority.Kem) (o : α) (l : List (Party G)) : Foe T K G α := ⟨Adaptive.OnBytes.Superposed.Witness.slot, Adaptive.OnBytes.Superposed.Witness.both, fun _ => .layer univ
  (fun x => .ask (.oracle (.inr (.inl (.g (label "audit") [if x then 1 else 0])))) fun u : Stream => .ret ((u 0).val : ZMod 2)) (fallsThen o l)⟩
/-- At 256 machines in two committees, with the toy KEM and up to 2^59 key runs at each machine, the adversary that queries XOF and lets any machines fall meets all premises of the bounds at 2^128 queries in
2^32 layers, 2^128 calls and 2^55 moves, with advantages 0. The step for the KEM then adds at most 2^-6 to the root and 2^-47 to the chance, repeated ciphertexts 2^-122, and the step to bytes 2^-494.
At up to 2^23 key runs the first three figures are 2^-24, 2^-83 and 2^-194. -/
def MetHere : Prop := let G := Adaptive.OnBytes.Witness.twice
  ∀ (α : Type) (T : Site) (fin : α → Seats (gear plainKem G) → X Bool) (o : α) (l : List (Party G)) r, (∀ ρ, (T.context ρ).length = 96) → l.length ≤ 2 ^ 55 → r ≤ 2 ^ 59 →
  let c : ℝ := 1 / 2 ^ 256; let n := reads G (2 ^ 128) (2 ^ 55); let k := kit (gear plainKem G) (pairs G) r
  let root := (seven 0 0).root k c (2 ^ 128) (2 ^ 32) n; let rest := (seven 0 0).rest k c c (2 ^ 128) (2 ^ 32) n; let again := #(pairs G) * r ^ 2 * plainKem.clash
  Met (seven 0 0) fin r (querier T plainKem o l) c c (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 55) ∧ (root ≤ 1 / 2 ^ 6 ∧ rest ≤ 1 / 2 ^ 47 ∧ again ≤ 1 / 2 ^ 122) ∧
    (r ≤ 2 ^ 23 → root ≤ 1 / 2 ^ 24 ∧ rest ≤ 1 / 2 ^ 83 ∧ again ≤ 1 / 2 ^ 194) ∧ byteTerm plainKem G ≤ 1 / 2 ^ 494
/-- Each adversary with M moves is paced at r = M. -/
def AllPaced : Prop := ∀ (G : Setup) (α : Type) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) α) M, Sends Threshold.Move.isOracle A M → Paced A M M
/-- The terms at 2^128 queries in 2^32 layers, 2^128 calls, up to 2^30 machines and up to 2^59 moves and machines together: those of the layer, those of the step to bytes for keys that are equal with chance 2^-255,
the one for repeated ciphertexts at the same chance and up to p places, and the two parts of the step for the KEM for ciphertexts spread at 2^-255, secrets at 2^-249 and failures at 2^-174, with up to 2^17, 2^39 and 2^75 places. -/
def Sizes : Prop := ∀ (G : Setup) (M : ℕ), G.n ≤ 2 ^ 30 → M + G.n ≤ 2 ^ 59 →
  let m := M + G.n; let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)).under (· + 1) (4 * M + G.n); let n := reads G (2 ^ 128) M
  (rootTerm v G (own G m) m ≤ 1 / 2 ^ 97 ∧ addedTerm v G (own G m) m ≤ 1 / 2 ^ 117) ∧ (∀ K, sameKey K ≤ 1 / 2 ^ 255 → byteTerm K G ≤ 1 / 2 ^ 194) ∧
  (∀ (K : MoulinMajority.Kem) (r p : ℕ), K.clash ≤ 1 / 2 ^ 255 → #(pairs G) * r ≤ p → #(pairs G) * r ^ 2 * K.clash ≤ p ^ 2 / 2 ^ 255) ∧
  ∀ (k : Adaptive.OnBytes.Kit G) (B B' c s : ℝ), 0 ≤ B' → B' ≤ 1 → 0 ≤ c → c ≤ 1 / 2 ^ 255 → s ≤ 1 / 2 ^ 249 → k.K.fail ≤ 1 / 2 ^ 174 →
    let w := seven B B'; let root := w.root k c (2 ^ 128) (2 ^ 32) n; let rest := w.rest k c s (2 ^ 128) (2 ^ 32) n
    (Adaptive.OnBytes.Superposed.places k ≤ 2 ^ 17 → root ≤ 22.52 * √(B + equalKeys k) + 1.1 / 2 ^ 36 ∧ rest ≤ B + 1 / 2 ^ 105 ∧ equalKeys k ≤ 1 / 2 ^ 222) ∧
    (Adaptive.OnBytes.Superposed.places k ≤ 2 ^ 39 → root ≤ 22.52 * √(B + equalKeys k) + 1.1 / 2 ^ 25 ∧ rest ≤ B + 1 / 2 ^ 83 ∧ equalKeys k ≤ 1 / 2 ^ 178) ∧
    (Adaptive.OnBytes.Superposed.places k ≤ 2 ^ 75 → root ≤ 22.52 * √(B + equalKeys k) + 1.1 / 2 ^ 7 ∧ rest ≤ B + 1 / 2 ^ 47 ∧ equalKeys k ≤ 1 / 2 ^ 106)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
