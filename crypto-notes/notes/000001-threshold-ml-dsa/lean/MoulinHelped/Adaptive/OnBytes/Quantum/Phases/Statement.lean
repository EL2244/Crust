import MoulinHelped.Adaptive.OnBytes.Quantum.Statement
import Adaptive.Tables.Statement.Phases
/-! # Helped Moulin on bytes against quantum queries, for few cuts

This is the form of `Quantum/Statement` with the step for ML-KEM taken in phases (Theorem K2 of proofs/adaptive-quantum-kem.md, and POne in
`Adaptive/Tables/Statement/Phases`). The calls that expose secrets cut a run of the player into phases. With at most F cuts on each branch, the advantages take
the factor 4 (2 F + 1) and no factor for the depth. A cut is an exposure after a query, after a classical call under a key in the
open, or after any decapsulation by honest code, for a pair key or for another committee. So falls between key runs count one by one. Falls at the start or in a row should not count,
which no claim shows. FallsCut gives a
plain condition: at most F requests for a fall on each branch, where refused ones count too. The solvers are named in that file. They run the player of
`Quantum/Player` with one more bit in each input, each for one ordered pair of hosts, against one key with r challenges.

Sizes, computed as in `Quantum/Statement`, with all terms. For 25 hosts, r = 1 and F = 8 the bound is 2^-76.3, where the walk gives 2^-75.0. For 128 hosts and
r = 2^23 it is 2^-48.7 at F = 15, 2^-47.7 at F = 42 and 2^-47.2 at F = 63, where the walk gives 2^-47.2. So nothing is gained if each of 63 falls is a cut. With
more cuts, or with the falls in the committees of many keys, the walk serves better. These figures price the advantage by a search. At the estimate of 229.2 bits for the lattice problem of ML-KEM-1024, read as in
`Quantum/Statement`, the first two are about 2^-64.5 and 2^-61.8, and the last four 2^-36, 2^-34.6, 2^-34.1 and 2^-34.1 (by hand).

The premise Spread, the terms for unused places and for values of 64 bytes, the cap r, the region where 48 d q m or 12 d h m reaches 2^256 and the bounds are void (claimed for the walk alone), the memory with
quantum addresses and all other limits are those of `Quantum/Statement`. The premise on the advantages is shown to hold only where the bounds say nothing. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (symbols)
open Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The adversary makes at most F falls on each branch of its tree. -/
def Falls (A : Foe G α) (F : ℕ) : Prop := ∀ i, Law.Calls (· matches .fall _) (A.tree i).skel F
/-- The count F of cuts, with bounds on the advantages against ML-KEM. B bounds the sum over the ordered pairs of hosts in each of the 2 F + 1
families that read the added bit, and B' in the family that counts classical finds. -/
structure Phase where (F : ℕ) (B B' : ℝ)
/-- The bounds hold for the solvers around A, where n counts the classical calls. -/
def Phase.Holds (w : Phase) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (n : ℕ) : Prop :=
  let U := upper k last; let C := pairCells k; let E := side U; let P := player k U A n
  0 ≤ w.B' ∧ C.Phased E P w.F w.B ∧ C.AtCalls symbols E P w.B'
/-- A search for a uniform secret, which counts twice for each pair of hosts, or once at r = 1. -/
def search (k : Kit G) (q d n : ℕ) : ℝ := (min k.r 2 : ℕ) * #k.pairs * (√(n * (1 / 2 ^ 256)) + 2 * √(d * q * (1 / 2 ^ 256))) ^ 2
/-- The part of the step for ML-KEM that adds to the root of a chance. -/
def Phase.root (w : Phase) (k : Kit G) (c : ℝ) (q d n : ℕ) : ℝ :=
  2 * √((2 * w.F + 1) * (w.B + search k q d n)) + 2 * √(d * unused k c q n)
/-- The part that adds to the chance: classical finds, searches, failures, and equal ciphertexts or secrets. -/
def Phase.rest (w : Phase) (k : Kit G) (c s : ℝ) (q d n : ℕ) : ℝ := let m := places k
  w.B' + equalKeys k + search k q d n + unused k c q n + m * k.K.fail + m * (3 * m + n) * c + m ^ 2 * s
namespace Phased
/-- The premises of the step for ML-KEM. -/
def Met (w : Phase) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (c s : ℝ) (q d h M : ℕ) : Prop :=
  k.Ok ∧ Caps A q d h M ∧ Box.Cuts (player k (upper k last) A (h + calls M)) w.F ∧ Spread k.K c s ∧ w.Holds k last A (h + calls M)
/-- The chance of a win on bytes is near x. The further terms are those of the form with the walk. -/
def Close (w : Phase) (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (c s : ℝ) (q d h M : ℕ) (x : ℝ) : Prop :=
  let v := Gains.quantum q d h; let n := calls M
  Near ((onBytes k last).chance A.shadow) x (w.root k c q d (h + n) + 3 * v.hideX 2 n (n / 2 ^ 512))
    (w.rest k c s q d (h + n) + 3 * v.hideE 2 n (n / 2 ^ 512) + v.collide 2 n (1 / 2 ^ 512) + n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)

/-- Each win on bytes is near the same win over ideal channels. -/
def ChannelsIdeal : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A w c s q d h M, Outward last →
  Met w k last A c s q d h M → Close w k last A c s q d h M ((gameFalls last).chance (reduced (k := k) A.shadow))
/-- A forgery on bytes costs a key-only forgery of stock ML-DSA-65 with t shown. -/
def Unforgeable : Prop := ∀ (G : Setup) (k : Kit G) A w c s q d h M, Met w k (stock false false) A c s q d h M → Sized G (moves k M) → q + d + h ≤ 2 ^ 256 →
  let v := below q d h M; let N := moves k M
  Close w k (stock false false) A c s q d h M (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ (reduced (k := k) A.shadow)) +
    v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (N + 2)) (1 / 2 ^ 512))
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries. -/
def Secret : Prop := ∀ (G : Setup) (k : Kit G) A w c s q d h M pre, Met w k (stock true false) A c s q d h M → Sized G (moves k M) → q + d + h ≤ 2 ^ 256 →
  let v := below q d h M; let N := moves k M; let B := reduced (k := k) A.shadow
  Close w k (stock true false) A c s q d h M (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G true κ B) +
    (World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (N + 2)) (1 / 2 ^ 512))
/-- The falls of the adversary bound the cuts of the player. -/
def FallsCut : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) (A : Foe G α) F n, k.Ok → Falls A F →
  Box.Cuts (player k (upper k last) A n) F
/-- The premise on the advantages holds for each adversary at the number of pairs, where the bounds say nothing. An adversary that lets the hosts of a
list fall makes as many falls as the list is long, and not fewer. -/
def Premises : Prop := ∀ (G : Setup) (k : Kit G) (α : Type),
  (∀ (last : α → Stand G → X Bool) A F n, Phase.Holds ⟨F, #k.pairs, #k.pairs⟩ k last A n) ∧
  ∀ (S : Quantum.Regs) ψ (l : List (Party G)) (a : α) F,
    Falls ⟨S, ψ, fun _ => l.foldr (fun h t => .ask (.fall h) fun _ => t) (.ret a)⟩ F ↔ l.length ≤ F
end Phased
end MoulinHelped.Adaptive.OnBytes.Superposed
