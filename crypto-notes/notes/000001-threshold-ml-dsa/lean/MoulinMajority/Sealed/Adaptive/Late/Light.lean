import MoulinMajority.Adaptive.Light
import MoulinMajority.Sealed.Adaptive.Late.LightSimulator
import MoulinMajority.Sealed.Adaptive.Late.Statement
/-! # Falls and late names: the reductions over the light simulator

The simulator of `Late/LightSimulator` draws for the at most 256 parties of a session, and for other parties only what a disclosure or a fall shows.
It has the distribution of the simulator of `Late/Statement` for each adversary, beside each signer and each oracle. So the reductions over it have
the same advantages and the same counts of calls. All six bounds are written out with them. The claim on simulation names the full simulator alone.

The game, the premises and all other limits are those of `Late/Statement`. A late name makes no draw, so the counts of draws and their limits are
those of `Adaptive/Light`: a session draws 2^27.25 pairs of values for each ordered pair of its parties, a disclosure as many for each party outside
the session, and a fall as many for each such party in each session in which the fallen party has a place. With 2^23 committees of 128 this makes up
to 2^128.25 pairs over 2^64 batches, or 2^135.2 over 2^71 sessions, where the full simulator draws 2^151.25 over these batches (by hand). Times 2^23 keys these draws stay under both prices of
`Late/Statement`, also at 11 such committees for each key. No cap bounds the number of parties, nothing is gained where a session holds all parties,
tables are small only if stored sparsely, and all draws are kept to the end. The draws of the layers below are not counted.

No claim counts the work of the reductions over this simulator. The searches at falls are those of the full simulator, so the figures of
`Late/Statement` on them hold here too, also those for a committee for each key. One cost is added. The notes on streams that are not yet drawn are a
set with one link for each fall and for each reply to round 2 of a key generation or resharing. No oracle call adds a link. As written, a test of a
note walks all links, and a disclosure tests one note for each fallen party outside its session. A fall tests notes too, for each run of the fallen party. This takes up to
about 2^172 steps at a cap of 2^71 on runs and 2^23 committees of 128 (by hand). So the stored form here also keeps the notes in a table with deletion. -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Quantum (Same)

/-- The adversary with the light simulator, seen from key number κ. -/
def seenLightLate (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : IdealSigner.Caller :=
  (oneKey G.caps κ).run ((Light.simulatorLate G).run fun i => trim all <$> A i)
/-- The reduction for key number κ over the light simulator. -/
def forgerLightLate (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (seenLightLate G all κ A)
/-- The second reduction over it, which finds a key and signs a random message. -/
def signerLightLate (G : Setup) (κ : ℕ) (A : Attacker G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (seenLightLate G true κ A) (k.1.2, k.2)
/-- A session has at most 256 parties. The two simulators have one distribution for each adversary, and so have the reductions over them. -/
def LightSameLate : Prop := ∀ G : Setup, G.Fit → (∀ t : Task G, t.Ok → #(Light.seats t) ≤ 256) ∧ ∀ A,
  Same ((Light.simulatorLate G).run A ()) ((simulatorFallsLate G).run A ()) ∧ ∀ κ k,
    (∀ all, Same (forgerLightLate G all κ A k) (forgerFallsLate G all κ A k)) ∧ ∀ pre, Same (signerLightLate G κ A pre k) (signerFallsLate G κ A pre k)

/-- In each state that a run reaches, an answer of the light simulator keeps to the draws that `Adaptive/Light` names and counts, and its last step makes none. With more than
256 parties the draw of the full simulator for a session is no such draw. -/
def LightDrawsLate : Prop := ∀ G : Setup, G.Fit → (∃ Inv : Light.Kept G → Prop, Leaves (Inv ·.2) ((Light.simulatorLate G).first ()) ∧
  (∀ x k, Inv k → DrawsOnly x.mayDraw (fun y n => Inv y.2 ∧ n ≤ x.draws y.1) ((Light.simulatorLate G).host x k) 0) ∧
  ∀ o k, DrawsOnly (fun _ => False) (fun _ _ => True) ((Light.simulatorLate G).last o k) 0) ∧ (256 < G.n → ¬ InSession G ⟨_, coinLaw G⟩)

/-- The light simulator, which first trims the adversary's output. -/
def trimmedLightLate (G : Setup) (all : Bool) :=
  ({ Light.simulatorLate G with last := fun o k => (Light.simulatorLate G).last (trim all o) k } : Layer ..)
/-- The forger as one layer. -/
def forgingLightLate (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedLightLate G all).comp ((oneKey C κ).comp ((KeyOnly.coreFor C).comp (KeyOnly.solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys as one layer. -/
def findingLightLate (G : Setup) (κ : ℕ) := let C := G.caps
  (trimmedLightLate G true).comp ((oneKey C κ).comp ((keyFree C).comp (KeyOnly.solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))
/-- Both reductions are runs of one layer, with the counts of calls of the reductions over the full simulator. -/
def LightAlgorithmsLate : Prop := ∀ (G : Setup) κ,
  (∀ all, ∃ ans, Hop.Reduction (forgingLightLate G all κ) Act.isOra (fun _ => true) (forgerLightLate G all κ)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1) ∧
  ∀ pre, SignsCounted (thenSigning (findingLightLate G κ) pre) (signerLightLate G κ · pre)
    (fun s => ((), (), (s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)

/-- A forgery costs a key-only forgery of stock ML-DSA-65 by the forger over the light simulator. -/
def UnforgeableLightLate : Prop := ∀ G A n M, CountedFalls G A n M → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.nma65 true (forgerLightLate G false κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableLightQuantumLate : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ), Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFallsLate (stock false false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerLightLate G false κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries over the light simulator. -/
def SecretLightLate : Prop := ∀ G A n M pre, CountedFalls G A n M → (gameFallsLate (stock true false)).chance A ≤ lossFalls G (fun κ =>
  World.rom.nma65 true (forgerLightLate G true κ A) + (World.rom.nma65 true (signerLightLate G κ A pre) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- The same against calls in superposition. -/
def SecretLightQuantumLate : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) pre, Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFallsLate (stock true false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerLightLate G true κ A.shadow) +
    (World.rom.nma65 true (signerLightLate G κ A.shadow pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- From EUF-CMA of the stock signer, as in `Late/Statement`, with the forger over the light simulator. -/
def UnforgeableLightFromStockLate : Prop := ∀ G A n M, CountedFalls G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerLightLate G false κ A))) +
    1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS, with the forger over the light simulator. -/
def UnforgeableLightFromLatticesLate : Prop := ∀ G A n M, CountedFalls G A n M → (gameFallsLate (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerLightLate G false κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerLightLate G false κ A)) + fixedPoint n M) + collision n M
end MoulinMajority.Adaptive.Late
