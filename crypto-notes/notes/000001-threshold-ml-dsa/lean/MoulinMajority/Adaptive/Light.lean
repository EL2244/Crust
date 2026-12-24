import MoulinMajority.Adaptive.Signer
import MoulinMajority.Adaptive.Model.LightSimulator
/-! # Corruption during the game: the reductions over the light simulator

The simulator of `Model/LightSimulator` draws for the at most 256 parties of a session, and for other parties only what a disclosure or a
fall shows. It has the distribution of the simulator of `Adaptive/Statement` for each adversary, beside each signer and each oracle. So the
reductions over it have the same advantages and the same counts of calls. Four bounds are written out with them. The bounds from the stock
signer and from lattices, and the claim on simulation, name the full simulator alone.

The game, the premises and all other limits are those of `Adaptive/Statement`. A session draws 2^27.25 pairs of values for each ordered
pair of its parties. A disclosure draws as many for each party outside the session, and a fall for each such party in each session in
which the fallen party has a place. So the draws for one session grow with the number n of all parties and not with its
square, and nothing is gained where a session holds all parties. No cap bounds n, and only the caps on runs and moves bound the sessions. With 2^23 committees of 128 a row has 2^57.25 pairs, so over 2^64 batches one
fall draws 2^121.25 pairs and the disclosures 2^128.25, where the full simulator draws 2^151.25. Tables keep their type over all pairs and
are small only if stored sparsely. The simulator keeps all draws to the end. A session is patched up to f times, and each patch runs the
steps of all its parties again. One claim counts the draws of each answer and names them. With more than 256 parties the draw of the full
simulator fails it. The draws of the layers below are not counted, the searches of lists at a fall stay, and no claim of this file
measures work. `Adaptive/Counted` counts the work of programs that follow the reductions over the full simulator, against adversaries whose moves
are readings of finite codes. No claim counts the work of the reductions over the light simulator. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Quantum (Same)

/-- The adversary with the light simulator, seen from key number κ. -/
def seenLight (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : IdealSigner.Caller :=
  (oneKey G.caps κ).run ((Light.simulator G).run fun i => trim all <$> A i)
/-- The reduction for key number κ over the light simulator. -/
def forgerLight (G : Setup) (all : Bool) (κ : ℕ) (A : Attacker G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (seenLight G all κ A)
/-- The second reduction over it, which finds a key and signs a random message. -/
def signerLight (G : Setup) (κ : ℕ) (A : Attacker G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (seenLight G true κ A) (k.1.2, k.2)
/-- A session has at most 256 parties. The two simulators have one distribution for each adversary, and so have the reductions over them. -/
def LightSame : Prop := ∀ G : Setup, G.Fit → (∀ t : Task G, t.Ok → #(Light.seats t) ≤ 256) ∧ ∀ A,
  Same ((Light.simulator G).run A ()) ((simulatorFalls G).run A ()) ∧ ∀ κ k,
    (∀ all, Same (forgerLight G all κ A k) (forgerFalls G all κ A k)) ∧ ∀ pre, Same (signerLight G κ A pre k) (signerFalls G κ A pre k)

/-- A draw: the type of its values with its distribution. -/
abbrev AnyDraw := Σ β : Type, PMF β
/-- On each path all draws of the program meet P, and its result meets T with the number of draws, counted from n. -/
def DrawsOnly {Q α : Type} {R : Q → Type} (P : AnyDraw → Prop) (T : α → ℕ → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, n => T a n
  | .draw p k, n => P ⟨_, p⟩ ∧ ∀ b, DrawsOnly P T (k b) (n + 1)
  | .ask _ k, n => ∀ r, DrawsOnly P T (k r) n
/-- The draw of `Model/LightSimulator` for a set of at most 256 parties. -/
def InSession (G : Setup) (d : AnyDraw) : Prop := ∃ s : Finset (Party G), #s ≤ 256 ∧ d = ⟨_, Light.coinsFor s⟩
/-- The draws that an answer may make: one for a set of parties at a reply, and rows of streams at an abort or a fall. -/
def Act.mayDraw {G : Setup} : Act G → AnyDraw → Prop
  | .move (.reply ..), d => InSession G d
  | _, d => ∃ s : Finset (Party G), d = ⟨_, Light.outside s⟩
/-- Their number: one at a reply, one for each row that a disclosure or a fall shows, and none at any other move. -/
def Act.draws {G : Setup} : (x : Act G) → x.Reply → ℕ
  | .move (.reply ..), _ | .move (.abort _), .disclosed .. => 1
  | .fall _, some y => y.rows.length
  | _, _ => 0
/-- In each state that a run reaches, an answer of the light simulator keeps to these draws, and its last step makes none. With more than
256 parties the draw of the full simulator for a session is no such draw. -/
def LightDraws : Prop := ∀ G : Setup, G.Fit → (∃ Inv : Light.Kept G → Prop, Leaves (Inv ·.2) ((Light.simulator G).first ()) ∧
  (∀ x k, Inv k → DrawsOnly x.mayDraw (fun y n => Inv y.2 ∧ n ≤ x.draws y.1) ((Light.simulator G).host x k) 0) ∧
  ∀ o k, DrawsOnly (fun _ => False) (fun _ _ => True) ((Light.simulator G).last o k) 0) ∧ (256 < G.n → ¬ InSession G ⟨_, coinLaw G⟩)

/-- The light simulator, which first trims the adversary's output. -/
def trimmedLight (G : Setup) (all : Bool) :=
  ({ Light.simulator G with last := fun o k => (Light.simulator G).last (trim all o) k } : Layer ..)
/-- The forger as one layer. -/
def forgingLight (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedLight G all).comp ((oneKey C κ).comp ((KeyOnly.coreFor C).comp (KeyOnly.solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys as one layer. -/
def findingLight (G : Setup) (κ : ℕ) := let C := G.caps
  (trimmedLight G true).comp ((oneKey C κ).comp ((keyFree C).comp (KeyOnly.solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))
/-- Both reductions are runs of one layer, with the counts of calls of the reductions over the full simulator. -/
def LightAlgorithms : Prop := ∀ (G : Setup) κ,
  (∀ all, ∃ ans, Hop.Reduction (forgingLight G all κ) Act.isOra (fun _ => true) (forgerLight G all κ)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1) ∧
  ∀ pre, SignsCounted (thenSigning (findingLight G κ) pre) (signerLight G κ · pre)
    (fun s => ((), (), (s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)

/-- A forgery costs a key-only forgery of stock ML-DSA-65 by the forger over the light simulator. -/
def UnforgeableLight : Prop := ∀ G A n M, CountedFalls G A n M → (gameFalls (stock false false)).chance A ≤
  lossFalls G (fun κ => World.rom.nma65 true (forgerLight G false κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableLightQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ), Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock false false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerLight G false κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries over the light simulator. -/
def SecretLight : Prop := ∀ G A n M pre, CountedFalls G A n M → (gameFalls (stock true false)).chance A ≤ lossFalls G (fun κ =>
  World.rom.nma65 true (forgerLight G true κ A) + (World.rom.nma65 true (signerLight G κ A pre) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- The same against calls in superposition. -/
def SecretLightQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) pre, Sized G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Act.isOra 1 n d h → Sends Act.isOra A.shadow M → let v := Gains.quantum n d h
  (gameFalls (stock true false)).chance A.shadow ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerLight G true κ A.shadow) +
    (World.rom.nma65 true (signerLight G κ A.shadow pre) + 1 / 2 ^ 171) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Adaptive
