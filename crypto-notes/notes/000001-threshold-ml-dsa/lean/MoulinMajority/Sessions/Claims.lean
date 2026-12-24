import MoulinMajority.Statement
import MoulinMajority.Sessions.Statement
import Resets.Statement.Padded
/-! # Batches and online phases under repeated sources and copied processes

The protocol in sessions, its set-up and the reduction `toGame` are in `Sessions/Statement`. The compilers of `Resets` turn it into
forms that bear chosen strings and copies: one that waits for echoes, one with an ideal seal, and one with keys, tags and pads.
The bounds hold at each level, counted at approval, for any headers. With the headers `byTask` the budget asks for one good
party among the parties of the batch, and these number at least the threshold of their committee.

These forms are not the sealed layer of the specification word for word. Here each round of a session is sealed, online phases
included, and all parties of the batch echo it. Complaints, drops and the disclosure at an abort are sealed as any other answer.
Key generation and resharing lie in the set-up, with sound sources. The form with pads has a classical bound alone.
It needs answers coded in a finite group and holds for each code; no faithful code is shown, and one that carries a disclosure of
whole streams makes each message that long. No run of a compiled form is shown, and `ForgerIsAlgorithm` leaves out the reductions of the compilers. M counts all steps of the adversary, orders to
processes included. The other limits are in `Sessions/Statement` and in `Resets`. -/
noncomputable section
namespace MoulinMajority.Sessions
open Common Common.Threshold Resets Finset
variable {G : Setup} {V Y : Type} (D : Form G V Y)

/-- The premises: the set-up makes n₀ calls and M₀ other moves, S₀ of them starts, and the adversary n calls and M steps. -/
def Fits (n₀ M₀ S₀ n M : ℕ) : Prop := G.Ok ∧ Room D.driver n₀ M₀ S₀ M ∧ Clean.Sizes G (moves M₀ M) ∧ n + n₀ ≤ 2 ^ 258
/-- The bound for an adversary B against the protocol as it stands: key-only forgery of stock ML-DSA-65 with the loss and the two hash terms of
`MoulinMajority/Statement`, a search for a hidden
pair key, two pairs with one key, and guessed tags. -/
def bound (B : Threshold.Adversary (plain D) (Forgery (types G V))) (n₀ M₀ n M : ℕ) : ℝ :=
  loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame D).run B)) + fixedPoint (n + n₀) (moves M₀ M)) +
    collision (n + n₀) (moves M₀ M) + n / 2 ^ 512 + slack G M
abbrev faults (c : Committee (types G V)) : ℕ := c.T - 1
def Within {O α : Type} {RO : O → Type} {S : Scheme (types G V) O RO} (A : Threshold.Adversary S α) (n M : ℕ) : Prop :=
  (∀ x, (A x).Calls Threshold.Move.isOracle n) ∧ ∀ x, (A x).Calls isStep M

/-- With sound sources and no copies. -/
def Unforgeable : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) n₀ M₀ S₀ n M (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (model D).adv (.random (Oracle.law G)) G.corrupt ((model D).unapproved level) A ≤ bound D A n₀ M₀ n M
/-- With chosen strings and copies, where parties wait for the echoes. -/
def UnforgeableGuarded : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) n₀ M₀ S₀ n M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ n M → Within A n M → let S : Model ((sessions D).guarded U) := .static faults
  S.adv (.random (Oracle.law G)) G.corrupt (within (S.unapproved level)) A ≤ bound D (unguard G.corrupt A) n₀ M₀ n M
/-- The same with an ideal seal, where parties do not wait. -/
def UnforgeableSealed : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) lead n₀ M₀ S₀ n M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ n M → Within A n M → Blind G.corrupt A → let S : Model ((sessions D).sealed U lead) := .static faults
  S.adv (.random fun | .inl x => Oracle.law G x | .inr _ => (sessions D).coins) G.corrupt (withinSeals (S.unapproved level)) A ≤
    bound D (unwrap G.corrupt A) n₀ M₀ n M
/-- The same with keys in K, tags in T and pads, for answers coded in a finite group Y. The adversary makes q calls of the keyed
oracle of the layer and q' calls of the hash for pads. -/
def UnforgeablePadded : Prop := ∀ (G : Setup) (V Y K T : Type) [AddCommGroup Y] [AddCommGroup T] [Fintype K] [Inhabited K] [Fintype T]
  [Fintype Y] (D : Form G V Y) (U : Headers (types G V)) lead tell n₀ M₀ S₀ n M q q' (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ H, U.quorum H ≤ #(U.signers H)) → Within A n M → Bounded A q q' → let S : Model ((sessions D).padded U K T lead tell) := .static faults
  paddedAdv G.corrupt S (Oracle.law G) (withinPads (S.unapproved level)) A ≤
    bound D (unwrap G.corrupt (unpad G.corrupt A)) n₀ M₀ n M + (q / Fintype.card K + q' / Fintype.card T)

/-- The chance p is near the bound for B, where the adversary makes n calls in superposition, in d layers, and h classical calls. -/
def NearBound (p : ℝ) (B : Threshold.Adversary (plain D) (Forgery (types G V))) (n₀ M₀ n d h M : ℕ) : Prop :=
  let N := moves M₀ M + 2; let v := Gains.quantum n d h
  Near p (loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame D).run B)) + v.search 1 (n₀ + 4096 * N) (1 / 2 ^ 512)) +
    v.collide 1 (n₀ + 1024 * N) (1 / 2 ^ 512)) (v.hideX 1 0 (1 / 2 ^ 512)) (v.hideE 1 0 (1 / 2 ^ 512) + slack G M)
/-- The form that waits, against calls in superposition and M other moves. -/
def UnforgeableGuardedQuantum : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move ((sessions D).guarded U)) Threshold.Move.Reply (Forgery (types G V))),
  Fits D n₀ M₀ S₀ (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → (∀ x, (A.shadow x).Calls (!·.isOracle) M) →
  let S : Model ((sessions D).guarded U) := .static faults
  NearBound D (S.adv (.random (Oracle.law G)) G.corrupt (within (S.unapproved level)) A.shadow) (unguard G.corrupt A.shadow) n₀ M₀ n d h M
/-- The form with an ideal seal, against the same adversaries. -/
def UnforgeableSealedQuantum : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) lead n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move ((sessions D).sealed U lead)) Threshold.Move.Reply (Forgery (types G V))),
  Fits D n₀ M₀ S₀ (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → (∀ x, (A.shadow x).Calls (!·.isOracle) M) →
  Blind G.corrupt A.shadow → let S : Model ((sessions D).sealed U lead) := .static faults
  NearBound D (S.adv (.random fun | .inl x => Oracle.law G x | .inr _ => (sessions D).coins) G.corrupt (withinSeals (S.unapproved level)) A.shadow)
    (unwrap G.corrupt A.shadow) n₀ M₀ n d h M

/-- The reduction makes one call for each call of the adversary beside those of the set-up, and a bounded number of other moves. -/
def Counted : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) n₀ M₀ S₀ n M (A : Threshold.Adversary (plain D) (Forgery (types G V))), G.Ok →
  Room D.driver n₀ M₀ S₀ M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((toGame D).run A i) (n₀ + n)) ∧ Sends Move.isOra ((toGame D).run A) (moves M₀ M)
/-- The forger around the reduction is the run of one layer. Around a quantum adversary of the usual model against the protocol as
it stands, it is a quantum algorithm with one call for each of the adversary's, and with two in general. It uses private random
oracles, of which one gives all 38 streams of an ordered pair of parties in one answer, and quantum-accessible memory. Calls are counted, and work is not. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) n₀ M₀ S₀ M κ, G.Ok → Room D.driver n₀ M₀ S₀ M →
  ∃ ans, Hop.Reduction ((toGame D).comp (KeyOnly.forging G false κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => forger G κ ((toGame D).run A)) (fun s => (s.1.shown, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun d => True ∧ Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans (KeyOnly.kinds ++ [PairStreams, Mac, PairKey]) 1
    (n₀ + 3 * G.n + (M₀ + 646) * 4522) 1

/-- Headers that name the task of the batch and one string from each party. A party starts no session on a task that fails the public
test Task.Ok. All parties of the task echo, and a party takes the command for this task and requests to sign. -/
def byTask (G : Setup) (V Str : Type) (number : {t : Task G // t.Ok} × (Party G → Str) ↪ ℕ) : Headers (types G V) where
  Head := {t : Task G // t.Ok} × (Party G → Str)
  Str := Str
  signers H := H.1.1.parties
  string H := H.2
  quorum H := #H.1.1.parties
  number := number
  fits H c := c = .other (.task H.1.1) ∨ ∃ r, c = .sign r
/-- With these headers the budget asks that each session in which an honest party ran has one good party. -/
def OneGoodParty : Prop := ∀ (G : Setup) (V Y Str : Type) (D : Form G V Y) number (w : Log ((sessions D).guarded (byTask G V Str number))),
  Budget w ↔ ∀ (H : {t : Task G // t.Ok} × (Party G → Str)) i r x y l, .step i r x (.ran H y) l ∈ w.events →
    ∃ j ∈ H.1.1.parties, Resets.Good w j (H.2 j)
open Classical in
/-- In each committee, also one that keeps no share, the parties that are corrupt, were copied or drew a string twice are fewer than the threshold. -/
def FewHits {Str : Type} {number} (w : Log ((sessions D).guarded (byTask G V Str number))) : Prop :=
  ∀ ρ, (G.members ρ).Nonempty → #{j ∈ G.members ρ | ∃ u, ¬ Resets.Good w j u} < G.threshold ρ
/-- Then the budget holds, whichever sessions the network runs. The forms with seals and with pads read the budget on a log of this kind. -/
def BearsHits : Prop := ∀ (G : Setup) (V Y Str : Type) (D : Form G V Y) number (w : Log ((sessions D).guarded (byTask G V Str number))),
  FewHits D w → Budget w
end MoulinMajority.Sessions
