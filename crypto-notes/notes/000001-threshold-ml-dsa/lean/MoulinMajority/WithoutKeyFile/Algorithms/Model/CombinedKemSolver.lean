import MoulinMajority.WithoutKeyFile.Algorithms.Model.CombinedSolvers
/-! # The solver of ML-KEM in the combined claim

Its last step makes calls for each report and for each pair of shares of one sharing, so its own calls are counted by
a function of the number of messages, which gives 2^161 at 2^73 messages (Model/Bytes/UniformKem has a linear count).
Calls of the game on ML-KEM and work between calls are not counted. -/
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.OnBytes Quantum
open Common (Layer Sends)
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

/-- The solver is the run of a layer. Around a quantum adversary with N messages it is a quantum program with that
adversary's slots and layers, and it makes at most own N + k h classical calls. -/
def Solver (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k : ℕ) (own : ℕ → ℕ) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    ∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (own N) ∧
      (P.tree ()).Live m A.start (own N + k * h)
/-- The form with a count for each message is a case of this one. -/
def Copied : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' F
  (data : L.σ → T) fits k w, Hop.Solver L o o' F data fits k w False ↔ Solver L o o' F data fits k fun N => w * (N + 2)

/-- The solver's own calls for N messages. -/
def own (N : ℕ) : ℕ := 2 ^ 47 * (N + 2) + 2 ^ 15 * (N + 2) ^ 2
/-- The solver of ML-KEM in the combined claim. -/
def KemSolver : Prop := ∀ (G : Setup) (k : Kit G) (level n : ℕ), k.Ok →
  Solver (SolverCalls.kemLayer k level n) Play.isOra (fun _ => false)
    (fun A => (ManyKeys.toMany k).run ((safe k false).run ((probed k level).run (front k n A)))) (fun _ => ()) (fun _ => True) 2 own
/-- The count at up to 2^73 messages. -/
def Small : Prop := ∀ N ≤ 2 ^ 73, own N ≤ 2 ^ 162
def Claims : Prop := Copied ∧ KemSolver ∧ Small
end MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
