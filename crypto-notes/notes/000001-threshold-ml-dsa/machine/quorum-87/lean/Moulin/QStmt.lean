import Moulin.Stmt
import Model.QM.Game
/-! The statement of security against adversaries that call the three functions in superposition, one chunk for each call. Parties,
commands and ML-KEM with its own hash functions stay classical. -/
namespace Threshold.Moulin
open Skel Skel.Q Classical
open E2E (Y Env Mat Sol)
open E2E.QM (advMLWEq succSTMq)

abbrev QAdv (G : Reg XQ Y) := QP G (Cmd XQ) Ans Forgery
/-- An adversary writes no entries over the oracles. -/
def Plain {X Q A α : Type} {R : Reg X Y} : QP R Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Plain (k a)
  | .coin _ k => ∀ b, Plain (k b)
  | .meas _ k => ∀ o, Plain (k o)
  | .qry u k => u = [] ∧ Plain k
/-- Calls of the oracles through the commands of the game. -/
def asXof {α : Type} : Prog XQ Y α → Prog (Cmd XQ) Ans α
  | .ret x => .ret x
  | .ask p k => .ask (.xof p) fun a => match a with | .y y => asXof (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => asXof (k b)
/-- Quantum solvers that call H in superposition and have two spare tables, with points X, X' and values in the list l, and the meaning
of a quantum adversary against ML-KEM. Budgets count calls of H; the spare tables and Env are given, and their uses are not counted. -/
structure QRed : Type 1 where
  (X X' V : Type)
  l : List V
  (v v' : V)
  R : Reg Bytes Y
  dist : (X → V) → (X' → V) → Env → Mat → List Fields.Fq → QP R Bytes Y Bool
  solve : (X → V) → (X' → V) → Env → Mat → List Fields.Fq → QP R Bytes Y Sol
  kem : KemAdv
/-- The advantages, where the spare tables are uniform on the points z and z'. -/
noncomputable def QRed.adv (B : QRed) (z : List B.X) (z' : List B.X') : Rat :=
  (tabs B.l B.v z).E fun g => (tabs B.l B.v' z').E fun g' => advMLWEq (B.dist g g') + succSTMq (B.solve g g')
/-- For all lists that are large enough. -/
def Large {X : Type} (P : List X → Prop) : Prop := ∃ z₀ : List X, ∀ z, z.Nodup → (∀ x ∈ z₀, x ∈ z) → P z
/-- Programmed points, hidden seeds and keys of phases, and keys that meet, for each key. -/
def seedsQ (s q n : Nat) : Rat :=
  n / 2 ^ 196 + n * (q : Rat) / 2 ^ 259 + (n + 1) * (((s : Rat) + 1) ^ 2 / 2 ^ 312 + q / 2 ^ 319) + ((n : Rat) + 1) ^ 2 / 2 ^ 299
/-- The small terms, for s queries of the adversary (classical or not), q with those of parties, n commands, c ciphertexts and g key generations. -/
def deltaQ (γ : Rat) (s q n c g : Nat) : Rat :=
  1 / 2 ^ 278 + 9 * s * (q : Rat) / 2 ^ 250 + (q : Rat) ^ 2 / 2 ^ 269 + (q : Rat) ^ 3 / 2 ^ 500 +
    g * (q : Rat) ^ 3 / 2 ^ 509 + (c * (c + 2 ^ 9 * n) + n * q / 2 ^ 236) * γ + g * seedsQ s q n

/-- As Secure, for quantum adversaries on any registers, where q counts classical queries and calls in superposition. At most q
calls of the solvers are in superposition. -/
def SecureQ (code : Entry → Lang.Proc) (red : (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Plain A → A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r →
    A.Budget Cmd.isKeygen 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let B := red G W A n k r g
    (Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      21 / 20 * (21 / 20 * g * (141 / 100 * B.adv z z' + 1 / 2 ^ 258) + advKem k r B.kem + deltaQ γ q all n (k * r) g)) ∧
    (∀ g g' E M t, ((B.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (B.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (B.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (B.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin
