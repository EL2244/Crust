import Common.Tools.GaussMeasure
import Cost.Statement.Sponge
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
import MoulinMajority.Counted.Library
/-! # Majority Moulin on bytes: unforgeability and key consistency with counted reductions

The game, its wins and the formulas are those of Model/Bytes/ManyKeys. The adversary gets a stream of G or Prf whole,
as one number. The direct call of "tie" is left out, and G gives its 21 rows in 21 calls. A reduction costs its own
steps T (spent), twice the upkeep of its copies of tables, and its answers to queries. A circuit runs twice, and may
serve a classical query too. The form φ and the potential Φ may follow the prices and the adversary, and change no
output. Each lattice term gains 4 ε T, the term of ML-KEM gains nothing, and a negative gain counts as 0. The concrete
form holds for query depth at most 2^32 and 2^60 attempts, with a floor of 2^-70, and of 2^-38 for quantum
adversaries. Corruption is static, the hashes are random oracles, SelfTargetMSIS has the two calls of the verifier,
and the quantum reading (Cost.Superposed.Row) needs memory of over 2^115 bits read in superposition at 2^72 messages,
and private oracles as keyed sponges with no term.

Limits of the count, beside those of proofs/counted-reductions.md.
- The adversary pays g for each block of the sum of its strings' lengths, and for each further block up to the last
bit that it reads. An adversary that shares classical first blocks among queries, or picks a part of an answer by an
index in superposition, pays less. There the reduction still pays the stated units, and no ratio is claimed.
- The walks over two states need a look-up that keeps equal values in one cell, which no number counts. It adds at most 9 bits to T on each path while T is at
  most 2^248, and nothing against classical adversaries (proofs/counted-premises.md, Lemmas 1 and 4, under premises (P1) to (P3) there).
- The upkeep of copies counts twice. The units count one pass forward at each query. That four gates a unit also cover the forward pass and the laying at each
  query is premise (P2) of proofs/counted-premises.md. If laying takes one step of 72 gates for each unit in each pass, the ratios grow by a factor under 19
  (Lemma 5 there). -/
open Cost Cost.Circuit Shared.Gauss
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Forgery
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
open Common (Layer Gains Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.Counted (Prices Caps Family Close room Given)
variable {G : Setup} {α : Type}

/-- The adversary's calls: queries of H, ExpandA, Hash, G and Prf, and the moves of the game on bytes. -/
inductive Call (G : Setup)
  | h (y : Bytes) | a (rho : Key) | hash (y : Bytes) | g (w y : Bytes) | prf (key w y : Bytes)
  | committee (ρ : ℕ) (data : Bytes) | outside (h : Party G) (ct : Bytes) (y : Bytes ⊕ List Bytes) (i j low high : Bytes)
  | start (j : Party G) (task : Bytes) | reply (c : ℕ) (common private' : Bytes) | abort (c : ℕ) | sign (c : ℕ) (opening : Bytes)
  | hedge (y : Bytes) (n : ℕ) | refused (c : ℕ) (o : Party G)
abbrev Call.Reply : Call G → Type | h _ => Out | a _ => Mat | hash _ => Common.Dig | g .. | prf .. => ℕ | _ => Option Bytes
/-- Queries are of the kinds 0 to 4, and moves of kind 5. -/
def Call.kind : Call G → ℕ | h _ => 0 | a _ => 1 | hash _ => 2 | g .. => 3 | prf .. => 4 | _ => 5
def Call.isOra (z : Call G) : Bool := z.kind < 5
/-- A stream as one number, low byte first. -/
def digits {n : ℕ} (s : Fin n → Fin 256) : ℕ := ∑ i, (s i).val * 256 ^ i.val
/-- Each call becomes one call of the game on bytes. -/
def Call.read : (z : Call G) → Prog (ByteMove G) ByteMove.Reply z.Reply
  | h y => call (ByteMove.ora (.h y)) | a rho => call (ByteMove.ora (.a rho)) | hash y => call (ByteMove.fn (.hash y))
  | g w y => digits <$> call (ByteMove.fn (.g w y)) | prf key w y => digits <$> call (ByteMove.fn (.prf key w y))
  | committee ρ d => call (ByteMove.committee ρ d) | outside s ct y i j u v => call (ByteMove.outside s ct y i j u v)
  | start j d => call (ByteMove.start j d) | reply c u v => call (ByteMove.reply c u v) | abort c => call (ByteMove.abort c)
  | sign c d => call (ByteMove.sign c d) | hedge y n => call (ByteMove.hedge y n) | refused c o => call (ByteMove.refused c o)
/-- The layer that passes each call on to the game on bytes. -/
def plain (α : Type) : Layer (Party G → Bytes) (Call.Reply (G := G)) α (Party G → Bytes) (ByteMove.Reply (G := G)) α :=
  ⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun z s => (·, s) <$> z.read.via fun y => call (Sum.inl y), fun a _ => pure a⟩
abbrev Adversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Call G) Call.Reply α
instance : Data (Call G) := ⟨fun
  | .committee ρ d => code (2, ρ, d) | .outside h ct y i j u v => code (3, h, ct, y, i, j, u, v) | .start j d => code (4, j, d)
  | .reply c u v => code (5, c, u, v) | .abort c => code (6, c) | .sign c d => code (7, c, d) | .hedge y n => code (8, y, n)
  | .h y => code (9, y) | .a rho => code (10, rho) | .hash y => code (11, y) | .g w y => code (12, w, y)
  | .prf key w y => code (13, key, w, y) | .refused c o => code (14, c, o)⟩
instance : ∀ z : Call G, Data z.Reply := fun z => by cases z <;> infer_instance
instance : ∀ z : Call G, Nonempty z.Reply := fun z => by cases z <;> infer_instance
variable (k : Kit G) (x : Caps)
/-- At most M messages, each of at most B bits, and an output of at most B bits. -/
def Brief [Data α] (A : Adversary G α) : Prop := Sends Call.isOra A x.M ∧ ∀ i,
  Law.Calls (fun z => !z.isOra ∧ x.B < (code z).size) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B
/-- The claim holds for the gains of A, for its count of queries, and if it is the shadow of a quantum adversary. -/
def Against (A : Adversary G α) (claim : Gains → Prop) : Prop := (∀ v : Gains, v.Bounds Call.isOra A → claim v) ∧
  (∀ n, (∀ i, Law.Calls Call.isOra (A i) n) → claim (Gains.counted n)) ∧
  ∀ (Q : Quantum.Attacker _ _ _ α) n d h, Q.Caps Call.isOra 1 n d h → A = Q.shadow → claim (Gains.quantum n d h)
/-- The chance that A wins the game on bytes. -/
def win (last : α → State G → Box.X Bool) (A : Adversary G α) : ℝ := (onBytes k last).chance ((plain α).run A)

/-- The register of a query of kind j whose strings are numbers of at most u, v and w bits. -/
def site (j u v w : ℕ) : Shape := let s (n : ℕ) := Shape.cell n (known (Val.num 0)) (known (Val.num 0))
  node (known (Val.num (9 + j))) (match j with | 3 => node (s u) (s v) | 4 => node (s u) (node (s v) (s w)) | _ => s u)
/-- The shape of the answer to a query of each kind. -/
def answer : ℕ → Shape | 0 => .bits 2049 | 1 => Circuit.answer 0 1 | 2 => .bits 513 | _ => .bits (2 ^ 28)
/-- The permutations that give what d reads of the answer. -/
def perms (j : ℕ) (d : Need) : ℕ := squeezed (if j = 1 then 1 else 0) (answer j) d
/-- Private random bits and matrices are laid as circuits, and so are calls of the hash below where the flag is set. No
other call is laid. -/
def lends (below : Bool) : Lent := { Circuit.lent (2 ^ 14) 0 with
  out := fun j t => if j = some 1 ∨ j = some 2 ∨ j = none ∧ below then (Circuit.lent (2 ^ 14) 0).out j t else none }
/-- A classical call pays g for each full block of its input and each block of its whole answer, where a matrix counts as 300 blocks. A call of a game on ML-KEM pays ζ. -/
def toll (y : Prices) : Val ⊕ ℕ × Val → ℕ
  | .inl (.pair ..) => y.ζ | .inl v => y.g * ((v.size - 1) / 1088 + 2)
  | .inr (j, v) => y.g * ((v.size - 1) / 1088 + match j with | 1 => v.snd.nat / 1088 + 1 | 2 => 300 | _ => v.size / 1088 + 1)
variable (y : Prices) (E : Library)
section
variable (c : ℕ → ℕ)
/-- The steps and tolls for a classical query of kind j and ℓ bits. -/
def steps (j ℓ : ℕ) : ℕ := c (48 + 16 * j) + c (49 + 16 * j) * ℓ + y.g * (c (50 + 16 * j) + 2 * (ℓ / 1088))
/-- The units for a query of kind j with strings of ℓ bits, of whose answer p permutations are read: control, reads of
tables from c (63 + 16 j) bits on at keys of at most c (55 + 16 j) bits, calls (twice for a stream past nine
permutations), and the parts after the first. -/
def units (a g j ℓ p : ℕ) : ℕ := let c (i : ℕ) := c (i + 16 * j)
  c 51 + c 52 * ℓ + (if ℓ < c 63 then 0 else (c 53 + c 54 * min ℓ (c 55) + c 56 * a) * a) +
    (if 2 < j ∧ 9 < p then 2 else 1) * (c 57 * g + c 58 * g * ((ℓ + c 59) / 1088)) + (c 60 + c 61 * a + c 62 * g) * (p - 1)
/-- The own steps and tolls, with c 41 more permutations for each block of the cap B at each party and message. -/
def spent (G : Setup) : ℕ := ownSteps x y c G + (G.n + x.M + 1) * (c 41 * y.g * (x.B / 1088 + 1))
/-- The bits that the copies of tables take in over a run. -/
def upkeep : ℕ := room x c + x.M * c 6
/-- Φ s bounds what the copies of tables hold. A move writes at most c 6 bits beside what Φ gains, so all writes sum to at
most the upkeep. -/
def Kept {Q' : Type} [Data Q'] (R' : Q' → Type) [∀ z, Data (R' z)] (M : Reduction) (φ : Shape) (Φ : Val → ℕ) (s : Val) : Prop :=
  φ.Writes keyBits (Val.num 0) s (Φ s) ∧ Φ s ≤ room x c ∧ ∀ z : Call G, ¬ z.isOra → (code z).size ≤ x.B → Ends R' E (2 ^ 14)
    (fun r _ => ∃ m, φ.Writes keyBits s r.1.snd m ∧ m + Φ s ≤ c 6 + Φ r.1.snd) (run E M.host (pair (code z) s)) 0
variable [Data α] (A : Adversary G α) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
  [∀ z, Data (R' z)] [Data α'] [Nonempty α']
/-- The program that the reduction M makes of the adversary A. -/
def runs : I' → Prog Q' R' α' := (M.layer E Call.isOra).run A
/-- M and the form φ, which marks the tables of its state, have length at most c 0. On inputs of at most 2^20 + 2^16 n
bits and replies of at most 2^14, M takes T own steps. It answers each query in τ steps, by circuits in the stated
units at addresses that reach the room, and with no draw by at most c 3 oracle calls. below says whether calls below
are among these. -/
def Costed (T : ℕ) (τ : Call G → ℕ) (below : Bool) : Prop := ∃ (φ : Shape) (Φ : Val → ℕ), M.size + 16 * φ.text ≤ c 0 ∧
  M.Costs I' α' R' E Call.isOra (2 ^ 14) (c 1 + c 2 * G.n) A (2 ^ 20 + 2 ^ 16 * G.n) T (fun s =>
    M.Quick (Call.Reply (G := G)) R' E Call.isOra (2 ^ 14) (c 1) τ s ∧ Kept (G := G) x E c R' M φ Φ s ∧
    ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w,
      Wired (lends below) a g M φ (site j u v w) (fun d => units c a g j (u + v + w) (perms j d)) s) ∧
  Law.Pointwise Call.isOra (Sum.elim (fun _ => below) fun _ => true) (c 3)
    (M.layer E Call.isOra : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α').host
/-- Costed at the own steps spent and the steps of queries. -/
def Fast (below : Bool) : Prop :=
  Costed x E c A M I' R' α' (spent x y c G) (fun z => steps y c z.kind (code z).size) below
end

variable (c : ℕ → ℕ → ℕ) (F : Family)
/-- The numbers c 0 serve ML-KEM, c 1 MLWE and c 2 SelfTargetMSIS. -/
def KemFast [Data α] (A : Adversary G α) (M : Reduction) : Prop := Fast x y E (c 0) A M (Hosts k → Bytes) (ManyKeys.Ask.Reply (ι := Hosts k)) Bool false
/-- The advantage in the IND-CCA2 game for many keys. -/
def cca [Data α] (A : Adversary G α) (M : Reduction) : ℝ := ManyKeys.cca k.K (Hosts k) k.m (runs E A M _ _ _)
/-- The two advantages for key number κ, each with 4 ε T. -/
def lattice (A : Adversary G Win) (κ : ℕ) : ℝ := Chain.mlwe (runs E A (F.mlwe κ) _ _ _) +
  selfTarget (runs E A (F.sis κ) _ _ _) + 4 * x.ε * (spent x y (c 1) G + spent x y (c 2) G)
/-- The reductions are fast, and the bound and its concrete form hold with their advantages. -/
def Forging (A : Adversary G Win) : Prop := let Y := lattice x y E c F A; let Z (b) := cca k E A (F.kem b); let w (b) := win k (adversaryWins b) A
  (∀ b, KemFast k x y E c A (F.kem b)) ∧ (∀ κ < G.maxKeys, Fast x y E (c 1) A (F.mlwe κ) (Mat × Vec 6 Fq) Nothing Bool false ∧
    Fast x y E (c 2) A (F.sis κ) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true) ∧
  (∀ a : ℝ, 1 < a → a ≤ 2 ^ 16 → Against A fun v =>
    let u := ((v.under (2 * ·) (2 ^ 3 * (x.M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (x.M + 2) + 2
    let r := checkError G + samplerFactor G * latticeBound G a (u.under id (1024 * N)) (32 * N) Y
    Close k x v (w true) (Z true) r ∧ Close k x v (w false) (Z false) (r + u.collide 1 (1024 * N) (1 / 2 ^ 512))) ∧
  let figure (e : ℝ) := G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 60 → x.M ≤ 2 ^ 80 →
    ∀ b (Y' Z' : ℝ), kemTerms k (Z b) ≤ Z' → (∀ κ < G.maxKeys, Y κ ≤ Y') → w b ≤ (e + √(Z' + 1 / 2 ^ 70 + 1.001 * G.maxKeys *
      (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y' + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)))) ^ 2
  (∀ (Q : Quantum.Attacker _ _ _ Win) n d h, Q.Caps Call.isOra 1 n d h → A = Q.shadow →
    n ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → figure (1 / 2 ^ 19)) ∧ ((∀ i, Law.Calls Call.isOra (A i) (2 ^ 180)) → figure 0)
/-- Key consistency, with a fast reduction to ML-KEM. -/
def Consistent (A : Adversary G Unit) : Prop := KemFast k x y E c A F.consistent ∧
  Against A fun v => Close k x v (win k inconsistent A) (cca k E A F.consistent) (checkError G + G.maxKeys / 2 ^ 146)
/-- One family of programs serves all prices and adversaries. -/
def Claims : Prop := Given fun _ k x E => ∃ F : Family, ∀ y, let E := { E y with toll := toll y }
  (∀ A, Brief x A → Forging k x y E c F A) ∧ ∀ A, Brief x A → Consistent k x y E c F A
end MoulinMajority.Counted.Forgery
