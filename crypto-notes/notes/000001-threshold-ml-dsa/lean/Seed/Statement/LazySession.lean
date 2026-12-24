import Seed.Statement.Lazy
import Seed.Statement.SessionSeeded
/-! # The session's reductions are local

The reductions of Seed.Statement.SessionKem, SessionSigned and SessionSeeded keep the game's state. They read the seeds
of all keys and the long-term secrets once, at their start. Then a round reads roundReads cells at most, and any other
call a few. The bound counts all points of F and is not tight. At |F| = 3,329 and 1,960 rows a round reads 2^31 cells
at most, so 2^64 calls with 2^43 rounds and 2^39 processes read fewer than 2^75. The simulators pass one round on for
one, so the count holds through them. It counts cells and not bytes: a key, seed or digest has 32 to 64 bytes, and the
largest cell, a stream, is a point of all rows with 2^17 bytes or more. True values read no cell, since they
interpolate the points that processes hold. Steps of computation are not counted: at N = 128 a call that reads a true
value takes up to 2^37 multiplications, and the search for a seed's holder needs an index. Adversaries are classical. -/
noncomputable section
namespace Seed.Session.Real
open Classical Common Cells
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} [Fintype L]
  [Fintype EK] [Fintype Ct] [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (Dg Y : Type) [Fintype Dg] [Nonempty Dg] [Fintype Y] [Nonempty Y]
/-- One cell for each input of a hash, each draw of a process under the name of a run, and each value that stands in
for a seed or a tail. -/
def drawCells : Cells (Draws w Dg Y) :=
  .of ⟨fun z => (z.hash, z.part, z.blind, z.key, z.pad, z.stream, z.weigh, z.seed, z.freshSeed, z.freshTail),
      fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun _ => rfl, fun _ => rfl⟩ <|
    (table (In w Dg) (one Dg)).prod <| (table w.τ.Run (table F (one p.Coin))).prod <|
    (table w.τ.Run (table F (one (Blind (F := F) w.τ)))).prod <|
    (table Dg (table V (table F (table F (table K (one K)))))).prod <|
    (table Dg (pi fun v => table F (table F (table K (one (p.Pair v)))))).prod <|
    (table Dg (table F (table F (table K (one (Point p w.τ)))))).prod <|
    (table Dg (table F (table (F → Option Dg) (one G)))).prod <| (table Dg (table U (table p.Head (one Y)))).prod <|
    (table w.τ.Run (table U (one Y))).prod (table w.τ.Run (pi fun v => one (p.Tail v)))
/-- One cell for each key seed, each long-term secret and the coins of each ciphertext. -/
def secretCells : Cells (Secrets w) := (table (Pr ⊕ P) (one Sd)).prod <| (table P (one K)).prod <|
  table w.τ.Run (table F (table F (table Bool (one Cn))))
/-- The last cell holds the coins of the planted ciphertext. -/
def kemCells : Cells ((Secrets w × Draws w Dg Y) × Cn) := ((secretCells w).prod (drawCells w Dg Y)).prod (one Cn)
def roundReads (V F : Type) [Fintype V] [Fintype F] : ℕ :=
  120 * ((Fintype.card V + Fintype.card F + 1) * (Fintype.card F + 1))

/-- The reduction to IND-CCA security. Its written host reads few cells beside the seeds sd, the secrets la and the
planted coins m, so the reduction is local. It asks for N decapsulations a round and one a vote at most. -/
def SessionLazy (kem : Kem Sd Cn EK DK Ct K) : Prop := ∀ (α : Type) real (c : Link Pr F) ek y,
  (∀ sd la m x st, Reads (kemCells w Dg Y) (cost (· matches .game (.round ..)) (roundReads V F) 5 x)
    fun d => kemHost real kem c ek y (((sd, la, d.1.1.2.2), d.1.2), m) x st) ∧
  Local (kemCells w Dg Y) (whole _) (cost (· matches .game (.round ..)) (roundReads V F) 5)
    (Fintype.card (Pr ⊕ P) + Fintype.card P + 1)
    (fun 𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α => toCca real kem c 𝒜 ek y) ∧
  ∀ (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) N n v, (∀ s, (p.committee s).card ≤ N) →
    𝒜.Calls (· matches .game (.round ..)) n → 𝒜.Calls (· matches .game (.vote ..)) v →
      (toCca real kem c 𝒜 ek y).Calls (fun _ => true) (N * n + v)

variable {w Dg} {Ss SK O Rn Sg : Type} [Fintype Ss] [Nonempty Ss]
/-- The simulator for real signatures, and the reduction to EUF-CMA security once it has the key, with one cell for each
signing seed. The simulator makes one round for one, and two calls at most for one. -/
def SignedLazy (sig : Option (Pr ⊕ P) → Sig Ss L SK (Msg w Dg O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K) : Prop :=
  ∀ α : Type, Local (table (Pr ⊕ P) (one Ss)) (whole _) (fun _ => 2) (Fintype.card (Pr ⊕ P))
    (fun 𝒜 : SAdversary w Dg Y Ss O Rn Sg α => unsign sig 𝒜) ∧
  (∀ (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) n,
    (𝒜.Calls (· matches .round ..) n → (unsign sig 𝒜).Calls (· matches .game (.round ..)) n) ∧
    (𝒜.Calls (fun _ => true) n → (unsign sig 𝒜).Calls (fun _ => true) (2 * n))) ∧
  ∀ real a key, Local (((secretCells w).prod (drawCells w Dg Y)).prod (table (Pr ⊕ P) (one Ss)))
    (whole (SDraws w Dg Y Ss)) (cost (· matches .round ..) (roundReads V F) 5)
    (2 * Fintype.card (Pr ⊕ P) + Fintype.card P + 1)
    (fun 𝒜 : SAdversary w Dg Y Ss O Rn Sg α => forgeOn sig real kem a 𝒜 key)

variable (w Dg Ss O Rn Sg) (Gs Lg : Type) [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
/-- One cell for each input of the oracles on seeds, where each ciphertext's coins are an output of their own. -/
def expandCells : Cells (Expand w Ss Gs Lg) :=
  .of ⟨fun T => (T.pre, T.post, T.lasting), fun (a, b, c) => ⟨a, b, c⟩, fun _ => rfl, fun _ => rfl⟩ <|
    (table S (table F (table Gs (one (Sd × Ss))))).prod <| (table w.τ.Run (table F (table Gs
      ((table F (table Bool (one Cn))).prod (one (p.Coin × Blind (F := F) w.τ)))))).prod (table Lg (one (Sd × K)))
/-- The simulator for expanded seeds reads each seed and long-term secret once, at its start. It makes one round for
one, and three calls at most for one. -/
def SeededLazy : Prop := ∀ α : Type,
  Local ((table Pr (one Gs)).prod <| (table P (one Lg)).prod (expandCells w Ss Gs Lg))
    (whole ((Pr → Gs) × (P → Lg) × Expand w Ss Gs Lg)) (fun _ => 4) (Fintype.card Pr + Fintype.card P)
    (fun 𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α => toSigned 𝒜) ∧
  ∀ (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) n,
    (𝒜.Calls (· matches .signed (.round ..)) n → (toSigned 𝒜).Calls (· matches .round ..) n) ∧
    (𝒜.Calls (fun _ => true) n → (toSigned 𝒜).Calls (fun _ => true) (3 * n))
end Seed.Session.Real
