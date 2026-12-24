import RangeKeys.Statement.Rows
import ShortLived.Statement.Quantum
/-! # Range keys against quantum adversaries

A quantum adversary calls `H` and the commitment hash in superposition, and its other moves are classical. `Quantumly` is the
bound at such an adversary's classical shadow. `Solvers` says that the game answers a call of a hash by that one call, and
that each reduction of the bound is a quantum program around the adversary, in the sense of `Common.Hop.Reduction`. So the
advantages in the bound are those of quantum programs: against the identity keys with classical calls of the signing
oracle, and against ML-DSA-65's own MSIS, MLWE and SelfTargetMSIS.

Each reduction keeps uniform random functions, which its routine for calls of the hashes may read at the called point.
The coins and short vectors of honest dealers are not uniform. The routine never reads them, and the reduction draws them
in its classical steps. Lean counts calls and no gates. Two costs stand outside these counts. The tables of a reduction, the
lots shown among them, are read in superposition, which needs memory with quantum access. The private random functions
must be built, from functions that are `2 q`-wise independent for `q` calls or from a further oracle. -/
noncomputable section
namespace RangeKeys.Solver
open Common ShortLived Classical
variable {G : Setting} {Q Z : Type} {R : Q → Type}

/-- The adversary with its list of signatures cut to the first `m`. -/
def cut (m : ℕ) (𝒜 : Adversary G) : Adversary G := fun i => (fun f => { f with sigs := f.sigs.take m }) <$> 𝒜 i
/-- The answers at the points that meet `p`. -/
abbrev On (p : Z → Prop) (V : Z → Type) : {z // p z} → Type := fun z => V z.1
/-- The points of the commitment hash, and the reduction's own oracles other than the short vectors. -/
def IsCommit : Point G → Prop | .g .. => True | _ => False
def IsFlat : Own G → Prop | .vec _ => False | _ => True
/-- A routine for the calls of the two hashes. Other moves are not read. -/
def onCalls (h : Bytes → Prog Q R Out) (g : Label G → Op → Prog Q R (Dig × Cover G)) : (x : Move G) → Prog Q R x.Reply
  | .hash x => h x | .commit e op => g e op | .ask .. => pure none | .sign .. => pure none
/-- A call of `H` goes to the call `h x` below, and a call of the commitment hash to a private random function. -/
def passing (h : (x : Bytes) → Prog (Q ⊕ {z : Point G // IsCommit z}) (Two R (On IsCommit Point.Ans)) Out) (_ : Unit) :=
  onCalls h fun e op => call (Sum.inr (Subtype.mk (Point.g e op) trivial))
/-- `answerG`, on the lots shown so far and the cells that `cell` reads. -/
def readG (cell : (z : Own G) → IsFlat z → Prog Q R z.Ans) (u : Shown G) (e : Label G) (op : Op) : Prog Q R (Dig × Cover G) :=
  match (u e).filter (·.1 = op) with
  | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> cell (.sealed e) trivial
  | none => do let d : Dig ← cell (.cm e op) trivial; pure (d, ← cell (.pad e d) trivial)
/-- The tables of the lattice reductions: the lots shown, at most one entry for each lot, and the points of `H` that were set. -/
abbrev Tables (G : Setting) := Shown G × (Bytes → Option Out)
abbrev Cells (G : Setting) : {z : Own G // IsFlat z} ⊕ Empty → Type := Two (On IsFlat Own.Ans) Nothing
/-- Their routine: a set point or a call of `H`, and `readG`. -/
def reading (t : Tables G) : (x : Move G) → Prog _ (Two (fun _ : Bytes => Out) (Cells G)) x.Reply :=
  onCalls (fun x => (t.2 x).elim (call (Sum.inl x)) pure) (readG (fun z h => call (Sum.inr (Sum.inl (Subtype.mk z h)))) t.1)
/-- The types of the answers of private oracles. -/
def kinds (G : Setting) : List Type := [Dig, Cover G, Dig × Cover G, Fin G.f → Dealt]
/-- The reduction `F` is the run of a layer whose private oracles are uniform on these types, with answers `V`. It answers a call of a hash by
`ans`, from data that meet `fits` and by at most `k` calls, and makes at most `n (qS + 2)` further calls in all, of its private oracles or marked by `o'`,
if the adversary makes at most `qS` other moves. Around an adversary with `q` quantum calls in `d` layers it is a quantum program with `q` and `d`. It
is also an algorithm of the usual model, in which each slot adds one answer, with `2 k q` calls in `2 k d` layers, or with `c q` and
`c d` if the adversary is itself of that model and its answers are coded by type. -/
def Solves {I' α' T : Type} {V : Z → Type} (o' : Q → Bool) (F : Adversary G → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → T),
    Hop.Reduction ⟨σ, Z, V, ν, first, host, last⟩ Move.isHash o' F data fits ans (kinds G) k n c
/-- A bound on a reduction's calls of oracles for one move of the adversary, before those of the one-signer reductions. -/
def perMove (G : Setting) (w : ℕ) : ℕ := 4 * G.N * G.Λ + G.N * w + 4
/-- The game answers a call of a hash by that one call. The cuts change nothing for an adversary that outputs at most `m`
signatures. The forger of an identity key and the solver of MSIS keep no table, and the solvers of MLWE and SelfTargetMSIS
set at most `L` points. -/
def Solvers : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (W : Widths) (m : ℕ),
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host a x s).via (below (G := G) a.2 sk)) ∧
  (∀ 𝒜 : Adversary G, (∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) →
    cut m 𝒜 = 𝒜 ∧ ∀ τ, ShortLived.cut m (toOne E 𝒜 τ) = toOne E 𝒜 τ) ∧
  (Nonempty G.Γ.Sig → ∀ i : Party G,
    Solves Sum.isLeft (toEuf · i) (fun _ => True) (passing fun x => call (Sum.inl (Sum.inl x))) 1 (perMove G w) 1) ∧
  Solves (fun _ : Bytes => true) (fun 𝒜 : Adversary G => toMsis (cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x))
    1 (perMove G w + 7 * m) 1 ∧
  ∀ τ, Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 7 * m + 2)) 3 ∧
    Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 3 * m + 2)) 3
/-- **The bound with numbers, against quantum adversaries** with `k` calls in superposition, in `d` layers, and `h` classical
calls, where `c` bounds all calls of the hashes in all sessions, the parties' own included. `stock` sums `U` solvers and `outer`
up to `N` forgers, so the loss on one instance is `1.006 U`. At `d = 2^64` the small terms are about `2^-215` for `c = 2^96` and
`2^-119` for `c = 2^128`, and they pass 1 at `c = 2^168`. These are the figures for ideal channels and fresh coins. A search
for one 32-byte secret of the specification (a tag key, a secret of ML-KEM or a dealer's coins) gains `4 d c/2^256`, which is
`2^-94` and `2^-62` at these sizes. By estimate, a search among challenges puts each SelfTargetMSIS term near `d k / 2^225`, so the bound is void once `U d k` nears `2^225`: at `U = 2^40` the sum is about `2^-25` for `k = 2^96` and over 1 for `k = 2^128`. -/
def AtRows : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ r, G.OnRow r → G.U ≤ 2 ^ 40 → G.Λ ≤ 2 ^ 13 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Move G) Move.Reply (Forgery G)) (k d h n m c : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + G.extra w n m ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  chance 𝒜.shadow Ending.Forged ≤ outer 𝒜.shadow m + 1.006 * stock E 𝒜.shadow r.widths +
    (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 378 + 1 / 2 ^ 270)
end RangeKeys.Solver
