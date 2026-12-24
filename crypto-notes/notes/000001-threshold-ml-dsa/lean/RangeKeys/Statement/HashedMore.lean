import RangeKeys.Statement.Hashed
import RangeKeys.Statement.Tight
/-! # Names that are digests: one SelfTargetMSIS target, and the reductions as quantum programs

The limits named in `RangeKeys.Statement.Hashed`, `RangeKeys.Statement.Tight` and `RangeKeys.Statement.ListsQuantum` stay. The
routine for the hash of lists reads the first of the functions `F` at the first part of its answer. That for the hash of sessions
reads the first function at the digest of the list and the second at the first part of its answer, and the hashes of lots read the
second at their name. `Solves` holds for each fixed `F` and counts none of these reads. `RangeKeys.Statement.HashedLazy` counts them,
for the solvers in these bounds. The figures for the price of names are those of `AtRows` and `AtRowsQuantum`. -/
noncomputable section
namespace RangeKeys.Hashed
open Common ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type}
variable (c : Cut G) (F : Pads c) (E : Fin G.f ↪ Party G)

omit F in
/-- MSIS if two signatures may be output, MLWE-G for each opened session and SelfTargetMSIS-65 once, with factors. -/
def target (𝒜 : Adversary B X) (m : ℕ) (W : Widths) (x y : ℝ) : ℝ := x * msisTerm c E 𝒜 m + y * (∑ j ∈ range B.most,
    max 0 (Many.mlweG Many.sigma0 fun a b => drawn c fun F =>
      Many.toKeyG W Many.sigma0 B.most j (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜)) a b) +
  World.rom.stmsis65 fun a b => drawn c fun F =>
    Many.toSisMany W B.most (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜)) a b)
/-- **One target for all sessions**, for classical adversaries, with the sizes of `AtRows`. -/
def TightAtRows : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row,
  G.OnRow row → B.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary B X) (k n m t : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) →
  2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 →
  chance 𝒜 ≤ forged 𝒜 + target c E 𝒜 m row.widths 1 (1 + 1 / 2 ^ 23) + (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- The same against quantum adversaries, at the classical shadow. -/
def TightAtRowsQuantum : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row,
  G.OnRow row → B.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move B X) Move.Reply (Forgery B)) (k d h n m t : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + B.more w n m + 30000 * (B.most + 1) ≤ t → d ≤ k → t ≤ 2 ^ 256 →
  chance 𝒜.shadow ≤ forged 𝒜.shadow + target c E 𝒜.shadow m row.widths 1.001 1.003 +
    (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)

/-! ## Quantum programs -/
/-- A routine for the calls of the hashes. Other moves are not read. -/
def onCalls (h : Bytes → Prog Q R Out) (g : Label (bare G) → Op → Prog Q R (Dig × Cover (bare G)))
    (d : Label (bare G) → Op → Prog Q R (X.Bits × Op)) (s : Name B → Prog Q R Dig) : (x : Move B X) → Prog Q R x.Reply
  | .hash x => h x | .commit e op => g e op | .draw e σ => d e σ | .name x => s x
  | .open _ => pure () | .turn .. => pure none | .vouch .. => pure none | .other .. => pure none | .sign .. => pure none
/-- The routine of `toNamed`. -/
def routine (_ : Unit) : (x : Move B X) → Lower c F B X x.Reply :=
  onCalls (fun x => send c F (.hash x)) (fun e op => send c F (.commit e op)) (fun e σ => send c F (.draw e σ)) (answer c F)
/-- The hashes that the forger of an identity key keeps as private random functions. -/
def IsKept : Point B X → Prop | .inl z => IsLot z | .inr _ => True
def eufRoutine (_ : Unit) : (x : Move B X) → Prog ((Bytes ⊕ Bytes) ⊕ {z : Point B X // IsKept z})
    (Two (Two (fun _ => Out) fun _ => Option G.Γ.Sig) (Solver.On IsKept Point.Ans)) x.Reply :=
  onCalls (fun x => call (Sum.inl (Sum.inl x))) (fun e op => call (Sum.inr (Subtype.mk (Sum.inl (Full.Point.g e op)) trivial)))
    (fun e σ => call (Sum.inr (Subtype.mk (Sum.inl (Full.Point.draw e σ)) trivial))) fun x => call (Sum.inr (Subtype.mk (Sum.inr x) trivial))
/-- The reduction `S` is the run of a layer that answers a call of a hash by `ans`, as in `Lists.Runs`. -/
def Runs (o' : Q → Bool) (S : Adversary B X → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : Move B X) → Prog (Q ⊕ Z) (Two R V) x.Reply) (kinds : List Type) (k n s : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → T),
    Hop.Reduction ⟨σ, Z, V, ν, first, host, last⟩ Move.isHash o' S data fits ans kinds k n s
/-- The same for a reduction `S` of the first game after `toStart`. A slot of the adversary costs `2 k` calls in the usual model. -/
def RunsAfter (B : Book G) (X : Full.Dealing G) (w : ℕ) (S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α')
    (fits : T → Prop) (ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) x.Reply) (k n : ℕ) : Prop :=
  Runs (fun _ => true) (fun 𝒜 : Adversary B X => S (toStart c F E 𝒜))
    (fun t : Unit × Unit × Full.Shown (bare (bare G)) (bareDealing (bareDealing X)) × T => fits t.2.2.2)
    (fun t x => (routine c F t.1 x).via (Hop.readsBoth
      (fun u y => (Lists.routine (Y := shown c F B) u.1 y).via (Hop.readsBoth (Full.after ans) u.2)) t.2))
    (Fin c.M :: (X.Bits × Op) :: Solver.kinds (bare (bare G))) k
    (((B.n + 1) * w + 2) * k + 2 * ((shown c F B).perStep 0 * k + (G.N + 3) * (2 * n))) (2 * k)
open Solver in
/-- **The forger of an identity key is a quantum program** around a quantum adversary, and so is each lattice solver at each fixed
`F`. The cuts change nothing. `Lazy.Solves` treats the lattice solvers with `F` among their private random functions. -/
def Solves : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) F E w, B.Fit E w → ∀ (W : Widths) σ0 (u m : ℕ),
  let G' := bare (bare G)
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (B := B) (X := X) a x s).via (below sk)) ∧
  (∀ (𝒜 : Adversary B X) n, Asks 𝒜 n m → let S := toStart c F E 𝒜
    Solver.cut m S = S ∧ (∀ j, ShortLived.cut m (toRank (G := G') E S j) = toRank (G := G') E S j) ∧
      Many.cut m (Tight.toMany (G := G') E S) = Tight.toMany (G := G') E S) ∧
  (Nonempty G.Γ.Sig → ∀ j : Fin B.n, Runs Sum.isLeft (toEuf (X := X) · j) (fun _ => True) eufRoutine
    [Dig × Cover (bare G), X.Bits × Op, Dig] 1 ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w) 1) ∧
  RunsAfter c F E B X w (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x)) 1 (perMove G' 0 + 7 * m) ∧
  (∀ j, RunsAfter c F E B X w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 7 * m + 2)) ∧
    RunsAfter c F E B X w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 3 * m + 2)) ∧
    RunsAfter c F E B X w (Tight.keySolver (G := G') E W σ0 u m j)
      (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))) ∧
  RunsAfter c F E B X w (Tight.sisSolver (G := G') E W u m)
    (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))
end RangeKeys.Hashed
