import Ml87.Nilas.Statement.LeakQuantum
import Ml87.Nilas.Statement.QuantumU
import Ml87.Nilas.Statement.RowsU
-- A copy of `Nilas.Statement.LeakWhole` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: a Leak counted as a corruption, and Theorem B

The game of `Nilas.Statement.Leak` with a narrower win: the party was never corrupted, and none of its runs ever leaked, on
any key. `gather` plays this game inside the game with no Leak, with the same parties: a Leak of a run corrupts its party below,
after which `gather` plays all of that party's moves itself. So each classical bound on the game with no Leak, and each bound under
the rules on oracles, holds for this win at `gather 𝒜`, with the same moves and `extra` more calls of the oracles. Theorem B is stated
so, and gains nothing from it against leaks: a Leak costs the party as a corruption does. The win of `Nilas.Leak.Bound` is wider,
and no claim gives Theorem B for it. `SolversU` makes the reductions around `gather` quantum programs. The lists that `gather` builds
and scans (runs made below, corrupt parties, copies of one key) stand for indexed tables. -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

variable {P I} in
/-- The state in which a party also counts as corrupt if any run of it leaked. -/
def touched (g : Seen P I) : State P I :=
  { g.1 with corrupt := (g.2.filterMap fun ℓ => (g.1.runs ℓ).map (·.p)) ++ g.1.corrupt }
/-- The probability that the test `wins` passes for a party that was never corrupted and none of whose runs leaked. -/
def wholeOf (wins : Rho × Mat → Output I → State P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Adversary P I) : ℝ :=
  (lazy Point.law (do
    let a ← sample (unif (Rho × Mat))
    let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
    let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via (signing P I keys)
    wins a r.1 (touched r.2)) (fun _ => none) True).toReal
/-- The same for the test of `Nilas.wins`. -/
def whole (n : ℕ) (𝒜 : Adversary P I) : ℝ := wholeOf P I (wins P I) n 𝒜

/-- What `gather` keeps: a state with the corrupt parties and the runs of the parties that it took over, the keys of those
parties, and for each run below, in order, its number in this game and its party. -/
structure Taken where (g : State P I) (known : ℕ → Option (I.PK × I.SK)) (made : List (ℕ × ℕ))
/-- The game's own code for a move of a party `p` that was taken over. It reads the key of `p` alone. -/
def asParty (a : Rho × Mat) (p : ℕ) (x : Move P I) (s : Taken P I) : Below P I (x.Reply × Taken P I) :=
  (fun r => (r.1, { s with g := r.2.1 })) <$>
    onKept P I a x ({ s.g with keys := ((s.known p).map (List.replicate (p + 1))).getD [] }, [])
/-- Takes party `p` over, once: its corruption below gives its key and its runs, in the order of their numbers below. -/
def takeParty (pks : List I.PK) (p : ℕ) (s : Taken P I) : Below P I (Taken P I) :=
  if (s.known p).isSome then pure s else do
    match ← call (Move.corrupt p), pks[p]? with
    | some r, some pk =>
      let rank (b : ℕ) := ((List.range b).filter fun j => s.made[j]?.map (·.2) = some p).length
      let runs (ℓ : ℕ) := if (ℓ, p) ∈ s.made then r.2[rank (s.made.idxOf (ℓ, p))]? else s.g.runs ℓ
      pure { s with g := { s.g with runs := runs }, known := update s.known p (some (pk, r.1)) }
    | _, _ => pure s
/-- A request to run `ℓ` is played here if its party was taken over, and else goes below, to the run's number there. -/
def request {β : Type} (ℓ : ℕ) (s : Taken P I) (here : ℕ → Below P I (β × Taken P I)) (there : ℕ → Below P I β) :
    Below P I (β × Taken P I) := match s.g.runs ℓ with
  | some r => here r.p
  | none => (·, s) <$> there ((s.made.map (·.1)).idxOf ℓ)
/-- How `gather` answers each call. -/
def pass (pks : List I.PK) (a : Rho × Mat) : (x : Call P I) → Taken P I → Below P I (Reply P I x × Taken P I)
  | .inl (.point x), s => (·, s) <$> call (Move.point x)
  | .inl (.offer p L i), s => if (s.known p).isSome then asParty P I a p (.offer p L i) s else do
      match ← call (Move.offer p L i) with
      | .ok y => pure (.ok y, { s with g := { s.g with next := s.g.next + 1 }, made := s.made ++ [(s.g.next, p)] })
      | .error e => pure (.error e, s)
  | .inl (.open ℓ S ds salt sum terms), s => request P I ℓ s (asParty P I a · (.open ℓ S ds salt sum terms) s)
      fun b => call (Move.open b S ds salt sum terms)
  | .inl (.commit ℓ), s => request P I ℓ s (asParty P I a · (.commit ℓ) s) fun b => call (Move.commit b)
  | .inl (.finish ℓ ops), s => request P I ℓ s (asParty P I a · (.finish ℓ ops) s) fun b => call (Move.finish b ops)
  | .inl (.reveal ℓ k salt ds sum ctx M), s => request P I ℓ s (asParty P I a · (.reveal ℓ k salt ds sum ctx M) s)
      fun b => call (Move.reveal b k salt ds sum ctx M)
  | .inl (.answer ℓ k ops), s => request P I ℓ s (asParty P I a · (.answer ℓ k ops) s) fun b => call (Move.answer b k ops)
  | .inl (.other p ctx M), s => if (s.known p).isSome then asParty P I a p (.other p ctx M) s
      else (·, s) <$> call (Move.other p ctx M)
  | .inl (.corrupt p), s => takeParty P I pks p s >>= asParty P I a p (.corrupt p)
  | .inr ℓ, s => match s.made.lookup ℓ with
    | some p => (fun s => (s.g.runs ℓ, s)) <$> takeParty P I pks p s
    | none => pure (s.g.runs ℓ, s)
/-- **The adversary below.** -/
def gather (𝒜 : Adversary P I) : Nilas.Adversary P I := fun i =>
  (·.1) <$> (𝒜 i).serve (pass P I i.2 i.1) ⟨⟨[], [], fun _ => none, 0, []⟩, fun _ => none, []⟩

variable {P I} in
/-- `Nilas.U.Ranked` for adversaries of this game. -/
def Ranked (R : ℕ) (𝒜 : Adversary P I) : Prop := ∀ i, Leaves (fun o => o.L.Ok → ∀ k, o.L.keys.count k ≤ R) (𝒜 i)
/-- The test of a win covers the whole verifier. `gather 𝒜` wins the game with no Leak at least as often, and keeps the ranks
and the counts of `𝒜`. -/
def Gathers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Adversary P I),
  wholeOf P I (Verified.wins P I) n 𝒜 ≤ whole P I n 𝒜 ∧ whole P I n 𝒜 ≤ Nilas.chance P I n (gather P I 𝒜) ∧
  (∀ R, Ranked R 𝒜 → U.Ranked R (gather P I 𝒜)) ∧ ∀ qS U w qI, Bounded I qI → Moves P I 𝒜 qS U w →
    Nilas.Moves P I (gather P I 𝒜) qS U w ∧
    (∀ q, (∀ i, (𝒜 i).Calls Call.isOracle q) → ∀ i, (gather P I 𝒜 i).Calls Move.isOracle (q + extra P qS qI)) ∧
    ∀ v : Rules, v.Bounds Call.isOracle 𝒜 → (v.under id (extra P qS qI)).Bounds Move.isOracle (gather P I 𝒜)
/-- **Theorem B when runs leak**, for a party none of whose runs leaked, against classical adversaries. -/
def BoundU : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 →
  Bounded I qI → Moves P I 𝒜 qS U w → (∀ i, (𝒜 i).Calls Call.isOracle q) → Ranked R 𝒜 →
  whole P I n 𝒜 ≤ Nilas.U.classicalSide P I U W σ0 eS μ n R (q + extra P qS qI) qS w qI (gather P I 𝒜)
/-- **The same under the rules on oracles.** -/
def BoundRulesU : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules), (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 →
  Bounded I qI → Moves P I 𝒜 qS U w → Ranked R 𝒜 → v.Bounds Call.isOracle 𝒜 →
  whole P I n 𝒜 ≤ Nilas.U.rulesSide P I U W σ0 eS μ n R qS w qI (gather P I 𝒜) (v.under id (extra P qS qI))
/-- **At the rows**, against classical adversaries: the figures of `Nilas.U.AtRows`. -/
def AtRowsU : Prop := ∀ w ∈ rows, ∀ (T L n R q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Moves _ _ 𝒜 qS U m → (∀ i, (𝒜 i).Calls Call.isOracle q) → Ranked R 𝒜 →
  calls (rowParams w T) n (q + extra (rowParams w T) qS (2 * L + 4)) qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  whole _ _ n 𝒜 ≤ outer w T L n (gather _ _ 𝒜) m + (1 + 1 / 2 ^ 23) * Nilas.U.lattice w T L n R U (gather _ _ 𝒜) +
    1 / 2 ^ 203 + R * n / 2 ^ 149 + n / 2 ^ 240
/-- **Theorem B against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers and `h` classical
calls. No claim gives its figures at the rows. -/
def BoundQuantumU : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R qS U w qI q d h : ℕ) (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Call P I) (Reply P I) (Output I)),
  (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 → Bounded I qI → Moves P I 𝒜.shadow qS U w → Ranked R 𝒜.shadow →
  𝒜.Caps Call.isOracle 1 q d h → whole P I n 𝒜.shadow ≤
    Nilas.U.rulesSide P I U W σ0 eS μ n R qS w qI (gather P I 𝒜.shadow) ((Rules.quantum q d h).under id (extra P qS qI))
/-- The reduction `F` of the game with no Leak, run on `gather 𝒜`, is a solver with the routine, tables and counts of quantum calls
of `F`. A move costs the calls of `gather` and two moves of `F`. -/
def SolvesAround {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool)
    (F : Nilas.Adversary P I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (qI k n c : ℕ) : Prop :=
  Solves P I (laws (V₀ := Nothing) (fun e => e.elim) ν) o' (fun 𝒜 => F (gather P I 𝒜)) (fun t : Unit × T => fits t.2)
    (fun t x => right (route t.2 x)) k ((P.T + 5 + qI) * k + 2 * n) c
/-- The four reductions of Theorem B, as `Nilas.Solvers` and `Nilas.U.Solvers` state them, around `gather`. The certified count of
the lattice solvers' classical calls is loose, about twice that of `Nilas.U.perMoveU`: above `2^92` at the first row and `U = qS = 2^40`. -/
def SolversU : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (n U w qI : ℕ), Bounded I qI →
  (∀ 𝒜 : Adversary P I, (∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) →
    ∀ i, Leaves (fun o => o.sigs.length ≤ w) (gather P I 𝒜 i)) ∧
  (∀ p, SolvesAround P I Point.law Sum.isLeft (Nilas.toEuf P I n p) (fun _ : Unit => True)
    (fun _ x => byOracle P I p [] (.inl x)) qI 1 (perMove P n qI) 1) ∧
  SolvesAround P I Point.law (fun _ : Bytes => true) (fun 𝒜 => Nilas.toMsis P I n (Nilas.cut w 𝒜)) (fun _ : Unit => True)
    (fun _ x => plainly P I [] (.inl x)) qI 1 (perMove P n qI + 3 * w) 1 ∧
  (∀ u, SolvesAround P I (laws (Nilas.U.Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toKeyT W σ0 U u (Nilas.U.toCoreU P I U n none u (Nilas.cut w 𝒜)) i.1 i.2)
    (Nilas.U.SmallU P U) (Nilas.U.fromBox P I) qI 2 (Nilas.U.perMoveU P n U w qI) 3) ∧
  ∀ g, SolvesAround P I (laws (Nilas.U.Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) =>
      Many.toSisMany W U (Many.cut w (Nilas.U.toCoreU P I U n (some g) 0 (Nilas.cut w 𝒜)).out) i.1 i.2)
    (Nilas.U.SmallU P U) (Nilas.U.fromBox P I) qI 2 (Nilas.U.perMoveU P n U w qI) 3
end Nilas.Leak
