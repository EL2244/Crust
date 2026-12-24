import Graupel.Proof.Delivery.Plan
open Common
/-! # Graupel: the steps between the run with random functions and the generator's real game

At fixed oracles, the run with random functions decides attempt a by a short program that makes only the calls which
that attempt reads. Its calls are at new points, except for collisions, so it has the law of independent draws. These
draws differ from those of the reduction to the generator in the seed, in the signers' rounded shares and in the pads. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (avg)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-! ## The short program -/
/-- Random functions in place of the PRF, and the random oracles. -/
abbrev laws : (c : Calls) → PMF c.Ans := _root_.Common.laws (fun c : PrfCall => c.2.dist) Oracle.dist
def ora (z : Oracle) : Prog Calls Calls.Ans z.Ans := call (Sum.inr z)
def rf (i j : Party) (x : PrfInput) : Prog Calls Calls.Ans x.Ans := call (Sum.inl (((i, j), x) : PrfCall))
/-- The strings that the parties of the list draw in step B1, in order. -/
def strings : List Party → PMF (Party → Seed)
  | [] => pure 0
  | j :: l => (unif Seed).bind fun s => (strings l).map (update · j s)
/-- The signers' shares of the nonce after step B4, for the noise u and u'. -/
def realShares (κ : Keys) (co : Fin (T - 1) → RQ) (S : Finset Party) (b : E.Block) (k : Fin 7)
    (u : Party → Use.Coins .wideNoise) (u' : Party → Use.Coins .narrowNoise) (j : Party) : Pair :=
  let x := readNonce k fun g => phaseShare (dealt F T N κ co 0 j) S (E.ctNonce b g)
  (fun i => smudge E .wide q (x (i.castAdd _)) (u j i), fun i => smudge E .narrow q (x (i.natAdd _)) (u' j i))
/-- The pad of signer j, from one value v i i' for each pair i < i'. -/
def padSum (S : Finset Party) (v : Party → Party → Vec 6 Fq) (j : Party) : Vec 6 Fq :=
  let f (i : Party) : Vec 6 Fq := if i ∈ S.erase j then v (min j i) (max j i) else 0
  ∑ i, if j < i then f i else -f i
variable (E) in
/-- The blocks of the batch pass, a challenge is good, the test accepts, and the response for the shares y and the pads P
meets the tests of FIPS 204. -/
def Good (t : Task) (a : Attempt) (table : Table) (K : GeneratorSeed) (s : Pair) (Γ : Gamma) (A : Mat) (α : Fin 8 → Streams)
    (y : Party → Pair) (P : Party → Vec 6 Fq) (pick : Option (Fin 16 × Challenge)) : Prop :=
  (∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval table (α k))) ∧ ∃ jc ∈ pick,
    (let r := rejectionTest (generate K (α ⟨a.val / 7, by omega⟩)) a.position jc.2 s Γ; r.2 (rangeOf r.1)) ∧
      (responseClear t.signers A s y P jc.1 jc.2).Fits
/-- The calls that decide attempt a, for the dealer's draws and the strings u. -/
def short (t : Task) (msg : Bytes) (a : Attempt) (κ : Keys) (co : Fin (T - 1) → RQ) (u : Party → Seed) :
    Prog Calls Calls.Ans Bool := do
  let tid := F.hash (.task (F.hash (.sharing κ.table.toPublished T N)) t)
  let o ← each 128 fun j => rf j j (.coins j (u j) .coinOpener ⟨tid, 0, 0⟩)
  let c ← each 128 fun j => ora (.coinCommit tid j (o j))
  let L : ByParty Digest := fun j => if j ∈ t.signers then some (c j).1 else none
  let coin ← ora (.coin tid L (t.signers.sort.map fun j => (c j).2))
  let id ← each 8 fun b => ora (.blockId coin b)
  let α ← each 8 fun b => ora (.streams (id b))
  let rid := F.hash (.blocks (F.hash (.batch tid L coin)) ((List.ofFn fun b : Fin (t.extra + 1) =>
    E.eval κ.table (α (b.castLE t.extra.2))).map fun b => F.hash (.block b)))
  let wide ← each 128 fun j => rf j j (.coins j (u j) .wideNoise ⟨rid, a, 0⟩)
  let narrow ← each 128 fun j => rf j j (.coins j (u j) .narrowNoise ⟨rid, a, 0⟩)
  let v ← each 128 fun i => each 128 fun j => rf i j (.pad i j .w ⟨rid, a, 0⟩)
  let μ ← digest (fun x => ora (.H x)) κ.table.pk msg
  let y := realShares F T N κ co t.signers (E.eval κ.table (α ⟨a.val / 7, by omega⟩)) a.position wide narrow
  let P := padSum t.signers v
  let h ← each 16 fun j => ora (.H (rankedPoints κ.table.A μ (wClear t.signers κ.table.A y P) j))
  let ch ← each 16 fun j => sampleInBall <$> ora (.H (take 48 (h j)))
  pure (decide (E.Right κ ∧ Good E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A α y P ((firstGood ch).map fun j => (j, ch j))))
/-- The dealer, the strings and the short program. -/
def shortRun (t : Task) (msg : Bytes) (a : Attempt) : Prog Calls Calls.Ans Bool := do
  let κ ← keyGen.via ora; let co ← sample (unif (Fin (T - 1) → RQ)); let u ← sample (strings t.signers.toList)
  short F T N t msg a κ co u
/-- The 16 best offsets give different high parts, for each w. -/
def Apart (A : Mat) : Prop := ∀ w : Rounded, Injective fun j => highPart A w (rankedOffset A w j)
/-- The same event on independent draws, for a matrix whose offsets give different points. -/
def drawn (t : Task) (a : Attempt) : ℝ≥0∞ :=
  avg keyGenDist fun κ => avg (unif (Fin (T - 1) → RQ)) fun co => avg (unif (Fin 8 → Streams)) fun α =>
  avg (unif (Party → Use.Coins .wideNoise)) fun u => avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
  avg (unif (Party → Party → Vec 6 Fq)) fun v => avg challengeDraw fun pick =>
    if E.Right κ ∧ Apart κ.table.A ∧ Good E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A α
      (realShares F T N κ co t.signers (E.eval κ.table (α ⟨a.val / 7, by omega⟩)) a.position u u') (padSum t.signers v) pick
    then 1 else 0
/-- The sums of both parts of the shares, modulo q. -/
def sums (S : Finset Party) (y : Party → Pair) : Vec 5 Fq × Vec 6 Fq := (∑ j ∈ S, modq (y j).1, ∑ j ∈ S, modq (y j).2)

/-! ## The steps -/
/-- The plain probe holds whenever the short program says so. -/
def Runs : Prop := Honestly fun E F T N C t I msg => ∀ a, N ≤ 128 → a ∈ I →
  (lazy laws (shortRun F T N t msg a) (fun _ => none) true).toReal ≤ rfPlain F T N C t I msg a
/-- The calls of the short program are at new points, except for collisions among 8 block names, 16 commitment hashes, and
the two digests that make μ. -/
def Fresh : Prop := ∀ (E : Evaluator) (F : Primitives E) T N t msg a,
  drawn F T N t a ≤ lazy laws (shortRun F T N t msg a) (fun _ => none) true + 1 / 2 ^ 370
/-- Few matrices give two offsets with one high part. -/
def Spread : Prop := (unif Mat).toOuterMeasure {A | ¬ Apart A} ≤ 1 / 2 ^ 370
/-- For an evaluator that is right for the key, the sums of the real shares and of the shares in the clear have nearly
one law. -/
def Close : Prop := ∀ (E : Evaluator) (F : Primitives E) T N κ co (S : Finset Party) α k (φ : Vec 5 Fq × Vec 6 Fq → ℝ≥0∞),
  0 < T → T ≤ #S → N ≤ 128 → (∀ j ∈ S, j.val < N) → E.Right κ → E.passes (E.eval κ.table α) → (∀ x, φ x ≤ 1) →
  avg (unif (Party → Use.Coins .wideNoise)) (fun u => avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
      φ (sums S (sharesClear S (nonce (generate (seedOf κ.sk) α) k) u u'))) ≤
    avg (unif (Party → Use.Coins .wideNoise)) (fun u => avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
      φ (sums S (realShares F T N κ co S (E.eval κ.table α) k u u'))) + 1 / 2 ^ 36
end Graupel.Luck.Tie
