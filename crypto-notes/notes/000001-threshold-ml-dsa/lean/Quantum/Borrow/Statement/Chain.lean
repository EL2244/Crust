import Quantum.Borrow.Statement.Near
import Quantum.Lift.Statement.Alone
/-! # From solvers with private oracles to the problems beside the hash alone

A design's solver is a layer's run, aside ν p, or a program in a world with further oracles. Held makes private oracles
further oracles of the world, Problems borrows them from the hash, and Alone names the circuit of the usual model that
results. StockBeside follows the stock signer down this way, and StockOne goes on to SelfTargetMSIS with one oracle. -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function
variable {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type}

/-- Code with no state, whose answers to oracle calls make at most m calls, and whose answers to messages make none. -/
def Stateless : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (g : (x : Q) → Prog G RG (R x)) (fin : α → β)
  (A : Attacker I Q R α) (o : Q → Bool) a (j m q d h : ℕ), (∀ x, o x → Law.Plain a (g x) m) → (∀ x, ¬ o x → Law.Calls a (g x) 0) →
  A.Caps o j q d h → let B := A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> g c, fun r _ => pure (fin r)⟩
  B.Caps a (j * m) q d (m * h) ∧ ∀ i, fin <$> (A.shadow i).via g = B.shadow i
/-- The renaming g of calls, for a forger that also asks for signatures. -/
def beside {W W' : World} (g : (c : W.Q ⊕ Z) → W'.Prog (Two W.R V c)) : (c : (W.Q ⊕ Bytes) ⊕ Z) →
    Prog (W'.Q ⊕ Bytes) (Two W'.R fun _ => Option Sig) (Two (Two W.R fun _ => Option Sig) V c)
  | .inl (.inl y) => (g (.inl y)).via fun x => call (Sum.inl x)
  | .inl (.inr m) => call (Sum.inr m)
  | .inr z => (g (.inr z)).via fun x => call (Sum.inl x)
/-- A solver in W with the private oracles ν has the advantage of the renamed solver in W'. -/
def Equal (W W' : World) (ν : (z : Z) → PMF (V z)) (g : (c : W.Q ⊕ Z) → W'.Prog (Two W.R V c)) : Prop :=
  (∀ χ (D : _ → _ → Prog _ _ Prop), W.mlwe χ (fun a t => aside ν (D a t)) = W'.mlwe χ fun a t => (D a t).via g) ∧
  (∀ b₁ b₂ (B : _ → Prog _ _ _), W.msis b₁ b₂ (fun a => aside ν (B a)) = W'.msis b₁ b₂ fun a => (B a).via g) ∧
  (∀ b₁ b₂ (B : _ → _ → Prog _ _ _), W.stmsis b₁ b₂ (fun a t => aside ν (B a t)) = W'.stmsis b₁ b₂ fun a t => (B a t).via g) ∧
  (∀ full χ ω (B : _ → Prog _ _ (Bytes × Sig)), W.nma full χ ω (fun a => aside ν (B a)) = W'.nma full χ ω fun a => (B a).via g) ∧
  ∀ full χ L ω (B : (Rho × Mat) × Vec 6 Fq → Prog _ _ (Bytes × Sig)),
    (W.mldsa full χ L ω).euf W.env (fun a => aside ν (B a)) = (W'.mldsa full χ L ω).euf W'.env (fun a => (B a).via (beside g)) ∧
    (W.mldsa full χ L ω).suf W.env (fun a => aside ν (B a)) = (W'.mldsa full χ L ω).suf W'.env fun a => (B a).via (beside g)
/-- Two families of further oracles as one, and the renaming of calls to it. -/
def both (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) : (c : Z₀ ⊕ Z) → PMF (Two V₀ V c) | .inl z => ν₀ z | .inr z => ν z
def regroup : (c : (Bytes ⊕ Z₀) ⊕ Z) → Prog (Bytes ⊕ Z₀ ⊕ Z) (Two (fun _ => Out) (Two V₀ V)) (Two (Two (fun _ => Out) V₀) V c)
  | .inl (.inl x) => call (Sum.inl x)
  | .inl (.inr z) => call (Sum.inr (Sum.inl z))
  | .inr z => call (Sum.inr (Sum.inr z))
/-- Private oracles are further oracles of the world. -/
def Held : Prop := ∀ (Z Z₀ : Type) (V : Z → Type) (V₀ : Z₀ → Type) (ν : (z : Z) → PMF (V z)) (ν₀ : (z : Z₀) → PMF (V₀ z)),
  Equal .rom (.romWith ν) ν call ∧ Equal (.romWith ν₀) (.romWith (both ν₀ ν)) ν regroup
/-- The circuit on the hash alone: the reduction's code around A, cut, with borrowed oracles, and unrolled into single
queries. Answers are added bytewise here, and Unrolls gives the same counts for bits. -/
def alone {I J Q α β γ : Type} {R : Q → Type} (ρ : Room Bytes Out Z V) (A : Attacker I Q R α)
    (c : Code I R α J (Two (fun _ : Bytes => Out) V) β) (fin : β → γ) (b : β) (j n : ℕ) : Attacker J Bytes (fun _ => Out) γ :=
  (((A.inside c).trimmed (fun _ => true) b n).inside (ρ.code J fin)).unrolled (fun _ => true) (fun _ o => o) (j * max 1 ρ.k)
/-- c is F's own code, and the circuit has 2 j m queries for each of A's, in 2 j m layers for each of A's. -/
def OnHash {I J Q α β γ : Type} {R : Q → Type} (ρ : Room Bytes Out Z V)
    (F : (I → Prog Q R α) → J → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) β) (A : Attacker I Q R α) (fin : β → γ) (b : β) (j q d n : ℕ)
    (c : Code I R α J (Two (fun _ : Bytes => Out) V) β) : Prop := let m := max 1 ρ.k
  (∀ p i, F p i = c.run p i) ∧ (alone ρ A c fin b j n).Usual (fun _ => true) (fun _ o => o) (2 * (j * m) * q) (2 * (j * m) * d) (m * n) ∧
    ∀ i, SameOnTables (fun _ => true) (fin <$> (F A.shadow i).via ρ.lend) ((alone ρ A c fin b j n).shadow i)
/-- Each reduction that lifts beside further oracles gives an algorithm of the usual model beside H alone. As Lifts, this
says something on cost only for a named F. The second clause is for forgers that ask for N signatures. -/
def Alone : Prop := (∀ (I J Q Z α β γ : Type) (R : Q → Type) (V : Z → Type) (ρ : Room Bytes Out Z V) F (A : Attacker I Q R α) ok
    (fin : β → γ) b (j q d n : ℕ), Lifts F A (fun _ => true) ok q d n → (∀ f, ok f → Law.Plain (fun _ => true) f j) →
    ∃ c : Code I R α J _ β, OnHash ρ F A fin b j q d n c) ∧
  ∀ (Z : Type) (V : Z → Type) (ρ : Room Bytes Out Z V) (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) _ (Bytes × Sig))
    b (j q d h N : ℕ), A.Caps Sum.isLeft j q d h → Sends Sum.isLeft A.shadow N → let m := max 1 ρ.k
    let enc : (x : Bytes ⊕ Bytes) → Two (fun _ => Out) (fun _ => Option Sig) x → Out := fun | .inl _, o => o | .inr _, _ => 0
    let U := ((A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> lendSigning ρ c, fun a _ => pure (moved a)⟩).trimmed
      (!Sum.isLeft ·) b N).unrolled Sum.isLeft enc (j * m)
    U.Usual Sum.isLeft enc (2 * (j * m) * q) (2 * (j * m) * d) (m * h) ∧ Sends Sum.isLeft U.shadow N ∧
      ∀ i, SameOnTables Sum.isLeft (moved <$> (A.shadow i).via (lendSigning ρ)) (U.shadow i)
/-- A claim P on each forger against ML-DSA-65 on ideal draws, with t₀ shown, that has further oracles ν, with values in finite types,
which k blocks give at the price e. n counts the key-only forger's classical calls. -/
def EachForger (P : ∀ {Z : Type} {V : Z → Type} (_ : (z : Z) → PMF (V z)) (_ : Room Bytes Out Z V) (e : ℝ → ℝ) (L q d n : ℕ)
    (_ : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig))
    (bound : ℝ → ℝ), Prop) : Prop :=
  ∀ (Z : Type) (V : Z → Type) [∀ z, Fintype (V z)] ν (k : ℕ) (name : Z × Fin k ↪ Bytes) read apart e (L q d h qs : ℕ) A enc,
    let ρ : Room Bytes Out Z V := inBytes name read apart
    A.Usual Sum.isLeft enc q d h → Sends Sum.isLeft A.shadow qs → Share ν (ρ.cell (unif Out)) e →
    P ν ρ e L q d ((L + 2) * qs + h) A fun p => stockBound (sharp q d h) L qs p + 1 / 2 ^ 395
/-- **Stock ML-DSA-65, down to the problems beside H alone.** The three solvers are named circuits on H. As in
StockQuantum, each query is compared with the written points. -/
def StockBeside : Prop := EachForger fun ν ρ e L q d n A bound => let W := World.romWith ν
  ∃ c₁ c₂ c₃, OnHash ρ (fun p => uncurry (toMlwe W true 55 (toKeyOnly ν L p))) A id False 1 q d (n + 4) c₁ ∧
    OnHash ρ (fun p => uncurry (toStmsis W true (toKeyOnly ν L p))) A id default 1 q d (n + 3) c₂ ∧
    OnHash ρ (toMsisStrong ν Stock.key L) A id 0 1 q d (n + 3) c₃ ∧
    let p := World.rom.mlwe65 (curry (alone ρ A c₁ id False 1 (n + 4)).shadow) +
      World.rom.stmsis65 (curry (alone ρ A c₂ id default 1 (n + 3)).shadow) + 2 * e (2 * q + n + 4) + e (2 * q + n + 5)
    W.euf65 true L A.shadow ≤ bound p ∧
    W.suf65 true L A.shadow ≤ bound (p + World.rom.msis65 (alone ρ A c₃ id 0 1 (n + 3)).shadow + e (2 * q + n + 3))
/-- The two advantages of Cells.Alone at the circuit A with h classical calls: the published problem, by a solver with no
oracle of its own, and the permutation E beside one uniform random oracle. -/
def published {K : Type} [Fintype K] [Nonempty K] [Nonempty Challenge] (E : K → Equiv.Perm Seed)
    (A : Attacker ((Rho × Mat) × Vec 6 Fq) Bytes (fun _ => Out) World.Target) (h N : ℕ) [NeZero N] (apart : Cells.Roomy) : ℝ :=
  let A' := A.around (fun i : Mat × Vec 6 Fq => (fun rho => (((rho, i.1), -i.2), ())) <$> sample (unif Rho)) fun a _ => pure a
  let B := ((A'.through (Cells.two.merge named E)).around (fun i => pure (i, i)) fun r i =>
    pure (r.1.1, spread r.1.2.1 - (i.1.app r.1.2.2 + scale r.2 i.2), r.1.2.2, r.2)).inside typed
  let C := (B.trimmed (fun _ => true) default (4 + 2 * h)).inside ((Cells.room apart).code _ fun r => (longer 2000 r.1, r.2))
  let T := ((A'.through (Cells.two.teller named (unif _) (good 724481) uniformBall)).trimmed (fun _ => true) False (6 + 3 * h)).inside
    (reading (W' := fun _ => Fin N) id (Cells.told N))
  stmsisPublished (fun M t => (C.shadow (M, t)).via Cells.asChallenge) + TwoStep.sprp E (aside (fun _ => unif (Fin N)) (T.shadow ()))
def oneLoss (D : ℝ) : ℝ := D / 2 ^ 156 + D ^ 2 / 2 ^ 392 + D ^ 3 / 2 ^ 383
/-- The term for SelfTargetMSIS in StockBeside, in the published form with one oracle. C has routines of one call, so Cells.Alone gives
the counts: 88 m q queries in 88 m d layers for the solver, and 2 m q routines of three calls for the distinguisher. -/
def StockOne : Prop := EachForger fun ν ρ _ L q d n A _ => ∀ c,
  OnHash ρ (fun p => uncurry (toStmsis (.romWith ν) true (toKeyOnly ν L p))) A id default 1 q d (n + 3) c →
  ∀ (K : Type) [Fintype K] [Nonempty K] [Nonempty Challenge] (E : K → Equiv.Perm Seed) (N : ℕ) [NeZero N] apart, 256 ^ 512 ≤ N →
    let m := max 1 ρ.k; let C := alone ρ A c id default 1 (n + 3)
    C.Caps (fun _ => true) 1 (2 * (1 * m) * q) (2 * (1 * m) * d) (m * (n + 3)) ∧
    World.rom.stmsis65 (curry C.shadow) ≤ published E C (m * (n + 3)) N apart + oneLoss (4 * m * q + m * (n + 3) + 2)
/-- That loss in the forger's queries, at n = 2^75, for values of one block and for whole matrices. With no cap on depth the
bound ends sooner, since a generic search at 88 m q queries succeeds near q = 2^106 at one block and q = 2^99 at 87 blocks. -/
def OneSizes : Prop := let loss (m q : ℝ) := oneLoss (4 * m * q + m * (2 ^ 75 + 3) + 2)
  loss 1 (2 ^ 100) ≤ 1 / 2 ^ 53 ∧ 1 ≤ loss 1 (2 ^ 126) ∧ loss 87 (2 ^ 100) ≤ 1 / 2 ^ 47 ∧ 1 ≤ loss 87 (2 ^ 120)
end Quantum.Borrow
