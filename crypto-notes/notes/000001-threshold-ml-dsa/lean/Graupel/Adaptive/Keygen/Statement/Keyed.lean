import Graupel.Adaptive.Keygen.Statement.Wired
/-! # Rounds 23 to 32 on real messages under adaptive corruption: the streams under keys

The game of Wire, where each secret stream is the value of a random oracle on a key and the hashed input. The adversary calls this
oracle, and a fall shows the keys of the party. Each pair has two uniform keys, so that its parties may hold one key or unlike keys,
and each party has four uniform keys for its coins. For a peer that has fallen the coordinator may name any key.

*Differences.* The keys are independent and serve rounds 23 to 32 alone. In the specification they also serve rounds 1 to 22, three
of them come from hk, and a fall shows hk, the seeds of the KEM and the pieces of tosses too. RoundsKeyed joins keys to the lattice
engine, and Made makes them from a KEM. A call of the oracle names the whole history before the hash, so the reduction must see the
inputs of the hash, and calls at a bare digest are left out. That these cost little is a guess. Two histories with one digest put
the term for collisions at 1, so it has content only on the marked encoding that Keygen.Links.Statement.Tools names, which the
specified digest lacks, and for calls whose lists are cut to N entries. An input for masks, errors or an opening also names the party and the session, and that of the coin key names
the party. The errors are read under the second key at the digest, where the specification first derives a key there.

*Terms and work.* The layers of Wired set this oracle, so it must be one that a reduction may program. The term for the search of
keys is 2 ^ (-127) at 2 ^ 128 calls, it is paid once, and it passes 1 from 2 ^ 255 calls on. Each call becomes at most one look in
Wire, which no claim counts, and each new call draws 2 ^ 21 or 2 ^ 30 bytes, up to 2 ^ 158 at 2 ^ 128 calls. As scans, the tables
limit the calls to about 2 ^ 106, and toHash costs about 2 ^ 256 steps at 2 ^ 128 calls (all computed). So the terms have content only
for solvers that index their tables. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream checks price)
open Graupel.Keygen.Links (Tools Seat Order Lines Coins CoinInput Vow guesses)
variable (Λ : Tools) (T N : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## Keys and the oracle -/
/-- A name picks one of the two keys of a pair, or it is a key of the coordinator. -/
def Naming : Type := Bool ⊕ Key
instance : Inhabited Naming := ⟨.inl false⟩
abbrev tools : Tools := { Λ with KeyName := Naming, neK := inferInstance }
abbrev Keys := (Party × Party → Bool → Key) × (Party → Fin 4 → Digest)
abbrev Spot := Key × Keygen.Links.Input Digest Digest ⊕ Digest × Party × Digest × CoinInput
abbrev Spot.Ans : Spot → Type := Two (fun _ => Lines) fun _ => Coins
variable {Λ}
def pairOf {S D : Type} (x : Keygen.Links.Input S D) : Party × Party := (min x.1 x.2.1, max x.1 x.2.1)
/-- The number of the key and the input for a draw of coins. -/
def label : (tools Λ).Drawn Λ.Hist → Fin 4 × Party × Digest × CoinInput
  | .masks s i => (0, i, Λ.sid s, .masks) | .errors s i d => (1, i, Λ.sid s, .errorKey (Λ.digest d))
  | .opening s i d x => (2, i, Λ.sid s, .opening (Λ.digest d) x) | .coinKey i d x => (3, i, 0, .coinKey (Λ.digest d) x)
variable (K : Keys)
def pairSpot (z : (tools Λ).Paired Λ.Name Λ.Hist) : Key × Keygen.Links.Input Digest Digest := (z.1.1.elim (K.1 (pairOf z.2)) id, Λ.hashed z.2)
def ownSpot (d : (tools Λ).Drawn Λ.Hist) : Digest × Party × Digest × CoinInput := (K.2 (label d).2.1 (label d).1, (label d).2)
/-- An order with names in their proper form. A key of the coordinator counts only for a fallen peer, and a key of the pair counts as such. -/
def proper (C : Finset Party) (i : Party) : Order (tools Λ) → Order (tools Λ)
  | .begin s past names _ =>
    let name (j : Party) : Bool ⊕ Key := (names j).elim .inl fun k => if j ∉ C then .inl false else
      if e : ∃ b, K.1 (min i j, max i j) b = k then .inl e.choose else .inr k
    .begin s past name fun j => if (name j).isRight then 1 else 0
  | o => o
/-- The keys that party j holds or may hold. -/
def held (j : Party) : (Party → Bool → Key) × (Fin 4 → Digest) := (fun i => K.1 (min i j, max i j), K.2 j)

/-! ## The game -/
variable (Λ)
/-- The calls of Wire but for looks, a fall, and the calls of the oracle. -/
inductive Call
  | move (x : Move (scheme F T N)) | stream (z : Stream) | hash (x : Wire.Spot) | order (i : Party) (o : Order (tools Λ))
  | names (σ : Names) | fall (j : Party) | pair (k : Key) (x : Keygen.Links.Input Λ.Name Λ.Hist) | own (k : Digest) (d : (tools Λ).Drawn Λ.Hist)
abbrev Call.Ans : Call Λ T N F → Type
  | move x => x.Reply | stream z => z.Ans | hash _ => Vow | order .. => Option Keygen.Links.Message | names _ => Unit
  | fall _ => Option ((Seat (tools Λ) × State E × List (State E)) × (Party → Bool → Key) × (Fin 4 → Digest))
  | pair .. => Lines | own .. => Coins
abbrev Adversary := Prog (Call Λ T N F) (Call.Ans Λ T N F) (Forgery types)
/-- Answers by the calls of Wire, while the parties of C have fallen. The two functions answer the calls of the oracle. -/
def passing {Q : Type} {R : Q → Type} (K : Keys) (C : Finset Party)
    (wire : (x : Wire.Call (tools Λ) T N F ⊕ Names) → Prog Q R (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names x))
    (pair : Key → Keygen.Links.Input Λ.Name Λ.Hist → Prog Q R Lines) (own : Digest → (tools Λ).Drawn Λ.Hist → Prog Q R Coins) :
    (x : Call Λ T N F) → Prog Q R (x.Ans × Finset Party)
  | .move x => (·, C) <$> wire (.inl (.move x)) | .stream z => (·, C) <$> wire (.inl (.stream z)) | .hash x => (·, C) <$> wire (.inl (.hash x))
  | .order i o => (·, C) <$> wire (.inl (.order i (proper K C i o))) | .names σ => (·, C) <$> wire (.inr σ)
  | .fall j => (·.elim (none, C) fun y => (some (y, held K j), insert j C)) <$> wire (.inl (.fall j))
  | .pair k x => (·, C) <$> if x.1 = x.2.1 then pure 0 else pair k x
  | .own k d => (·, C) <$> own k d
def up {Z α : Type} {V : Z → Type} (p : Wire.Code (tools Λ) α) : Prog (Wire.Cell (tools Λ) ⊕ Z) (Two (Wire.Cell.Ans (tools Λ)) V) α :=
  p.via fun z => call (R := Two (Wire.Cell.Ans (tools Λ)) V) (.inl z)
def beside {Z : Type} {V : Z → Type} : (x : (Wire.Call (tools Λ) T N F ⊕ Names) ⊕ Z) → Wire.Stage (tools Λ) T N F →
    Prog (Wire.Cell (tools Λ) ⊕ Z) (Two (Wire.Cell.Ans (tools Λ)) V)
      (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) V x × Wire.Stage (tools Λ) T N F)
  | .inl x, s => up Λ (Wire.answer (tools Λ) T N loads F x s)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
/-- The body of Wire.forge, for an adversary that also makes the calls of a second family. -/
def played {Z : Type} {V : Z → Type} (A : Prog ((Wire.Call (tools Λ) T N F ⊕ Names) ⊕ Z)
    (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) V) (Forgery types)) :
    Prog (Wire.Cell (tools Λ) ⊕ Z) (Two (Wire.Cell.Ans (tools Λ)) V) Prop := do
  let r ← A.serve (beside Λ T N loads F)
    (false, Seat.blank, (⟨fun _ _ => Sum.inl false, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
  up Λ (((∃ i, (r.2.2.1 i).round = 32) ∧ ·) <$>
    Wire.onAsk (tools Λ) (onQuery ((model F T N).forged 4 (c.new T N F r.2.2.2.2.2) r.1 r.2.2.2.2.1)))
/-- The oracles of Game, G and the oracle on keys. -/
abbrev Cell := Ask ⊕ Wire.Spot ⊕ Spot
abbrev Cell.Ans : Cell → Type := Two Ask.Ans (Two (fun _ => Vow) Spot.Ans)
def Cell.law : (z : Cell) → PMF z.Ans := laws (laws Query.law Stream.dist) (laws (fun _ => unif _) (laws (fun _ => unif _) fun _ => unif _))
/-- The secret streams are values of the oracle on keys. -/
def under (K : Keys) : (z : Wire.Cell (tools Λ) ⊕ Spot) → Prog Cell Cell.Ans (Two (Wire.Cell.Ans (tools Λ)) Spot.Ans z)
  | .inl (.inl z) => call (Sum.inl z) | .inl (.inr (.inl x)) => call (Sum.inr (Sum.inl x))
  | .inl (.inr (.inr (.inl z))) => call (Sum.inr (Sum.inr (Sum.inl (pairSpot K z))))
  | .inl (.inr (.inr (.inr d))) => call (Sum.inr (Sum.inr (Sum.inr (ownSpot K d))))
  | .inr y => call (Sum.inr (Sum.inr y))
/-- **The chance that A forges under keys.** -/
def forge (A : Adversary Λ T N F) : ℝ := (Env.random Cell.law).Pr do
  let K ← sample (unif Keys)
  (played Λ T N loads F c (Prod.fst <$> A.serve (fun x C => passing Λ T N F K C (fun x => call (Sum.inl x))
    (fun k x => call (Sum.inr (Sum.inl (k, Λ.hashed x)))) (fun k d => call (Sum.inr (Sum.inr (k, (label d).2)))) x) ∅)).via (under Λ K)

/-! ## The reduction and the solver -/
/-- The adversary of Wire for the keys K. It answers a call at a key that a fall has shown by a look at the stream under this key, a call at
another key of a pair by a look at an open stream, and a call at another key of coins from a table of its own. -/
def looking (K : Keys) (A : Adversary Λ T N F) : Prog ((Wire.Call (tools Λ) T N F ⊕ Names) ⊕ Digest × Party × Digest × CoinInput)
    (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) fun _ => Coins) (Forgery types) :=
  Prod.fst <$> A.serve (fun x C => passing Λ T N F K C (fun x => call (Sum.inl x))
    (fun k x => let p := pairOf x
      (·.getD 0) <$> call (Sum.inl (Sum.inl (Wire.Call.look (Λ := tools Λ) (.inl
        (if e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k then (Sum.inl e.2.choose, p) else (Sum.inr k, p.2, p.1), x))))))
    (fun k d => if (label d).2.1 ∈ C ∧ (ownSpot K d).1 = k then (·.getD 0) <$> call (Sum.inl (Sum.inl (Wire.Call.look (Λ := tools Λ) (.inr d))))
      else call (Sum.inr (k, (label d).2))) x) ∅
def unkeyed (A : Adversary Λ T N F) : Wire.Adversary (tools Λ) T N F := fun _ => do
  aside (fun _ => unif Coins) (looking Λ T N F (← sample (unif Keys)) A)
variable {Λ} in
/-- The histories whose digests an input reads. The name of a session is the digest of its empty history. -/
def Reads (d : Λ.Hist) : Wire.Secret (tools Λ) → Prop
  | .inl (_, _, _, .pad _ d') | .inl (_, _, _, .tag _ d') | .inr (.coinKey _ d' _) => d = d'
  | .inl (_, _, _, .point s d') | .inl (_, _, _, .encrypt s d') | .inr (.errors s _ d') | .inr (.opening s _ d' _) => d = d' ∨ d = (s, [])
  | .inl (_, _, _, .stored s) | .inr (.masks s _) => d = (s, [])
/-- The solver against the hash. It plays the game of Wire with tables of its own, takes two histories that it met with one digest, and
walks both chains back to the last inputs at which they differ. -/
def toHash (A : Adversary Λ T N F) : Prog Empty Nothing ((Λ.Name ⊕ Digest × (Λ.Past ⊕ Keygen.Links.Part)) × (Λ.Name ⊕ Digest × (Λ.Past ⊕ Keygen.Links.Part))) := do
  let K ← sample (unif Keys)
  let (_, t) ← ((played Λ T N loads F c (looking Λ T N F K A)).via fun z => call (Sum.inr z)).serve
    (keeps (laws (Wire.Cell.law (tools Λ)) fun _ => unif Coins)) fun _ => none
  let Met (d : Λ.Hist) := ∃ z, t (.inl (.inr (.inr z))) ≠ none ∧ Reads d z
  pure (if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 then
    Channels.parting Λ.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default))

/-! ## The claims -/
def isOracle : Call Λ T N F → Bool | .move x => x.isOracle | .stream _ => true | _ => false
def isHash : Call Λ T N F → Bool | .hash _ => true | _ => false
def isKeyed : Call Λ T N F → Bool | .pair .. | .own .. => true | _ => false
def isMessage : Call Λ T N F → Bool | .move x => !x.isOracle | .order .. | .names _ | .fall _ => true | _ => false
/-- At most qH calls of oracles and streams, q calls of G, qF calls of the oracle on keys and M other moves. -/
def Counted (A : Adversary Λ T N F) (qH q qF M : ℕ) : Prop := Law.Calls (isOracle Λ T N F) A qH ∧ Law.Calls (isHash Λ T N F) A q ∧
  Law.Calls (isKeyed Λ T N F) A qF ∧ Law.Calls (isMessage Λ T N F) A M
/-- Guessed keys, two keys of a pair that meet, and a collision of the hash. -/
def keyTerms (A : Adversary Λ T N F) (qF : ℕ) : ℝ := (2 * qF + 2 ^ 14) / 2 ^ 256 +
  Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (Λ.hash y)) (toHash Λ T N loads F c A)
def Always (p : ∀ Λ T N (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count), Adversary Λ T N F → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Λ T N loads E F c A qH q qF M, Counted Λ T N F A qH q qF M → p Λ T N loads E F c A qH q qF M
/-- **Under keys**, with no factor for the number of parties. -/
def Hides : Prop := Always fun Λ T N loads _ F c A _ _ qF _ =>
  forge Λ T N loads F c A ≤ Wire.forge (tools Λ) T N loads F c (unkeyed Λ T N F A) + keyTerms Λ T N loads F c A qF
/-- The adversary of Wire keeps the counts. -/
def Costs : Prop := Always fun Λ T N _ _ F _ A qH q _ M => Wire.Counted (tools Λ) T N F (unkeyed Λ T N F A) qH q M
/-- **Down to the problems of the signing claim.** -/
def Unforgeable : Prop := Always fun Λ T N loads E F c A qH q qF M => ∀ ε, 2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → forge Λ T N loads F c A ≤ keyTerms Λ T N loads F c A qF + ∑ h : Party with h.val < T,
    (guesses q M + checks (qH + 6 * M) + price (After.limit F T N (Solo.forger T N F c h
      (Wire.wired (tools Λ) T N h loads F c true (unkeyed Λ T N F A))) After.drawn After.Ideal.table c.late ε (qH + 6 * M) (M + 1)))
/-- The bound with x in place of the generator's term and y in place of the chance of the key-only forger. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  Always fun Λ T N loads E F c A qH q qF M => ∀ ε, 2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge Λ T N loads F c A ≤ keyTerms Λ T N loads F c A qF + ∑ h : Party with h.val < T,
    let B := Solo.forger T N F c h (Wire.wired (tools Λ) T N h loads F c true (unkeyed Λ T N F A))
    let S := After.central F T N B; let n := calls (qH + 6 * M) (M + 1)
    guesses q M + checks (qH + 6 * M) + price (bound n ε (After.advCollision F T N B + n / 2 ^ 256)
      (After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S)
      ((if c.late then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N c.late).run B)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.Keyed
