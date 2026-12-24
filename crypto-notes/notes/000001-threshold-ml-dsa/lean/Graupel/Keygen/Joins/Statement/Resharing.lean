import Graupel.Keygen.Joins.Statement.Signing
import Graupel.Reshare.Strong.Statement.Generated
/-! # Graupel with no dealer, across resharing, with second ML-KEM keys

These claims follow Theorem 3 (a) of proofs/graupel-keygen.md and forms (i) and (ii) of Theorem 2 in proofs/graupel-strong.md, for one line
of committees, in a coarser form and for a variant of the protocol. Each place of committee 0 has a second ML-KEM key for resharing, where
the specification has one key for the place. So a capsule of key generation that is replayed in a move lies outside the game. Moving has one key
for each honest place.

Committee 0 runs key generation, and the key then moves along the line as in Graupel.Statement.Resharing.Game. The first handle is the
digest of the history of key generation. The game forms the name of the first sharing again as the hash of the group key with this handle,
which is the stored name in the specified case, where J.group is this hash. A machine of committee 0 takes steps once it has stored, and the
other machines take the table at the first store. A release is read under the key that the first shares of the T least honest parties give.

The reduction leads to the game of Graupel.Statement.IdealKeygen.Resharing.Game under a hash that puts the seed of spread into a group key
before it hashes it. The bounds read the terms for the hash and the PRF on F itself. That game aborts if a new party stores under the first
handle. Here this is a collision between the hash of key generation and the hash of resharing, which the term clash prices. It has content
if the two are one hash under two labels. Its solver runs the reduction of Engine and draws from the sampler that this names.

The links of resharing are real. Their terms and clash are paid for each of the Q sessions, and the terms of the links stand inside the
price, where proofs/graupel-keygen.md pays once and outside. The sum over single capsules has the fixed cap of 2 ^ 32 terms for each honest place of the line, used or
not. At Q = 1, IND-CCA at 2 ^ (-128) gives 2 ^ (-87.6) for 256 honest places, 2 ^ (-81.0) for 1,000 committees of 25, 2 ^ (-78.6) for 1,024 of 128 and
2 ^ (-66.6) for 2 ^ 22 of 128, with failure and spread at 0, where that file has 2 ^ (-90) at 2 ^ 38 capsules (computed). With all advantages and the rates of failure and spread at
0, the figures are those of Signing. The notions, caps and terms are those of IdealKeygen.Resharing.Costs and
Graupel.Reshare.Strong.Statement.Generated, and the premises and limits are those of Staged and Signing. The line is fixed before the
game, the game draws the ML-KEM keys of corrupt machines, and no party erases a share. A refused command to reshare toward a committee that is not sound can
end the protection of the key. Not covered: the one-more form, the response on request, ideal links, the count in the clear, part (b) of the theorem and
quantum calls. -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Whole (View honest)
open Graupel.Keygen.Links (Tools)
open AfterKeygen (Rings machines title entries)
open Strong (Win pointGoal Generated.course Generated.onReal)
open IdealKeygen (Blind Correct)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (Λ : Tools) (c : Count) {α : Type}
  (win : Win E L kem α) (out : α → α)

/-! ## The later game -/
/-- A key store that holds no key of a share. -/
def bare (g : Ring kem) : Ring kem := { g with held := fun _ => g.hk }
variable (L kem) in
/-- The ML-KEM keys and the secret hk of each machine. -/
def keys : PMF (Rings L kem) := do
  let k ← each (L.last + 1) fun _ => each 128 fun _ => kem.keygen; let hk ← unif (Seat L → Key)
  pure (fun s => (k s.1 s.2).1, fun s => ⟨(k s.1 s.2).2, hk s, fun _ => hk s, fun _ _ => none, fun _ _ => 0⟩)
/-- The input of the handle under which a new party stores its share in round 7. -/
def handled (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List (Digest × ByParty Values)
  | .step i run (.inr (.inr (.lists l))), some (.inr (.stored _), _) =>
    match (core i).runs run with | .listed _ _ view .. => [(view, l)] | _ => []
  | _, _ => []
/-- The keys, the parties that have stored, the record of shares, whether two stored tables differ, the game of the scheme, the record of
last messages and the inputs of new handles, which no goal reads. -/
structure Board where
  (rings : Rings L kem) (stored : Finset Party) (formed : Formed) (split : Prop) (g : Config (scheme F))
  (record : List (Release.Entry L)) (made : List (Digest × ByParty Values))
def Board.first (k : Rings L kem) : Board F := let t := View.start.table
  ⟨k, ∅, fun _ => none, False, ⟨⟨(t, k.1), C.toList.map .corrupt⟩, fun s => (machines F k.1 t 0 0 s, k.2 s, k.1), ()⟩, [], []⟩
/-- The machine takes steps. -/
def Runs (stored : Finset Party) (m : Seat L) : Prop := stored.Nonempty ∧ (m.1 = 0 → m.2 ∈ stored)
/-- A step, a call of the oracle for weights, and the request for all encapsulation keys and the stores of corrupt machines. The
adversary also wins if two parties store different tables. -/
def moving : Later Oracles Oracles.Ans Λ.Hist α where
  S := Board F
  Q := (Seat L × ℕ × (Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT)) ⊕ (Digest × ByParty Digest) ⊕ Unit
  R := Two (fun _ => Option ((Output ⊕ Reply kem.CT) × List (Note (types L kem.EK))))
    (Two (fun z => Oracles.Ans (.inr z)) fun _ => Issued L kem)
  isOracle | .inr (.inl _) => true | _ => false
  init := Board.first F C (keys L kem).support_nonempty.some -- later draws the first state, so no game reads this value
  answer
    | .inl (m, run, x), b => if Runs b.stored m then let core (s : Seat L) := (b.g.state s).1
        (fun r => (r.1, { b with
          g := r.2, made := handled F core (.step m run x) r.1 ++ b.made
          record := entries F (c.test (L.t 0) (L.n 0) (bad C 0) b.formed) (carrying 0) core (.step m run x) r.1 ++ b.record })) <$>
          (model F).answer (.step m run x) b.g
      else pure (none, b)
    | .inr (.inl z), b => (·, b) <$> call (Sum.inr z)
    | .inr (.inr _), b => pure (issued C b.rings, b)
  store y b := let p := y.secrets; let t := p.table; let k := b.rings
    { b with
      stored := insert p.id b.stored, formed := y.formed, split := b.split ∨ b.stored.Nonempty ∧ t ≠ b.g.log.pub.1
      g := ⟨{ b.g.log with pub := (t, k.1) }, fun s => if s = (0, p.id) then
          (machines F k.1 t (F.hash (title (some (Λ.digest y.origin)) t)) (fun _ => p.share) s, { k.2 s with held := p.keys }, k.1)
        else if b.stored = ∅ then (machines F k.1 t 0 0 s, k.2 s, k.1) else b.g.state s, ()⟩ }
  last a b := (b.split ∨ ·) <$> win F b.record (out a) b.g.log
/-- **Signing and resharing as a later game.** -/
def later : After Λ.Hist α :=
  ((moving F C Λ c win out).drawn ((keys L kem).map (Board.first F C))).over (.beside fun z => Oracles.dist (.inr z))
/-- The goal of plain forgery. -/
def plainGoal : Win E L kem (Forgery (types L kem.EK)) := fun F l f w => do
  pure ((← (model F).valid w 4 f) ∧ Release.Unsigned F l w f)

/-! ## The reduction -/
/-- F, where a group key is hashed with the seed of spread. -/
def respread : Hashed E L → Hashed E L | .inr (.group p T N h) => .inr (.group { p with seed := spread p.ρ p.seed } T N h) | x => x
def rehashed : Prims E L kem.CT := ⟨F.hash ∘ respread, F.prf⟩
abbrev Moves := Prog (AfterKeygen.Call (rehashed F)) (AfterKeygen.Reply (rehashed F))
def tell (x : AfterKeygen.Call (rehashed F)) : Moves F (AfterKeygen.Reply (rehashed F) x) := call x
/-- The answers, for the shown seed s, the seed u of the table and the keys k to show. -/
def relay (s u : Key) (k : Issued L kem) : (x : Ideal.Call (later F C Λ c win out)) → Turns.Keys.Stage × Finset Party →
    Moves F (x.Ans × Turns.Keys.Stage × Finset Party)
  | .oracle z, v => (·, v) <$> (turn s u z).via fun z => tell F (.inl (.inl (.oracle (.inl z))))
  | .later (.inr (.inl z)), v => (·, v) <$> tell F (.inl (.inl (.oracle (.inr z))))
  | .later (.inr (.inr _)), v => pure (k, v)
  | .later (.inl (m, run, x)), v => (·, v) <$> if Runs v.2 m then tell F (.inl (.inl (.step m run x))) else pure none
  | .choose h, v => (fun r => (r, if r.isSome then (.changing, v.2) else v)) <$> tell F (.inr h)
  | .name d, (.changing, l) => (fun _ => ((), .signing, l)) <$> tell F (.inl (.inr { d.change with handle := Λ.digest d.origin }))
  | .store i, (.signing, l) => pure ((), .signing, if i ∈ honest (L.n 0) (bad C 0) then insert i l else l)
  | .name _, v | .store _, v => pure ((), v)
variable {F C Λ c win out} (B : Ideal.Adversary (later F C Λ c win out))
/-- The adversary in the game after the ideal key generation. -/
def staged : Given (rehashed F) → Moves F α := fun y => let t := y.1.1; let s := spread t.ρ t.seed
  (fun r => out r.1) <$> (B (IdealKeygen.seeded s t)).serve
    (relay F C Λ c win out s t.seed (y.1.2, fun m => (y.2 m).map fun z => bare z.2.1)) (.choosing, ∅)
/-- The chance that a solver finds a collision of the two hashes. It plays the ideal key generation, and it looks for a new handle that is
the first one. -/
def clash : ℝ := Common.collision (.random Oracle.dist)
  (fun y => pure (Sum.elim Λ.hash (fun x : Digest × ByParty Values => F.hash (.inr (.handle x.1 x.2))) y)) <|
  (fun r => match r.2.1, r.2.2.1 with
    | .storing _ d _, .inr b => (.inl (Channels.lastInput Λ.hash d.origin.1 d.origin.2),
        .inr ((b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).getD (0, fun _ => none)))
    | _, _ => (.inr (0, fun _ => none), .inr (0, fun _ => none))) <$> Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B

/-! ## The claims -/
abbrev Always (p : ∀ (_ : Count) (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT) (_ : Finset (Seat L)), Prop) : Prop :=
  ∀ c E L kem F C, Blind E → c.Fits (L.t 0) (L.n 0) (bad C 0) → p c E L kem F C
variable (F C c win out) in
/-- The step to that game, and the counts of the reduction. -/
def Steps : Prop := ∀ Λ (B : Ideal.Adversary (later F C Λ c win out)),
  Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤ clash B + (Generated.course (rehashed F) C c.ideal.test).success win (staged B) ∧
    ∀ qH M, Ideal.Counted B qH M → ∀ y, Law.Calls (AfterKeygen.isOracle _) (staged B y) qH ∧ Law.Calls (!AfterKeygen.isOracle _ ·) (staged B y) M
/-- **The step, for plain forgery and for lists by points.** -/
def Staged : Prop := Always fun c _ _ _ F C => Steps F C c plainGoal id ∧ ∀ n, Steps F C c pointGoal (Keygen.Joins.first n)
variable (F C c win out) in
/-- After all rounds of key generation on real messages, the chance of a win lies under the terms of key generation around clash and b. -/
def Secure (b : (Given (rehashed F) → Moves F α) → ℕ → ℕ → ℝ) : Prop :=
  ∀ R (J : Graupel.Keygen.Links.Joint (Graupel.Keygen.Program.setup (L.t 0) (L.n 0) (bad C 0) R)) loads,
  Graupel.Keygen.Links.Joins.Own.Within J loads (F := later F C J.late c win out) fun B qH M => clash B + b (staged B) qH M
variable (F) in
/-- The terms on the hash and the PRF of F, for the search p and the solvers q, with the term k on ML-KEM. -/
def links (k : ℝ) (p : Closed (Option (Hashed E L × Hashed E L))) (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) : ℝ :=
  collision F (Option.map (Prod.map respread respread) <$> p) + k + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (q level)
variable (C) in
/-- The term on ML-KEM: the game on many keys and capsules, or the sum over single capsules at the cap most C. -/
def kemTerms : Set (((Seat L → kem.EK) → Prog (KemCall L kem.CT) KemCall.Ans Bool) → ℝ) :=
  {fun B => max 0 ((kems L kem true).chance B - (kems L kem false).chance B)} ∪
    Set.range fun (ρ : Rates kem) B => rungs B (most C) (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ
/-- **Unforgeability across resharing, plain and by points**, for each choice of the terms on the generator, the key and ML-KEM. -/
def Unforgeable : Prop := Always fun c E _ _ F C => ∀ x ∈ generatorTerms, ∀ y ∈ Turns.Keys.classicalTerms, ∀ z ∈ kemTerms C, ∀ ε : ℝ,
  0 ≤ ε → Correct E ε → Fits C → let F' := rehashed F
  Secure F C c plainGoal id (fun A qH M => bound (calls qH M) ε
    (links F (z (AfterKeygen.kemCaller F' C A)) ((AfterKeygen.toCollision F' C).run A ()) fun level =>
      (toPrf F' C level).run (AfterKeygen.caller F' C A) ())
    (AfterKeygen.Solver.staying F' C A + x ((AfterKeygen.Solver.generator F' C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F' C).run A))) ∧
  ∀ n, Secure F C c pointGoal (Keygen.Joins.first n) fun A qH M => let S := Generated.onReal F' C n
    S.terms A x y (links F (z ((S.capsules C).run A)) (S.collision.run A ()) fun level => (S.prf C level).run A ())
      (bound (calls (qH + 11 * n) M) ε)
/-- **The step from the other hash to F**, which these bounds use. The game on the PRF is that of F. Each of the two searches finds a collision under
the other hash with at most the chance that its output, rewritten by respread, is a collision of F. -/
def Hashes : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)), let F' := rehashed F
  let Kept p := collision F' p ≤ collision F (Option.map (Prod.map respread respread) <$> p)
  prfs F' = prfs F ∧ (∀ A, Kept ((AfterKeygen.toCollision F' C).run A ())) ∧ ∀ n A, Kept ((Generated.onReal F' C n).collision.run A ())
end Graupel.Reshare.Joins
