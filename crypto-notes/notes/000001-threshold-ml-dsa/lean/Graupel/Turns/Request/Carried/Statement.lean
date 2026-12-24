import Graupel.KeySeed.StatementQuantum
import Graupel.Turns.Request.Refused.Statement
import Graupel.Turns.Request.Statement.Seeded
/-! # Graupel on request: standard problems, costs, the two later goals on the new log, and seeds

FromStandard puts standard problems in the place of two terms, at the first online round and at the locks, in the plain,
one-more and strong forms. The choices and their limits are those of Graupel/Statement/Corollaries and StrongCorollaries.
A command to reshare, which the parties refuse, can make the key count as lost. So each bound also stands in the strict
form of Request/Refused, where such a command counts for nothing, read behind the sieve and with the limits named there.
Meets gives the relay the premises on calls and messages under which Graupel's claims on costs and on named solvers are
stated, at each count. So these claims hold for the relay as they stand, and Proof applies 14 theorems, four of them in
both halves. WrittenOut reads the one-more and strong goals on the log of the form on request. QuantumSeeded joins the
dealer on seeds to the quantum bounds at a pass, with the root form, the figures and the limits of
KeySeed/StatementQuantum. It has the loss at a refused command, and no claim gives it in the strict form. The model, the
premises and the other limits are those of Request/Statement/Claim, Release and Seeded. -/
noncomputable section
namespace Graupel.OnRequest.Carried
open Classical Finset Function Common Common.Threshold

/-! ## Standard problems -/
section
variable (strict : Bool) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
/-- The relay of A, and in the strict form that of A behind the sieve. -/
def carried (A : Player F T N α) := relay F T N (bif strict then Refused.behind F T N C A else A)
/-- The same for the shadow of a quantum adversary. -/
def quantumCarried (B : QuantumPlayer F T N α) :=
  (quantumRelay F T N (bif strict then Refused.quantumBehind F T N C B else B)).shadow
/-- The chances at the three goals. -/
def plain (moment : Moment) (A : Player F T N _) := bif strict then Refused.forge F T N C moment A else forge F T N moment C A
def more (A : Player F T N _) := bif strict then Refused.forgeMore F T N C A else forgeMore F T N C A
def strong (A : Player F T N _) := bif strict then Refused.forgeStrong F T N C A else forgeStrong F T N C A
end
section
variable (strict : Bool) (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The classical bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def With : Prop :=
  (∀ moment, ForClassical _ fun F T N C ε A qH M => let A' := carried strict F T N C A
    plain strict F T N C moment A ≤ bound (calls qH M) ε (advPrf F T N C A' moment + advCollision F T N C A')
      (staying F T N C A' moment + x ((telling F T N C moment).run A' ())) (factor moment * y ((forging F T N C moment).run A'))) ∧
  (ForClassical _ fun F T N C ε A qH M => ∀ n, (∀ z, Leaves (·.2.2.length ≤ n) (A z)) →
    let A₀ := carried strict F T N C A; let A' := OneMore.packed F T N n A₀
    more strict F T N C A ≤ OneMore.advMsis F T N C n A₀ + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
      (OneMore.advPrf F T N C A' + advCollision F T N C A')
      (OneMore.advOpening F T N C A' + OneMore.advCircular F T N C A' + x ((OneMore.Solver.generator F T N C n).run A₀ ()) +
        OneMore.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((OneMore.Solver.forger F T N C n).run A₀))) ∧
  ForClassical _ fun F T N C ε A qH M => let A₀ := carried strict F T N C A; let A' := Marked.first F T N A₀; let n := calls (qH + 2 ^ 66) M
    strong strict F T N C A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + n ^ 2 / 2 ^ 387 + bound n ε
      (Marked.advPrf F T N C A' + advCollision F T N C A')
      (Marked.advOpening F T N C A' + Marked.advCircular F T N C A' + x ((Marked.Solver.generator F T N C).run A₀ ()) +
        Marked.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Marked.Solver.forger F T N C).run A₀))
/-- The same for the quantum bounds. -/
def QuantumWith : Prop :=
  (∀ moment, ForQuantum _ fun F T N C ε B q d h M => let A' := quantumCarried strict F T N C B
    plain strict F T N C moment B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A' moment + advCollision F T N C A')
      (staying F T N C A' moment + x ((telling F T N C moment).run A' ())) (factor moment * y ((forging F T N C moment).run A'))) ∧
  (ForQuantum _ fun F T N C ε B q d h M => ∀ n, (∀ z, Leaves (·.2.2.length ≤ n) (B.shadow z)) →
    let A₀ := quantumCarried strict F T N C B; let A' := OneMore.packed F T N n A₀
    more strict F T N C B.shadow ≤ OneMore.advMsis F T N C n A₀ + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
      (OneMore.advPrf F T N C A' + advCollision F T N C A')
      (OneMore.advOpening F T N C A' + OneMore.advCircular F T N C A' + x ((OneMore.Solver.generator F T N C n).run A₀ ()) +
        OneMore.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((OneMore.Solver.forger F T N C n).run A₀))) ∧
  ForQuantum _ fun F T N C ε B q d h M => let A₀ := quantumCarried strict F T N C B; let A' := Marked.first F T N A₀
    let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
    strong strict F T N C B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + D * n / 2 ^ 379 + quantumBound D ε
      (Marked.advPrf F T N C A' + advCollision F T N C A')
      (Marked.advOpening F T N C A' + Marked.advCircular F T N C A' + x ((Marked.Solver.generator F T N C).run A₀ ()) +
        Marked.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Marked.Solver.forger F T N C).run A₀))
end
/-- Both forms, each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ strict, ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, With strict x y ∧ QuantumWith strict x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → With strict x (advStock passes pre S)

/-! ## Costs and named solvers -/
/-- The relay keeps the bounds qH and M of a classical adversary, and the caps q, d, h and the bound M of a quantum one. -/
def Meets : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (α : Type) (M : ℕ),
  (∀ (A : Player F T N α) qH, Bounded F T N A qH M →
    ∀ z, Law.Calls Move.isOracle (relay F T N A z) qH ∧ Law.Calls (!Move.isOracle ·) (relay F T N A z) M) ∧
  ∀ (B : QuantumPlayer F T N α) q d h, B.Caps Move.isOracle 1 q d h → (∀ z, Law.Calls (rule F T N).isMessage (B.shadow z) M) →
    (quantumRelay F T N B).Caps Move.isOracle 1 q d h ∧ ∀ z, Law.Calls (!Move.isOracle ·) ((quantumRelay F T N B).shadow z) M

/-! ## The one-more and strong goals on the new log -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (w : Log (scheme F T N))
/-- The number of attempts on the message whose locks all honest signers of a request have sent on the same inputs. -/
def locked (h : Threshold.Holding types) (msg : Bytes) : ℕ :=
  Set.ncard {x : Digest × Attempt | ∃ y r I, r.share = h ∧ r.msg = msg ∧ r.aux = .inr (x.1, I) ∧ (y.2.2 x.2).isSome ∧
    (model F T N).Enough w h (Locked F T N w y · r) ∧ ∀ c ∈ r.signers, (model F T N).Honest w h c → Locked F T N w y c r}
/-- The request on which party c started the run, with its batch. -/
def requestOf (c : Party) (run : ℕ) : Option (Request types × Digest) := w.events.findSome? fun
  | .step c' run' (.inl (.sign r)) .. => if c' = c ∧ run' = run then r.aux.getRight?.map fun b => (r, b.1) else none
  | _ => none
/-- The bodies that party c accepted for the batch rid. Requests for a share and orders are passed over. -/
def bodiesOf (c : Party) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step _ _ (.inr (.inr _)) .. => none
    | .step c' run _ (.same (.commitments rid' _)) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.inl (.bodies x))) (.same .done) _ => if c' = c ∧ run' = run then some x else none
      | _ => none
/-- All honest signers of the request r have sent their locks for attempt a, on the openers o. -/
def LockedOn (r : Request types) (o : Attempt → ByParty Opener) (a : Attempt) : Prop := ∃ view v', (v' a).isSome ∧
  (model F T N).Enough w r.share (Locked F T N w (view, o, v') · r) ∧
  ∀ c ∈ r.signers, (model F T N).Honest w r.share c → Locked F T N w (view, o, v') c r
/-- The commitment hashes that such attempts on the message picked. -/
def marks (h : Threshold.Holding types) (msg : Bytes) : Code E (List Bytes) := do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.inl (.openers o))) (.same (.valueShares _)) _ => (requestOf F T N w c run).elim (pure []) fun (r, rid) =>
        (bodiesOf F T N w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap fun a => (p a).map fun y => List.ofFn y.1) <$>
          each 56 fun a => if r.share = h ∧ r.msg = msg ∧ LockedOn F T N w r o a then pickOf w.pub.A μ r.signers rid x o a
            else pure none
    | _ => pure []
/-- A valid signature whose commitment hash is not among the marks. -/
def unmarked : Goal (scheme F T N) (Forgery types) := fun f g => do
  let ok ← (model F T N).valid g.log 4 f
  let m ← (marks F T N g.log f.origin f.msg).via (primitives F fun _ => 0)
  pure (ok ∧ f.sig.ct ∉ m)
/-- Two different valid signatures with one commitment hash. -/
def twice : Goal (scheme F T N) (Forgery types × Sig) := fun (f, s) g => do
  let ok ← (model F T N).valid g.log 4 f
  let ok' ← (scheme F T N).verify g.log.pub f.origin.key f.msg s
  pure (ok ∧ ok' ∧ s.ct = f.sig.ct ∧ s ≠ f.sig)
/-- The counts through Graupel's log agree with these counts on the new log. -/
def WrittenOut : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ A, forgeMore F T N C A = (model F T N).adv (.random Oracle.dist) C ((model F T N).oneMore (locked F T N)) A) ∧
  ∀ A, forgeStrong F T N C A = (model F T N).adv (.random Oracle.dist) C
    (fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))) A

/-! ## A dealer on seeds, against calls in superposition -/
open KeySeed (Expand unseeded raised)
/-- A quantum forger on request that also calls the two oracles of the expansion. -/
abbrev QuantumSearcher := Quantum.Attacker (Table × (Party → Option (State E × Store))) (Move (scheme F T N) ⊕ Expand)
  (Two Move.Reply Expand.Ans) (Forgery types)
/-- The relay, which passes the calls of the expansion on. -/
def seededRelay : Quantum.Code (Table × (Party → Option (State E × Store))) (Two (Move.Reply (S := scheme F T N)) Expand.Ans)
    (Forgery types) (Given E) (Two (Move.Reply (S := Graupel.scheme F T N)) Expand.Ans) (Forgery types) :=
  let c := (rule F T N).relay (α := Forgery types)
  ⟨c.σ, fun y => (c.first y).via fun z => call (Sum.inl z),
    fun | .inl x, k => (c.host x k).via fun z => call (Sum.inl z) | .inr z, k => (·, k) <$> call (Sum.inr z), fun a _ => pure a⟩
/-- The bounds with seeds of KeySeed.QuantumUnforgeable hold at a pass, on ciphertexts and at 2 ε in the clear. Their terms are read at
the quantum program B' that runs B under the relay. B' keeps the caps and the bound on messages, which are the premises of
KeySeed.Lifted. -/
def QuantumSeeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumSearcher F T N) (q d h M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
  (∀ z, Law.Calls (Sum.elim (rule F T N).isMessage fun _ => false) (B.shadow z) M) →
  let B' : KeySeed.QuantumSearcher F T N := B.inside (seededRelay F T N); let A := unseeded B'.shadow
  let Holds (m c : ℝ) : Prop :=
    let limit (ε : ℝ) := quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A + advCollision F T N C A) m
      (2 ^ (1.21 : ℝ) * c)
    (keyed F T N C).seeded D B.shadow ≤ raised q d h D (limit ε) ∧
    (keyedClear F T N C).seeded D B.shadow ≤ raised q d h D (limit (2 * ε))
  B'.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h ∧
  (∀ z, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B'.shadow z) M) ∧
  Holds (Release.machinery F T N C A) (Release.advForgery F T N C A) ∧
  ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, Holds (Release.advOpening F T N C A + Release.advCircular F T N C A +
    x ((Release.Solver.generator F T N C).run A ()) + Release.advLock F T N C A) (y ((Release.Solver.forger F T N C).run A))
end Graupel.OnRequest.Carried
