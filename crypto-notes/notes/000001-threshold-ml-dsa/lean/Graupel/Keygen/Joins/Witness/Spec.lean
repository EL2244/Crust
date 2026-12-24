import Graupel.Keygen.Joins.Statement.Staged
import Graupel.Keygen.Joins.Statement.Stores
import Graupel.Keygen.Links.Witness.Spec
import Graupel.Keygen.Joins.Witness.Sure
/-! # The games with a later game can end well and can be won, and the new parts do work

The coordinators are those of Graupel.Keygen.Whole.Witness.Spec and Links.Witness.Spec, and so is the rate, which is 1/11 or more. No
test on loading is run. Over ideal channels the corrupt parties add zeros, and on real messages all parties are honest and the streams
come from a random function. The claims show what a store hands on and that a win can follow. None shows that a stored key signs or
that an attempt is released after key generation. Three controls cut a test of the parties, and none ends in a forgery. They play one
session over the ideal engine, so Stores.Agree and Stores.Fit have no control in their own game. -/
noncomputable section
open Classical Finset Function Common
variable (T N : ℕ) (C : Finset Graupel.Party) {D α : Type}
namespace Graupel.Keygen.Joins.Control
open Whole

/-! ## Tests for the claims -/
/-- Each honest party has stored. Each store holds the true t, the record has the party's own share and all honest shares, and these give
the opening key if there are T honest parties. -/
def Handed (κ : Made) (l : List (Stored D)) : Prop := (∀ i ∈ honest N C, ∃ y ∈ l, y.secrets.id = i) ∧ ∀ y ∈ l,
  y.secrets.table.t = image y.secrets.table.A κ.s ∧ y.formed y.secrets.id = some y.secrets.share ∧ (∀ j ∈ honest N C, (y.formed j).isSome) ∧
    (T ≤ #(honest N C) → y.formed.key T N C = some (ringElement κ.ok))
/-- The program makes at most k calls of oracles and m other moves. -/
def Few {F : After D α} (p : Table → Closer F) (k m : ℕ) : Prop := let o : F.Q ⊕ Oracle → Bool := Sum.elim F.isOracle fun _ => true
  ∀ t, Law.Calls o (p t) k ∧ Law.Calls (!o ·) (p t) m
end Graupel.Keygen.Joins.Control

/-! ## Over ideal channels -/
namespace Graupel.Keygen.Whole.Joins.Control
open _root_.Graupel.Keygen.Joins Keygen.Joins.Control
open Whole.Control (rate Tests cut honestly falseList)
variable (F : After D α) (d : D)
abbrev Player := Prog (Call F ⊕ Names) (Tamper.Named (Call.Ans F) Names)
def asks {β : Type} (p : Code β) : Player F β := p.via fun z => call (Sum.inl (Sum.inr (Sum.inl z)))
/-- Gives each party its reply to round ι with the origin d, and takes the view that the reply to party 0 gives. -/
def deliver (ι : ℕ) (v : View) (r : Party → Reply) : Player F (View × (Party → Message)) := do
  let m ← each 128 fun i => call (Sum.inl (Sum.inr (Sum.inr (i, r i, d))))
  pure (← asks F ((v.take ι (r 0)).getD (pure v)), fun i => (m i).getD ⟨0, 0, 0, 0, 0⟩)
/-- Key generation, where edit may change each reply. The result is the last view. -/
def relay (edit : ℕ → View → Reply → Party → Reply) : Player F View := do
  let go (ι : ℕ) (v : View) (r : Reply) := deliver F d ι v (edit ι v r); let total := Whole.Control.total C
  let _ ← call (Sum.inr 0)
  let y ← go 22 .start .begin
  let y₄ ← go 23 y.1 (.opened (total 23 y).1 (total 23 y).2.1 0)
  let y ← go 24 y₄.1 (.sums (∑ i, (y₄.2 i).rows.1) (∑ i, (y₄.2 i).rows.2) 0)
  let y ← go 25 y.1 (.coin (total 25 y).2.1)
  let y ← go 26 y.1 (.lengths (∑ i, (y.2 i).shown) (fun r => (total 26 y).2.2.1 (.second r)) fun r => (total 26 y).2.2.1 (.third r))
  let y ← go 27 y.1 (.coin (total 27 y).2.1)
  let y ← go 28 y.1 (.digits fun d => (total 28 y).2.2.1 (.digit d))
  let y ← go 29 y.1 (.lists (total 29 y).2.1 fun j => if j ∈ C then y.1.list (∑ i, (y₄.2 i).points j) else (y.2 j).list)
  let y ← go 30 y.1 (.commits 0)
  Prod.fst <$> go 31 y.1 (.store 0 0)
def asMoves : (x : F.Q ⊕ Oracle) → Player F (Two F.R Oracle.Ans x)
  | .inl x => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inl (Sum.inr (Sum.inl (Sum.inl z))))
/-- An honest run, and then the program p. -/
def winning (p : Table → Closer F) : Unit → Player F α := fun _ => do (p (← relay C F d honestly).table).via (asMoves F)
/-- The game with the tests as a parameter and with a table that always loads. -/
def under (tests : Tests) : Host α := let H := host T N C (fun _ => True) F
  { H with answer := fun
    | .inr (.inr (i, r, d)), (s, u) => if i ∉ honest N C then pure (none, s, u) else
        (fun y => (y.1.bind Sum.getLeft?, y.2, noted T N C F i (s.round i) d y u)) <$> Whole.Control.step T N C tests s i r
    | x, u => H.answer x u }
def Each (p : ∀ (_ _ : ℕ) (_ : Finset Party) (D : Type), D → Prop) : Prop :=
  ∀ T N C D d, T ≤ N → N ≤ 128 → #C < T → (∀ c ∈ C, c.val < N) → p T N C D d
/-- With the parties' own tests, this is the game of the claims. -/
def Same : Prop := ∀ T N C (D α : Type) (F : After D α),
  under T N C F (fun s i v v' n => s.Passes T N C (fun _ => True) i v v' n) = host T N C (fun _ => True) F
/-- **An honest run hands on true values**, with 1,281 messages and six calls. -/
def Hands : Prop := Each fun T N C D d => let F := ledger (D := D) fun _ => True
  let A (_ : Unit) := (fun _ => ()) <$> relay C F d honestly
  Whole.Joins.Counted T N C (fun _ => True) F A 6 1281 ∧
    rate T N C (·.bit = 1) ≤ (host T N C (fun _ => True) F).trial N C A fun κ s => Handed T N C κ s.2.2.2
/-- **A program that wins surely after the stores wins after such a run.** -/
def Won : Prop := Each fun T N C D d => ∀ (α : Type) (F : After D α) p k m, Sure F p → Few p k m →
  Whole.Joins.Counted T N C (fun _ => True) F (winning C F d p) (6 + k) (1281 + m) ∧
    rate T N C (·.bit = 1) ≤ Whole.Joins.forge T N C (fun _ => True) F (winning C F d p)
/-- **Without the test that a party's own list stands at its place, the record gives a false key.** -/
def NoOwnList : Prop := Each fun T N C D d => T ≤ #(honest N C) → ∀ j ∈ least T N C, ∀ x : Point, x.1 ≠ 0 →
  let F := ledger (D := D) fun _ => True
  rate T N C (·.bit = 1) ≤ (under T N C F (cut T N C 29 fun _ _ _ v' => v'.K5 T N)).trial N C
    (fun _ => (fun _ => ()) <$> relay C F d (falseList j x))
    fun κ s => s.2.2.2 ≠ [] ∧ ∀ y ∈ show List _ from s.2.2.2, ∃ k ∈ y.formed.key T N C, k ≠ ringElement κ.ok
/-- **With more than T honest parties, the stored shares then lie on no one sharing**, which Stores.Fit forbids. -/
def NoSharing : Prop := Each fun T N C D d => T < #(honest N C) → ∀ j ∈ honest N C, ∀ x : Point, x.1 ≠ 0 →
  let F := ledger (D := D) (Apart T)
  rate T N C (·.bit = 1) ≤ (under T N C F (cut T N C 29 fun _ _ _ v' => v'.K5 T N)).trial N C
    (fun _ => (fun _ => ()) <$> relay C F d (falseList j x)) fun _ s => Apart T s.2.2.2
end Graupel.Keygen.Whole.Joins.Control

/-! ## On real messages -/
namespace Graupel.Keygen.Links.Joins.Control
open Whole _root_.Graupel.Keygen.Joins Keygen.Joins.Control
open Whole.Control (rate)
open Links.Control (sums noEcho)
variable {Λ : Tools} (F : After Λ.Hist α)
abbrev Player := Prog (Call Λ F ⊕ Names) (Tamper.Named (Call.Ans Λ F) Names)
def order (i : Party) (o : Order Λ) : Player F Message := (·.getD {}) <$> .ask (.inl (.inr (.inr (.inr (i, o))))) .ret
def asks {β : Type} (p : Whole.Code β) : Player F β := p.via fun z => .ask (.inl (.inr (.inl z))) .ret
/-- Gives each party the common part p i, with the sealed points and the tags that the messages m hold for it. -/
def deliver (p : Party → Part) (m : Party → Message) : Player F (Party → Message) :=
  each 128 fun i => order F i (.reply (p i) (fun j => (m j).sealed i) fun j => (m j).tags i)
def common (p : (Party → Message) → Part) (y : List Part × (Party → Message)) : Player F (List Part × (Party → Message)) :=
  (y.1 ++ [p y.2], ·) <$> deliver F (fun _ => p y.2) y.2
/-- The view after the parts l. -/
def viewOf (l : List Part) : Player F View :=
  l.zipIdx.foldlM (fun v y => asks F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) .start
/-- The relay up to the messages of round 23 + k. -/
def upTo (k : ℕ) : Player F (List Part × (Party → Message)) := do
  let _ ← (.ask (.inr 0) .ret : Player F Unit)
  let m ← each 128 fun i => order F i (.begin default [] default 0)
  (List.range' 23 k).foldlM (fun y ι => common F (sums ι) y) ([], m)
def asMoves : (x : F.Q ⊕ Oracle) → Player F (Two F.R Oracle.Ans x)
  | .inl x => .ask (.inl (.inl x)) .ret | .inr z => .ask (.inl (.inr (.inl (.inl z)))) .ret
/-- The whole relay, and then the program p. -/
def winning (p : Table → Closer F) : Unit → Player F α := fun _ => do (p (← viewOf F (← upTo F 9).1).table).via (asMoves F)
/-- The game in which the calls of the parties to the key store pass through cut, with a test on the engine's values and the last state. -/
def trial {β : Type} (cut : (x : Prim Λ) → Steps Λ x.Ans) (p : Player F β) (test : Whole.Drawn → Floor Λ F → Prop) : ℝ :=
  let H := wire Λ T N ∅ (fun _ => True) F
  (Env.random H.ν).Pr do
    let d ← sample Whole.Drawn.law; let y ← H.init
    let answer : (x : H.Q ⊕ Names) → Bool × H.S → Prog H.Z H.V (Tamper.Named H.R Names x × Bool × H.S)
      | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((front Λ T N ∅ (fun _ => True) F x s.2.1).via fun
          | .inl z => .ask (.inl z) .ret | .inr z => cut z).serve (below Λ N ∅) s.2.2
      | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> H.enter (handed N ∅ σ d.whole) s.2
    (fun r => test d r.2.2.1) <$> p.serve answer (false, y.2)
/-- Party 1 gets a list in which the commitment of party 0 is made anew, once party 0 has opened. -/
def splitVows : Player F Unit := do
  let (_, m) ← upTo F 7
  let hash (r : Digest) : Player F Vow := .ask (.inl (.inr (.inr (.inl (Λ.sid default, 0, r))))) .ret
  let c (j : Party) := (m j).vow
  let o ← each 128 fun i => if i = 1 then pure {} else order F i (.reply (.vows c) 0 0)
  let r := (o 0).opening; let y ← hash r; let y' ← hash (r + 1)
  let o := update o 1 (← order F 1 (.reply (.vows (update c 0 (y'.1, y'.2 + (c 0).2 - y.2))) 0 0))
  let _ ← deliver F (fun i => .openings fun j => (o j).opening + if i = 1 ∧ j = 0 then 1 else 0) o
def Each (p : Tools → ℕ → ℕ → Prop) : Prop := ∀ Λ T N, 2 ≤ T → T ≤ N → N ≤ 128 → p Λ T N
/-- With nothing cut, this is the game of the claims. -/
def Same : Prop := ∀ (Λ : Tools) T N test (A : Links.Joins.Adversary Λ T N ∅ (fun _ => True) (ledger test)),
  trial T N _ prim (A ()) (fun _ s => (∃ i, (s.1 i).round = 32) ∧ test s.2.2) = (wire Λ T N ∅ (fun _ => True) _).chance N ∅ A
/-- **The relay hands on true values**, and each handle is the name of the group key on the digest of its origin. -/
def Hands : Prop := Each fun Λ T N => let F := ledger (D := Λ.Hist) fun _ => True
  rate T N ∅ (·.bit = 1) ≤ trial T N F prim (upTo F 9) fun d s => Handed T N ∅ d.made s.2.2 ∧
    ∀ y ∈ show List _ from s.2.2, y.secrets.handle = Λ.group (Λ.digest y.origin, y.secrets.table.toPublished)
/-- **A program that wins surely after the stores wins after the relay.** -/
def Won : Prop := Each fun Λ T N => ∀ (α : Type) (F : After Λ.Hist α) p k m, Sure F p → Few p k m →
  Links.Joins.Counted (T := T) (N := N) (C := ∅) (loads := fun _ => True) (winning F p) (6 + k) 0 (1281 + m) ∧
    rate T N ∅ (·.bit = 1) ≤ (wire Λ T N ∅ (fun _ => True) F).chance N ∅ (winning F p)
/-- **Without the echoes of rounds 30 and 31 two stores differ**, which Agree forbids. -/
def NoEchoes : Prop := Each fun Λ T N => let F := ledger (D := Λ.Hist) fun _ => True
  rate T N ∅ (·.bit = 1) ≤ trial T N F (noEcho (· ≠ .weights)) (splitVows F) fun _ s => Differ s.2.2
end Graupel.Keygen.Links.Joins.Control

/-! ## The ideal game, the counts and the seeds -/
namespace Graupel.Keygen.Joins.Control
open Whole
open Links (Tools guesses)
open IdealKeygen (Choice tiedKeys)
/-- **Stores agree.** In the ideal game no two stores differ, so after key generation they differ with the chance of the checks and the
price at 0 alone. -/
def Agree : Prop := (∀ T N C (D : Type) B, Ideal.chance T N C (ledger (D := D) Differ) B = 0) ∧
  (∀ T N C loads (D : Type) A qH M, T ≤ N → N ≤ 128 → #C < T → Whole.Joins.Counted T N C loads (ledger (D := D) Differ) A qH M →
    Whole.Joins.forge T N C loads _ A ≤ checks (qH + M) + price 0) ∧
  ∀ (Λ : Tools) T N C loads (A : Links.Joins.Adversary Λ T N C loads (ledger Differ)) qH q M, T ≤ N → N ≤ 128 → #C < T →
    Links.Joins.Counted A qH q M → let b := checks (qH + 4 * M) + price 0 + guesses q M
    (Links.Joins.wire Λ T N C loads _).chance N C A ≤ b ∧ Links.Joins.forgery A ≤ b + Links.Joins.keyTerms A
/-- A fixed choice, a fixed change and one store. -/
def naming (c : Choice) (d : Naming D) (i : Party) : Ideal.Adversary (ledger (D := D) fun _ => True) := fun _ => do
  let _ ← call (Ideal.Call.choose c); call (Ideal.Call.name d); call (Ideal.Call.store i)
/-- **The test on shares bites.** With no value added to the shares the game is won exactly if the errors are short, and with a value added
at one honest party it is lost, if there are T honest parties. -/
def Tested : Prop := ∀ T N C (D : Type) c (d : Naming D), ∀ i ∈ honest N C, #C < T →
  (d.shares = 0 → Ideal.chance T N C _ (naming c d i) = (Env.random Oracle.dist).Pr do
    (fun κ => Tamper.Short (d.change.moved κ)) <$> sample (c.draw (← tiedKeys Joins.seeds))) ∧
  (T ≤ #(honest N C) → ∀ j ∈ honest N C, ∀ x ≠ 0, d.shares = Pi.single j x → Ideal.chance T N C _ (naming c d i) = 0)
/-- **The keys can pass.** For some choice, a change that moves nothing passes with chance 1 - 2 ^ (-993) or more. -/
def Passable : Prop := ∀ T N C (D : Type) (o : D), ∀ i ∈ honest N C, #C < T → ∃ c,
  1 - 2 ^ (-993 : ℝ) ≤ Ideal.chance T N C _ (naming c ⟨0, 0, 0, ⟨0, by simp⟩, 0, 0, 0, o⟩ i)
/-- **The count at a release** is the count under the opening key if the record holds shares of one polynomial, and it releases nothing
with a share missing or with fewer than T honest parties. -/
def Reads : Prop := ∀ (E : Evaluator) T N C (f : Formed) (κ₀ : Keys), let test := Count.released.test (E := E) T N C f κ₀
  (∀ (κ : Keys) (a : Fin (T - 1) → RQ), 0 < T → T ≤ #(honest N C) →
    (∀ j ∈ honest N C, f j = some (ringElement κ.ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k)) → test = Tamper.Release.Opens κ) ∧
  ((∃ j ∈ least T N C, f j = none) ∨ #(honest N C) < T → ∀ p a k v, ¬ test p a k v)
/-- **The seeds.** The seed on each coin is spread of its ρ at some string, and the law of ρ and the seed on a uniform coin lies under
1 + 2 ^ (-160) times their law in the ideal game. -/
def Spreads : Prop := (∀ ω : Coin, ∃ u, spread (ω.bytes 10) u = ω.bytes 12) ∧ ∀ y, (unif Coin).map (fun ω => (ω.bytes 10, ω.bytes 12)) y ≤
  .ofReal (1 + 2 ^ (-160 : ℝ)) * ((unif Key).bind fun ρ => (Joins.seeds ρ).map (ρ, ·)) y
def Witnesses : Prop := Whole.Joins.Control.Same ∧ Whole.Joins.Control.Hands ∧ Whole.Joins.Control.Won ∧
  Links.Joins.Control.Same ∧ Links.Joins.Control.Hands ∧ Links.Joins.Control.Won ∧ Agree ∧ Spreads
def Controls : Prop := Whole.Joins.Control.NoOwnList ∧ Whole.Joins.Control.NoSharing ∧ Links.Joins.Control.NoEchoes ∧ Tested ∧ Reads ∧ Passable
end Graupel.Keygen.Joins.Control
