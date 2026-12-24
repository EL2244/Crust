import Graupel.Adaptive.Keygen.Statement.Claim
import Graupel.Adaptive.Keygen.Witness.BytesSpec
import Graupel.Keygen.Whole.Witness.Spec
import Graupel.Adaptive.Whole.Witness.Spec
/-! # Key generation under adaptive corruption: it can end well, the game can be won, and its limit on falls is needed

The coordinator below is honest. It lets parties fall by a schedule, and it plays each fallen party by the party's own code
on what the fall showed. No test on loading is run. Its run ends well at least as often as the static run with no corrupt
party. With T falls in place of T - 1, two thieves with no search forge. One joins T points and one adds the masks of all
uploaders. One control cuts the test that a party's own commitment is in its list.

No control covers the echoes or the test that honest parties hold one set of own entries. By reading, a cut of this last
test gives one more try at the check for each honest party, and no claim shows this. The tests that the static game has
too keep their controls there. No claim shows that the stored key signs.
PadSpec plays the game with pads. Schedules of falls are fixed ahead, with falls between rounds. No witness signs, so the forger
wins with an empty record and nothing parts the three counts. No claim of this unit speaks of a true t, so the last control tests
none of them. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Made Draw Point View Reply Stream Message Padded TrueShares follows through handed honest pairOf)
open Graupel.Keygen.Whole.Control (rate honestly falseSums)
open Graupel.Adaptive.Control (History loose readKey)
open Graupel.Release (Entry)
variable (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) {α : Type}

/-! ## The coordinator -/
abbrev Player := Prog (Call T N F ⊕ Names) (Tamper.Named (Call.Ans T N D F) Names)
def ask (x : Call T N F) : Player T N D F (x.Ans T N D F) := call (Sum.inl x)
def asks (p : Keygen.Whole.Code α) : Player T N D F α :=
  p.via fun | .inl z => ask T N D F (.move (.oracle (.inl z))) | .inr z => ask T N D F (.stream z)
/-- The view, the messages of the last round, and what the falls showed. -/
structure Board (E : Evaluator) where (view : View) (said : Party → Message) (seen : Party → Option (Inside D × History E))
variable {D}
/-- The points that the fallen uploader j deals. -/
def dealing (x : Inside D) (j : Party) : Party → Point := through T N j (D.read x.coins).dealt x.deals
namespace Board
variable (b : Board D E)
def total : Padded := ∑ i, (b.said i).padded
/-- The sum of the points of the fallen party j, and the share that it would store. -/
def gathered (j : Party) (x : Inside D) : Point := ∑ i with i.val < T, (b.seen i).elim (x.gets i) (dealing T N ·.1 i j)
def share (j : Party) : RQ := (b.seen j).elim 0 fun x => coefficientElement fun k => b.view.opened (.ok k) + (b.gathered T N j x.1).1 k
/-- Takes in the points that round 24 shows in the clear. -/
def noted : Board D E := { b with seen := fun j => (b.seen j).map fun x =>
  ({ x.1 with gets := fun i => if j ∈ follows T N i then x.1.gets i else (b.said i).points j }, x.2) }
/-- The parties that have not fallen. -/
def standing : Finset Party := {j | j.val < N ∧ b.seen j = none}
end Board
/-- The message of the fallen party j in round ι, by its own code, where y is the sum of its points. -/
def played (x : Inside D) (y : Point) (j : Party) (ι : ℕ) (v : View) : Message :=
  (Run.send T N ∅ (u := 0) { Run.start (fun _ => D.read x.coins) 0 0 with held := fun _ => x.held, extra := fun _ => y } j ι v).1
variable (D) (when : Party → ℕ)
/-- Party j falls before the replies to round when j. Round 21 comes before the engine's end and round 32 after the store. -/
def fall (ι : ℕ) (b : Board D E) : Player T N D F (Board D E) := (fun s => { b with seen := fun j => s j <|> b.seen j }) <$>
  each 128 fun j => if when j = ι then ask T N D F (.fall j) else pure none
def falling : Finset Party := {j | j.val < N ∧ 21 ≤ when j ∧ when j ≤ 32}
/-- The falls of round ι, the replies to this round, and the messages of the next one. -/
def turn (own : Board D E → Finset Party) (ι : ℕ) (b : Board D E) (r : Board D E → Party → Reply) : Player T N D F (Board D E) := do
  let b ← fall T N D F when ι b
  let m ← each 128 fun i => ask T N D F (.reply i (r b i) (own b) 0)
  let v ← asks T N D F ((b.view.take ι (r b 0)).getD (pure b.view))
  pure ⟨v, fun i => (b.seen i).elim ((m i).getD ⟨0, 0, 0, 0, 0⟩) fun x => played T N x.1 (b.gathered T N i x.1) i (ι + 1) v, b.seen⟩
/-- Key generation, where edit may change each reply and own names the entries that are commitments of honest code. The
streams toward fallen parties are those that their falls showed, and a fallen uploader's points come as added values. -/
def relay (edit : ℕ → View → Reply → Party → Reply) (own : Board D E → Finset Party) : Player T N D F (Board D E) := do
  let go (ι : ℕ) (b) (r : Board D E → Party → Reply) := turn T N D F when own ι b fun b i => edit ι b.view (r b i) i
  let b ← fall T N D F when 21 ⟨.start, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ => none⟩
  let _ ← call (Sum.inr 0)
  let b ← go 22 b fun _ _ => .begin
  let b ← go 23 b fun b i => .opened b.total.1 b.total.2.1 fun j => (b.seen j).elim 0 (·.1.gets i)
  let b ← go 24 (b.noted T N) fun b i => .sums (∑ j, (b.said j).rows.1) (∑ j, (b.said j).rows.2)
    (∑ j with j.val < T, (b.seen j).elim 0 fun x => dealing T N x.1 j i - x.1.deals i)
  let b ← go 25 b fun b _ => .coin b.total.2.1
  let b ← go 26 b fun b _ => .lengths (∑ j, (b.said j).shown) (fun r => b.total.2.2.1 (.second r)) fun r => b.total.2.2.1 (.third r)
  let b ← go 27 b fun b _ => .coin b.total.2.1
  let b ← go 28 b fun b _ => .digits fun d => b.total.2.2.1 (.digit d)
  let b ← go 29 b fun b _ => .lists b.total.2.1 fun j => (b.said j).list
  let b ← go 30 b fun b _ => .commits fun j => (b.seen j).elim 0 (b.view.check ·.1.held)
  let b ← go 31 b fun _ _ => .store 0 0
  fall T N D F when 32 b
def honestRun : Player T N D F (Board D E) := relay T N D F when honestly (·.standing N)
/-- An honest run, and then a signature with the nonce 0 under the vector that key finds, if it finds one. -/
def signer (key : Board D E → Option (Vec 5 Fq)) (msg : Bytes) : Unit → Player T N D F (Forgery types) := fun _ => do
  let b ← honestRun T N D F when; let pk := b.view.table.pk
  (⟨⟨pk, committee T N⟩, msg, ·⟩) <$> asks T N D F (Keygen.Whole.onOracle ((key b).elim (pure Reuse.void) (Reuse.signZero pk msg)))
/-- A search with unbounded time finds a short vector that opens the public key. -/
def searched (b : Board D E) : Option (Vec 5 Fq) := some (epsilon (Graupel.Control.Opens b.view.table.pk))
/-- With no search: joins the shares of S and decrypts the table's row on s1, or adds the masks of all uploaders to the opened
values. Both give up if a fall was refused. -/
def joined (S : Finset Party) (b : Board D E) : Option (Vec 5 Fq) :=
  if ∀ j ∈ S, (b.seen j).isSome then some (readKey b.view.table (∑ j ∈ S, lagrange S j • b.share T N j)) else none
def unmasked (b : Board D E) : Option (Vec 5 Fq) := if ∀ j : Party, j.val < T → (b.seen j).isSome then
  some (modq (pairOf (b.view.opened + ∑ j with j.val < T, (b.seen j).elim 0 fun x => (D.read x.1.coins).mask)).1) else none

/-! ## The game with other tests and another limit on falls -/
abbrev Tests := Finset Party → Run → Party → Finset Party → View → View → ℕ → Prop
def own : Tests := fun C s => s.Passes T N C fun _ => True
/-- The parties' tests, with Q in place of those on the reply to round ι. -/
def cut (ι : ℕ) (Q : Finset Party → Run → View → Prop) : Tests := fun C s i O v v' n => if n = ι then Q C s v else own T N C s i O v v' n
abbrev Stand := (Party → D.Ω) × Run × Config (scheme F T N) × List Entry
variable (tests : Tests) (M : Model (scheme F T N))
/-- Run.step with the tests as a parameter. -/
def step (C : Finset Party) (s : Run) (i : Party) (r : Reply) (O : Finset Party) (u : Moulin.F) :
    Code (Option (Message ⊕ Secrets) × Run) :=
  let ι := s.round i; let v := s.view i
  (v.take ι r).elim (pure (none, s)) fun p => (fun v' =>
    if ¬ tests C s i O v v' ι then (none, { s with round := update s.round i 0 }) else
    let s := s.note T N C i O r
    if ι = 31 then (some (.inr (s.secrets T N i v')), { s with round := update s.round i 32 }) else
    let y := s.send T N C u i (ι + 1) v'; (some (.inl y.1), y.2)) <$> onViews p
/-- The answers of host with these tests, where M says which falls are served. -/
def answer : (x : Call T N F) → Stand T N D F → Code (x.Ans T N D F × Stand T N D F)
  | .reply i r O a, (ω, s, g, l) => if i ∉ honest N (fallen T N F g) then pure (none, ω, s, g, l) else
      (fun y => (y.1.bind Sum.getLeft?, ω, y.2, (y.1.bind Sum.getRight?).elim g fun p =>
        ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩, l)) <$> step T N tests (fallen T N F g) s i r O a
  | .fall i, (ω, s, g, l) => if N ≤ i.val then pure (none, ω, s, g, l) else
      (fun r => (r.1.map (s.inside T ω i, ·), ω, s, r.2, l)) <$> onQuery (M.answer (.corrupt i) g)
  | x, u => (host T N (fun _ => True) D F .opened).answer x u
/-- The same with the ideal engine, for its draws d and u. -/
def answers (d : Keygen.Whole.Drawn) (u : Party → Held) : (x : Call T N F ⊕ Names) → Bool × Stand T N D F →
    Code (Tamper.Named (Call.Ans T N D F) Names x × Bool × Stand T N D F)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> answer T N D F tests M x s.2
  | .inr σ, (b, ω, s, g, l) => let C := fallen T N F g
      pure ((), true, ω, if b then s else { s with held := handed N C (mixed C σ u) d.whole, round := fun _ => 22 }, g, l)
/-- The chance of a test on the engine's secrets, the result and the last state. -/
def trial (p : Player T N D F α) (test : Made → α → Stand T N D F → Code Prop) : ℝ := (Env.random (laws Query.law Stream.dist)).Pr do
  let d ← sample Keygen.Whole.Drawn.law; let u ← sample (unif _); let y ← (host T N (fun _ => True) D F .opened).init
  let r ← p.serve (answers T N D F tests M d u) (false, y.2)
  test d.made r.1 r.2.2
/-- A party has stored, and the signature is valid on a message for which no party was given a request. The goals of the
claims cannot serve with T falls, since T fallen signers make each message count as signed. -/
def unasked (_ : Made) (f : Forgery types) (s : Stand T N D F) : Code Prop :=
  (s.2.1.handle.isSome ∧ ·) <$> onQuery (M.unapproved 0 f s.2.2.1)

/-! ## Claims -/
/-- One statement for each committee, tape and schedule. -/
def Each (p : ∀ (_ _ : ℕ) (_ : Tape) (E : Evaluator), Primitives E → (Party → ℕ) → Prop) : Prop :=
  ∀ T N D E F when, 1 ≤ T → T ≤ N → N ≤ 128 → p T N D E F when
/-- With the parties' own tests and the real limit, this is the game of the claims. -/
def Same : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) c,
  answer T N D F (own T N) (model F T N) = (host T N (fun _ => True) D F c).answer ∧ ∀ A, forge T N (fun _ => True) D F c A =
    trial T N D F (own T N) (model F T N) (A ()) fun _ => (host T N (fun _ => True) D F c).last
/-- With fewer than T falls, all falls are served and all other parties store the true t. The stored shares and the shares
that the falls showed lie on polynomials of degree below T with ok at 0. A fall after the store shows the stored state. -/
def Ends : Prop := Each fun T N D _ F when => #(falling N when) < T → 1 / 11 ≤ rate T N ∅ (·.bit = 1) ∧ rate T N ∅ (·.bit = 1) ≤
  trial T N D F (own T N) (model F T N) (honestRun T N D F when) fun κ b (_, s, g, _) => pure (fallen T N F g = falling N when ∧
    (∀ i : Party, i.val < N → (s.round i = 32 ↔ i ∉ falling N when ∨ when i = 32)) ∧ g.log.pub.t = image g.log.pub.A κ.s ∧
    TrueShares T κ {i | i.val < N} (fun i => if s.round i = 32 then (g.state i).1.secrets.share else b.share T N i) ∧
    ∀ i ∈ falling N when, when i = 32 → ∃ x, b.seen i = some (x, g.state i) ∧ x.keys = (g.state i).1.secrets.keys)
/-- The forger with unbounded time then wins at each count. -/
def Won : Prop := Each fun T N D _ F when => #(falling N when) < T → ∀ c msg, let A := signer T N D F when (searched D) msg
  Counted T N (fun _ => True) D F c A 10 2817 ∧ rate T N ∅ (·.bit = 1) ≤ forge T N (fun _ => True) D F c A
/-- So one of the games with one party is won. -/
def WonAlone : Prop := Each fun T N D _ F when => #(falling N when) < T → ∀ c msg, ∃ h : Party, h.val < T ∧ 1 / (11 * T) ≤
  (solo T N h F c).chance N (others N h) (guess T N h F (fun _ => True) D (c := c) (signer T N D F when (searched D) msg))
/-- Party a falls, the engine ends, the uploader j deals with the streams x, and b falls and gets one more reply. -/
def probe (a b j : Party) (σ : Names) (ω : Keygen.Whole.Coin) (x : Party → Point) :
    Player T N D F (Option (Inside D × History E) × Option Message × Option (Inside D × History E) × Option Message) := do
  let r ← ask T N D F (.fall a); let _ ← call (Sum.inr σ); let _ ← ask T N D F (.reply j .begin ∅ 0)
  let m ← ask T N D F (.reply j (.opened 1 ω x) ∅ 0); let r' ← ask T N D F (.fall b)
  pure (r, m, r', ← ask T N D F (.reply b .begin ∅ 0))
/-- The first fall shows coins and streams, and no share, key or table. The party then holds the named share. Its point from j is
the named stream or comes in the clear. The second fall shows the share and the point that j dealt, and ends the party. -/
def Served : Prop := Each fun T N D _ F _ => ∀ a b j σ ω x, 3 ≤ T → a.val < N → b.val < N → j.val < T → a ≠ b → a ≠ j → b ≠ j →
  trial T N D F (own T N) (model F T N) (probe T N D F a b j σ ω x) (fun _ r (c, s, _) => pure (∃ y m z,
    r = (some (y, blank T N a), some m, some (z, blank T N b), none) ∧ y.coins = c a ∧ y.deals = s.given a ∧ y.held = 0 ∧ y.keys = 0 ∧
    s.held a = σ (some a) ∧ s.given j a = (if a ∈ follows T N j then x a else m.points a) ∧ s.draws b = D.read z.coins ∧
    z.held = s.held b ∧ z.gets j = through T N j (s.draws j).dealt (s.given j) b ∧ z.keys = 0)) = 1
/-- No adversary sees T falls. -/
def Refused : Prop := Each fun T N D _ F _ => ∀ (α : Type) (p : Player T N D F α),
  trial T N D F (own T N) (model F T N) p (fun _ _ s => pure (#(fallen T N F s.2.2.1) < T)) = 1
/-- With T falls, all before the store, a thief with no search forges as often as a run ends, and in the real game it never wins. -/
def Thief (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) (when : Party → ℕ) (key : Board D E → Option (Vec 5 Fq)) : Prop :=
  T < N → (∀ j, when j ≠ 32) → ∀ msg, let A := signer T N D F when key msg
  rate T N ∅ (·.bit = 1) ≤ trial T N D F (own T N) (loose F T N) (A ()) (unasked T N D F (loose F T N)) ∧
    ∀ c, forge T N (fun _ => True) D F c A = 0
def Steals : Prop := Each fun T N D _ F when => #(falling N when) = T → Thief T N D F when (joined T N D (falling N when))
def Unmasks : Prop := Each fun T N D _ F when => falling N when = ({j | j.val < T} : Finset Party) → Thief T N D F when (unmasked T D)
/-- In the real game the thieves' goal is reached no more often than the goal at the opening, so the claims bound it. -/
def Weaker : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) (A : Adversary T N (fun _ => True) D F .opened),
  trial T N D F (own T N) (model F T N) (A ()) (unasked T N D F (model F T N)) ≤ forge T N (fun _ => True) D F .opened A
/-- Without the test that a party's own commitment is in its list, a false t is stored, with no fall. -/
def NoOwnEntry : Prop := Each fun T N D _ F _ => ∀ δ : Vec 6 Fq, δ ≠ 0 → rate T N ∅ (·.bit = 1) ≤
  trial T N D F (cut T N 30 fun C s v => s.Echo N C 30 v) (model F T N) (relay T N D F (fun _ => 0) (falseSums δ) fun _ => ∅)
    fun κ _ (_, s, g, _) => pure ((∀ i : Party, i.val < N → s.round i = 32) ∧ g.log.pub.t ≠ image g.log.pub.A κ.s)
/-- The draws themselves are a tape, and some tape holds more than the draws. -/
def Tapes : Prop := (∃ D : Tape, Injective D.read) ∧ ∃ D : Tape, ∃ a ∈ D.law.support, ∃ b ∈ D.law.support, a ≠ b ∧ D.read a = D.read b
def Witnesses : Prop := Same ∧ Tapes ∧ FromBytes ∧ Ends ∧ Won ∧ WonAlone ∧ Served ∧ Refused
def Controls : Prop := Steals ∧ Unmasks ∧ Weaker ∧ NoOwnEntry
end Graupel.Adaptive.Keygen.Control
