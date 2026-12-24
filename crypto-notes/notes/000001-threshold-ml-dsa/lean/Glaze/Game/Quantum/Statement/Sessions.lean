import Glaze.Game.Statement.Whole
import JointTest.Quantum.Statement
import Common.Hops.Statement.Layers

/-! # Glaze over the ideal check, against calls of all hashes in superposition

The game is that of `Glaze/Game/Statement`. The adversary may call `H` and the four typed oracles in superposition. Its other moves are classical.
The classical simulator reads the pads of cheaters from the table of its oracle, and a quantum adversary leaves no such table. So a *translator*
stands between the adversary and that simulator.

* It answers the typed oracles from private tables and from the seeds that honest parties have opened. The pads behind a commitment are a
  function of the commitment, so the translator knows them with no seed.
* Where a list names a commitment that no honest party made, it commits to a stand-in seed by classical calls, and moves the sums by the
  difference of the pads. It maps contents, statements and the masks shared with cheaters between the two sides.

Behind it stands an adversary that calls `H` in superposition and the typed oracles classically. The premise on oracle calls is a bound on gains
(`Common.Gains`), which a quantum adversary meets by its queries and layers (`Met`). `Played` reads chances by Born's rule, `Solvers` and
`NamedCircuits` name the circuits of the solvers, and `AllJoined` joins these parts. `Statement/AtCaps` gives the joined bound in numbers, a forger with keyed
tables and the cross term with its factor.

**Limits.**
* The check of scores is ideal. Its calls are classical and are not counted. `Statement/Pool` and `Statement/Argument` replace it, and `Statement/Whole`
  joins the layers. With the argument at 192 bits the joined bound is void at `2¹²⁸` queries in `2⁶⁴` layers.
* All else that `Glaze/Game/Statement` lists as ideal stays ideal, but for the classical calls of hashes. The matrix is no oracle, so it takes no query.
* The ends are not the published problems. SelfTargetMSIS has two calls of `H`. MLWE has a Gaussian secret or one on a grid, and stands beside a random
  oracle. `JointTest/Quantum/Statement` names the prices of the further steps.
* The solvers hold four private random oracles on infinite domains, so the problems are assumed hard for solvers with such oracles. Tables of limited
  independence need finite domains (`Quantum.Unaided`). A keyed family serves at the price of a quantum PRF (`Quantum.Beside`), and this term is not in the bound.
* A bound in root form has a cross term (`Reading` in `Statement/Whole`), and it is void at full depth (`Depths`).

**Costs.** Gates, time and memory are not counted. At the counts of `Sizes` a slot looks up the opened seeds with their pads, up to `2⁸⁶` bytes, and the
written points of the core. This asks for a memory that is read in superposition, or for a scan. One private call for pads returns a whole block, 720,000 bytes
on the row 14 of 20, of which the slot keeps 1,920. A solver makes up to about `2⁹⁹` classical calls of its own. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open Finset hiding image
variable {Γ : Setting}

/-! ## The translator -/
/-- The private tables: commitments to seeds, pads by commitment, contents and masks. -/
inductive Mine (Γ : Setting)
  | digest (id : B32) (i : Party Γ.ρ) (b : ℕ) (seed : B32) | pads (id : B32) (i : Party Γ.ρ) (b : ℕ) (cm : Dig)
  | content (id : B32) (tag : Dig) (b : ℕ) (mu : Bytes) (cms : Party Γ.ρ → Option Dig) (sums : Block Γ (Pad 10))
  | mask (key : B32) (content : Dig) (n : ℕ)
abbrev Mine.Ans : Mine Γ → Type | digest .. | content .. => Dig | pads .. => Block Γ (Pad 10) | mask .. => Response
def Mine.law : (z : Mine Γ) → PMF z.Ans
  | digest .. | content .. => Common.unif Dig | pads .. => Common.unif (Block Γ (Pad 10)) | mask .. => Common.unif Response
/-- Pool, block and party. A seed with its commitment and its pads. -/
abbrev Site (Γ : Setting) := B32 × ℕ × Party Γ.ρ
abbrev Sown (Γ : Setting) := B32 × Dig × Block Γ (Pad 10)
/-- What the translator keeps. The ledgers are those of the honest parties in the adversary's terms. -/
structure Notes (Γ : Setting) where
  (key : Public) (pair : Party Γ.ρ → Party Γ.ρ → B32)
  /-- A content that no block has, under which statements of cheaters are tried. -/
  spare : Dig
  (ledger : Party Γ.ρ → Ledger Γ := fun _ => {}) (made : Site Γ → Option Dig := fun _ => none) (opened : Site Γ → Option (Sown Γ) := fun _ => none)
  /-- The stand-in for a commitment, the content of a block on both sides, and the statements that cheaters proved. -/
  (stand : Site Γ × Dig → Option (Sown Γ) := fun _ => none) (twin : Site Γ → Option (Dig × Dig) := fun _ => none)
  (proved : B32 × Claimed Γ → Option ℤ := fun _ => none)
abbrev Below (Γ : Setting) := Prog (Move (scheme Γ) ⊕ Mine Γ) (Two Move.Reply Mine.Ans)
def down (x : Move (scheme Γ)) : Below Γ x.Reply := call (R := Two Move.Reply Mine.Ans) (.inl x)
def mine (z : Mine Γ) : Below Γ z.Ans := call (R := Two Move.Reply Mine.Ans) (.inr z)
/-- A classical call of a typed oracle of the game. -/
def theirs (z : Ora Γ) : Below Γ z.Ans := down (.oracle (.inr z))
/-- Commitment and pads of a seed, from the oracles of the game. -/
def fetch (id : B32) (b : ℕ) (i : Party Γ.ρ) (sd : B32) : Below Γ (Sown Γ) := do
  pure (sd, ← theirs (.padCommit id i b sd), ← each Γ.ρ.K fun k => theirs (.cellPad id i b sd k))
namespace Notes
variable (s : Notes Γ)
/-- **The answer to a typed call.** -/
def read : (z : Ora Γ) → Below Γ z.Ans
  | .padCommit id i b sd => ((s.opened (id, b, i)).filter (·.1 = sd)).elim (mine (.digest id i b sd)) fun x => pure x.2.1
  | .cellPad id i b sd k => ((s.opened (id, b, i)).filter (·.1 = sd)).elim
      (do (· k) <$> mine (.pads id i b (← mine (.digest id i b sd)))) fun x => pure (x.2.2 k)
  | .content id tag b mu cms sums => mine (.content id tag b mu cms sums)
  | .mask key ct n => mine (.mask key ct n)
/-- The stand-in for the commitment `cm` at the place of `l`. Its seed names the party `i` whose list held `cm` first, and differs from the
seed that `l` has opened. A party reveals once for a block and a byte names it, so two stand-ins at one place have unequal seeds. -/
def standIn (i : Party Γ.ρ) (id : B32) (b : ℕ) (l : Party Γ.ρ) (cm : Dig) : Below Γ (Sown Γ × Notes Γ) :=
  (s.stand ((id, b, l), cm)).elim ((fun x => (x, { s with stand := update s.stand ((id, b, l), cm) (some x) })) <$>
    fetch id b l fun k => if k = 0 then .ofNat _ i else (s.opened (id, b, l)).elim 0 (·.1 k + 1)) fun x => pure (x, s)
/-- Answers the operations of a step from what the party said, so that `control` gives its ledger. The zeros for `open` and `respond` go into replies alone, and
a failed check leaves the same ledger as a passed one. -/
def echo (y : Said Γ) : (x : Op Γ) → Below Γ x.Ans
  | .hash x => down (.oracle (.inl x))
  | .ora z => s.read z
  | .join .. => pure (y matches .done)
  | .tag id => Option.join <$> down (.ideal none (.tag id))
  | .commit .. => pure (match y with | .commit cm padded => (cm, padded) | _ => 0)
  | .«open» .. => pure 0
  | .score _ _ n _ => pure (match y with | .scores o => ((anyOf fun k => n % Γ.ρ.K = k.val).map o).getD 0 | _ => 0)
  | .prove .. => pure (y matches .proved ..)
  | .check .. => pure false
  | .respond .. => pure 0
/-- The pool at party `i`, with the stage of block `b`. -/
def stage (i : Party Γ.ρ) (id : B32) (b : ℕ) : Option (Held Γ × Stage Γ) := ((s.ledger i).pools id).map fun p => (p, p.stage b)
variable (U : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (run : ℕ)
/-- Before a step: the input for the party, or `none` if the seeds of a list do not open its commitments. -/
def before : In Γ → Below Γ (Option (In Γ) × Notes Γ)
  | .reveal id b cms sums => match s.stage i id b with
    | some (p, t) => if t = .committed (cms i) ∧ (s.ledger i).approved run ≠ none then
        (fun r => (some (.reveal id b r.1 r.2.1), r.2.2)) <$> (List.finRange Γ.ρ.N).foldlM (fun (cms', sums', s) l =>
          if l ∈ p.set ∧ s.made (id, b, l) ≠ some (cms l) then do
            let (x, s) ← s.standIn i id b l (cms l)
            pure (update cms' l x.2.1, sums' + x.2.2 - (← mine (.pads id l b (cms l))), s)
          else pure (cms', sums', s)) (cms, sums, s)
      else pure (some (.reveal id b cms sums), s)
    | none => pure (some (.reveal id b cms sums), s)
  | .score id b seeds => match s.stage i id b with
    | some (p, .bound v _) => do
      let cms ← forMembers p.set 0 fun l => s.read (.padCommit id l b (seeds l))
      pure (if ∀ l ∈ p.set, cms l = v.cms l then some (.score id b fun l => (s.stand ((id, b, l), v.cms l)).elim (seeds l) (·.1)) else none, s)
    | _ => pure (some (.score id b seeds), s)
  | .answer id b => match s.stage i id b, s.twin (id, b, i) with
    | some (p, .proved ct k c os), some t => do
      let _ ← forMembers (p.set ∩ U) none fun l => (s.proved (id, number b k, l, ct, c, os l)).elim (pure none) fun r =>
        down (.ideal (some l) (.prove id (number b k) t.2 c (os l) r))
      pure (some (.answer id b), s)
    | _, _ => pure (some (.answer id b), s)
  | x => pure (some x, s)
/-- After a step with the input `x`, sent on as `x'`: the reply in the adversary's terms. -/
def after : (x x' : In Γ) → Said Γ → Below Γ (Said Γ × Notes Γ)
  | .commit id b, _, .commit cm padded => pure (.commit cm padded, { s with made := update s.made (id, b, i) (some cm) })
  | .reveal id b cms sums, .reveal _ _ cms' sums', .seed sd => match s.stage i id b with
    | some (p, _) => do
      let x ← fetch id b i sd; let mu ← digest (fun y => down (.oracle (.inl y))) s.key.pk (((s.ledger i).approved run).getD [])
      let listed (c : Party Γ.ρ → Dig) (l) := if l ∈ p.set then some (c l) else none
      let ct ← mine (.content id (p.tag.getD 0) b mu (listed cms) sums)
      let ct' ← theirs (.content id (p.tag.getD 0) b mu (listed cms') sums')
      pure (.seed sd, { s with opened := update s.opened (id, b, i) (some x), twin := update s.twin (id, b, i) (some (ct, ct')) })
    | none => pure (.seed sd, s)
  | .prove id b .., _, .proved ct k o => pure (.proved ((s.twin (id, b, i)).elim ct (·.1)) k o, s)
  | .answer id b, _, .response z => match s.stage i id b, s.twin (id, b, i) with
    | some (p, .proved _ k ..), some t => do
      let r' ← masks (fun l => theirs (.mask (s.pair l i) t.2 (number b k))) (p.set ∩ U) i
      let r ← masks (fun l => mine (.mask (s.pair l i) t.1 (number b k))) (p.set ∩ U) i
      pure (.response (z - r' + r), s)
    | _, _ => pure (.response z, s)
  | _, _, y => pure (y, s)
/-- The ledger of `i` after the step. -/
def follow (x : Command (types Γ) ⊕ In Γ) (y : Said Γ) : Below Γ (Notes Γ) :=
  (fun r => { s with ledger := update s.ledger i r.2 }) <$> (control s.key i run x (s.ledger i)).via (s.echo y)
end Notes
/-- How the translator answers the moves of an adversary that has corrupted `U`. -/
def translating (U : Finset (Party Γ.ρ)) : (x : Move (scheme Γ)) → Notes Γ → Below Γ (x.Reply × Notes Γ)
  | .oracle (.inl x), s => (·, s) <$> down (.oracle (.inl x))
  | .oracle (.inr z), s => (·, s) <$> s.read z
  | .step i run (.inl t), s => do
    let some y ← down (.step i run (.inl t)) | pure (none, s)
    (some y, ·) <$> s.follow i run (.inl t) y.1
  | .step i run (.inr x), s => do
    let (some x', s) ← s.before U i run x | pure (some (.refused, []), s)
    let some y ← down (.step i run (.inr x')) | pure (none, s)
    let (y', s) ← s.after U i run x x' y.1
    (some (y', y.2), ·) <$> s.follow i run (.inr x) y'
  | .ideal (some l) (.prove id n ct c o r), s => (fun y => (y, if y = some true then
      { s with proved := update s.proved (id, n, l, ct, c, o) (some r) } else s)) <$> down (.ideal (some l) (.prove id n s.spare c o r))
  | .ideal a (.check id (n, l, ct, c, o)), s => (·, s) <$>
      ((if l ∈ U then none else (s.twin (id, n / Γ.ρ.K, l)).filter (·.1 = ct)).elim
        ((·.map fun _ => decide (l ∈ U ∧ s.proved (id, n, l, ct, c, o) ≠ none)) <$> down (.ideal a (.tag id)))
        fun t => down (.ideal a (.check id (n, l, t.2, c, o))))
  | x, s => (·, s) <$> down x
/-- What an adversary is given: the public output, and the states of the corrupt parties. -/
abbrev Handed (Γ : Setting) := (types Γ).Pub × (Party Γ.ρ → Option (scheme Γ).State)
/-- **The translator**, as a layer with private tables. -/
def translator (U : Finset (Party Γ.ρ)) (α : Type) : Layer (Handed Γ) (Move.Reply (S := scheme Γ)) α (Handed Γ) (Move.Reply (S := scheme Γ)) α where
  σ := Notes Γ
  Z := Mine Γ
  V := Mine.Ans
  ν := Mine.law
  first x := (fun ct => (x, { key := x.1.1, pair l i := (x.2 l).elim 0 (·.2.2.pair i), spare := ct })) <$>
    theirs (.content 0 0 0 [] (fun _ => none) 0)
  host := translating U
  last a _ := pure a

/-! ## The claims -/
variable (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The player of the game on attempts, and the key-only forger. -/
def player : (Γ.test U n.Z).Player (Bytes × Sig) :=
  simulate U n.Z j n.Qa n.Qs ((translator U.1 _).run (fill (model Γ n.Qa n.Qs) C A))
def forger : Deal Γ.ρ → Public → P (Bytes × Sig) := (Γ.test U n.Z).forger n.counts (player n C U j A)
/-- No value of the gains is negative. -/
def Signed (v : Gains) : Prop := ∀ k n m μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.search k n μ ∧ 0 ≤ v.collide k n μ ∧
  0 ≤ v.freshX k n m μ ∧ 0 ≤ v.freshE k n m μ ∧ 0 ≤ v.factor k n m
/-- The adversary gains at most `v` from its oracle calls, and starts at most `qM` steps of honest parties. Its calls of the check are not counted, and
the field `q` is not read. -/
def Gained {α : Type} (v : Gains) (A : Adversary (scheme Γ) α) : Prop :=
  Signed v ∧ v.Bounds Move.isOracle A ∧ ∀ x, Law.Calls (· matches .step ..) (A x) n.qM
/-- A bound on the calls that the game and the reductions make of their own. -/
def own : ℕ := 2 ^ 18 * (n.qM + 1)
variable (v : Gains) (m : ℕ)
/-- The two terms of the step to the translator, in root form: hidden pair keys and seeds, pads by commitment, equal contents or commitments, and a
commitment that was listed before it was made. -/
def rootTerm : ℝ := v.hideX 1 (own n) (m.choose 2 / 2 ^ 256) + v.hideX 1 (own n) (1 / 2 ^ 256)
def plainTerm : ℝ := v.hideE 1 (own n) (m.choose 2 / 2 ^ 256) + m.choose 2 ^ 2 / 2 ^ 257 + v.hideE 1 (own n) (1 / 2 ^ 256) +
  v.factor 1 (own n) (2 ^ 512) + v.collide 1 (own n) (1 / 2 ^ 512) + own n / 2 ^ 512
/-- The gains behind the translator and the simulator. -/
def atCore : Gains := v.under (max · 2) (own n)
/-- `Numbers.bound`, where the typed calls are those of the reductions, and the two terms of the core are read from the gains. -/
def bound (x : ℝ) : ℝ := let f := n.figures m
  3 * own n ^ 2 / 2 ^ 513 + (m + 1 + m.choose 2) * own n / 2 ^ 256 +
  (m + 1) * (2⁻¹ ^ 219 + JointTest.Quantum.fresh (atCore n v) f n.counts n.moves) +
  n.Qa * (m * (n.long + Numbers.es ^ 2 * n.fail) + Numbers.es ^ m * n.tail) +
  (n.Z * Numbers.es ^ m) ^ n.Qa * Real.exp (n.Qs * n.price m) * (loopFactor f n.L ^ n.Qa * n.R *
    (x + n.Qa * n.spill + JointTest.Quantum.clash (atCore n v) n.counts n.moves)) ^ (1 - 1 / n.α)
/-- The chance of a forgery is near the bound at `x`: its root is at most `√(bound + plainTerm) + rootTerm`. -/
def Reaches (x : ℝ) : Prop := Near (advantage n C A) (bound n v Γ.ρ.m x) (rootTerm n v Γ.ρ.m) (plainTerm n v Γ.ρ.m)

/-- A claim for all settings, corrupt sets `C` inside a set `U` of `T - 1` parties, and adversaries with bounded gains. -/
def Each (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (_ : Adversary (scheme Γ) (Forgery (types Γ))) (_ : Gains), Prop) : Prop :=
  ∀ Γ n C U j A v, Γ.Fits n → C ⊆ U.1 → Gained n v A → claim Γ n C U j A v
/-- **Forgery reduces to key-only forgery.** -/
def ToKeyOnly : Prop := Each fun _ n C U j A v => Reaches n C A v (keyOnly (shownDeal U) (forger n C U j A))
/-- **It reduces to SelfTargetMSIS and MLWE**, which is grid MLWE at `T < N`. -/
def ToLattices : Prop := Each fun _ n C U j A v => Reaches n C A v (hardness U (forger n C U j A))

/-! ## Quantum adversaries -/
abbrev Forger (Γ : Setting) := Attacker (Handed Γ) (Move (scheme Γ)) Move.Reply (Forgery (types Γ))
/-- `q` calls in superposition in `d` layers, `h` classical calls of oracles, and `qM` steps. Calls of the check are not counted. -/
def Counts (𝒜 : Forger Γ) (q d h : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ ∀ x, Law.Calls (· matches .step ..) (𝒜.shadow x) n.qM
/-- **Who meets the premise.** A quantum adversary does, and so does a classical one, which is a quantum one with no query. The game answers an oracle
call by that one call, on tables that can be drawn whole. -/
def Met : Prop := ∀ (Γ : Setting) (n : Numbers), (∀ (𝒜 : Forger Γ) q d h, Counts n 𝒜 q d h → Gained n (sharp q d h) 𝒜.shadow) ∧
  (∀ A, Counted n A → Gained n (.counted n.q) A ∧ ∃ 𝒜 : Forger Γ, 𝒜.shadow = A ∧ Counts n 𝒜 0 0 n.q) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (model Γ n.Qa n.Qs).answer ∧ Tabled (world Γ).env fun _ => true
section
variable {I Q α J G β : Type} {R : Q → Type} {RG : G → Type}
/-- Classical code as a layer with no oracle of its own. -/
def plain (c : _root_.Quantum.Code I R α J RG β) : Layer I R α J RG β :=
  let up {γ : Type} (p : Prog G RG γ) := p.via fun y => call (R := Two RG Nothing) (.inl y)
  ⟨c.σ, Empty, Nothing, fun _ => .pure (), fun i => up (c.first i), fun x s => up (c.host x s), fun a s => up (c.last a s)⟩
/-- The code of `fill`, of `simulate` and of a solver around the simulator of attempts. -/
def filler : _root_.Quantum.Code (Handed Γ) (Move.Reply (S := scheme Γ)) α (Handed Γ) (Move.Reply (S := scheme Γ)) α :=
  ⟨_, fun x => pure ((x.1, fun i => if i ∈ C then x.2 i else none), ⟨x.1, C.toList.map .corrupt⟩, x.2), filling (model Γ n.Qa n.Qs) C, fun a _ => pure a⟩
def simulator : _root_.Quantum.Code (Handed Γ) (Move.Reply (S := scheme Γ)) (Forgery (types Γ)) (Deal Γ.ρ)
    (Two (fun _ : Bytes => Out) (Γ.test U n.Z).Reply) (Bytes × Sig) where
  σ := (Public × Deal Γ.ρ × (Party Γ.ρ → Party Γ.ρ → B32)) × Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ
  first o := do
    let k ← call (R := Two (fun _ => Out) (Γ.test U n.Z).Reply) (.inr (.inl ())); let K ← sample (Common.unif _); let pub := (k, o.estimate ∅)
    pure ((pub, fun i => if i ∈ U.1 then some (dealt k o K i) else none), (k, o, K), ⟨pub, U.1.toList.map .corrupt⟩, fun _ => {}, {})
  host x s := (fun r => (r.1, s.1, r.2)) <$> simulating U n.Z j n.Qa n.Qs s.1.1 s.1.2.1 s.1.2.2 x s.2
  last f _ := pure (f.msg, f.sig)
def ending {T : JointTest.Test} (N : JointTest.Test.Counts) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) :
    _root_.Quantum.Code T.Open (Two (fun _ : Bytes => Out) T.Reply) (Bytes × Sig) J (fun _ : Bytes => Out) β where
  σ := (T.Open × Public) × ((ℕ → Option T.Plan) × ℕ) × List Bytes × Table
  first i := (fun y => (y.1, y, (fun _ => none, 0), [], fun _ => none)) <$> sample (pre i)
  host x s := (fun r => (r.1, s.1, r.2)) <$> simHost (T.bare s.1.1 N) s.1.2 x s.2
  last r s := last r s.1.2
/-- A solver as one layer. Its private oracles are the translator's tables. -/
def solver (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) :=
  (plain (filler n C)).comp ((translator U.1 _).comp ((plain (simulator n U j)).comp (plain (ending (T := Γ.test U n.Z) n.counts pre last))))
/-- The game as code around the adversary. -/
def gameCode : _root_.Quantum.Code (Handed Γ) (Move.Reply (S := scheme Γ)) (Forgery (types Γ)) Unit (world Γ).R Prop :=
  ⟨_, fun _ => (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> (scheme Γ).setup,
    (model Γ n.Qa n.Qs).answer, (model Γ n.Qa n.Qs).unapproved 0⟩
/-- The weight of the branches on which the quantum run of `B` gives a true verdict, on tables that are drawn whole. -/
def byBorn {E : Env G RG} (M : Mixture E fun _ => true) (B : Attacker J G RG Prop) (i : J) : ℝ := (∫⁻ ω, ∑' s, (M.part ω).start s *
  (B.tree i).form (M.part ω).answer (_root_.Quantum.value (M.part ω).answer) (fun r => if r.1 then 1 else 0) B.start s ∂M.μ).toReal
/-- A slot makes one call of `H`, or at most two calls of private oracles. -/
def OneHash {Z : Type} {V : Z → Type} (f : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) β) : Prop :=
  Law.Plain (fun _ => true) f 2 ∧ (Law.Plain Sum.isLeft f 1 ∨ Law.Plain Sum.isRight f 2)
variable (𝒜 : Forger Γ)
/-- The run of a solver's circuit around the adversary, with its private oracles drawn aside. -/
def circuitOf (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (i : J) : P β :=
  let L := solver n C U j pre last; aside L.ν ((𝒜.through L).shadow i)
/-- The circuit has `q` slots in `d` layers, and its classical calls hold `e` for the last step. -/
def KeepsSlots (q d h : ℕ) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ) : Prop :=
  (𝒜.through (solver n C U j pre last)).Within (fun _ => true) OneHash q d (2 * own n + (64 * (n.L + 1) + 2) * n.Qa + e + 2 * h)
open JointTest.Quantum (firstKnown firstMoved lastPair lastCheck lastTarget)
/-- The advantage of the key-only forger, and those in `hardness`, at named circuits. -/
def keyOnlyAt : ℝ := keyOnly (shownDeal U) (curry (circuitOf n C U j 𝒜 .pure lastPair))
def hardnessAt : ℝ :=
  let target (known : PMF (Deal Γ.ρ)) := World.rom.stmsis65 (curry (circuitOf n C U j 𝒜 (firstKnown known) lastTarget))
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ 7.2 1.475) (curry (circuitOf n C U j 𝒜 (firstMoved known Deal.secret) lastCheck)) + target known
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    let moved (y : Pair × Public) := (toOpen U y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)
    (1 + 2⁻¹ ^ 16) * (gridMlwe σ (fun r a b => circuitOf n C U j 𝒜 moved lastCheck (r, a, b)) +
      target (do let x ← onGrid σ; (·.1) <$> toOpen U x.1))
end
/-- **The solvers are quantum programs with the adversary's slots and layers.** A solver draws open values and a key from its input, runs the forger,
and ends with at most `e` calls. A slot of its circuit makes one call of `H` or at most two private calls. With keyed tables in place of the private oracles,
a slot is a routine of one call of `H`, which is `2 q` queries in `2 d` layers (`Quantum.Unrolls`). If each slot of the adversary adds one answer or a known value, so
does each slot of that circuit, and `q` and `d` stay (`Quantum.Pads`). `KeyedForger` in `Statement/AtCaps` links the key-only advantages of the two circuits. The claim holds for all first and last steps, so it speaks of cost only for named ones. -/
def Solvers : Prop := ∀ (Γ : Setting) (n : Numbers) C (U : PieceSet Γ.ρ) j (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public))
  (last : Bytes × Sig → Public → P β) (e : ℕ), Γ.ρ ∈ rows → (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let L := solver n C U j pre last
  (∀ A, L.run A = JointTest.Quantum.solver n.counts pre last (player n C U j A)) ∧ ∀ (𝒜 : Forger Γ) q d h, Counts n 𝒜 q d h →
    KeepsSlots n C U j 𝒜 q d h pre last e ∧ (∀ i, Same (L.run 𝒜.shadow i) (circuitOf n C U j 𝒜 pre last i)) ∧
    ∀ (κ : Type) (ω : PMF κ) tab, let B := (𝒜.through L).keyed ω tab
      B.Meets (fun _ => false) (Law.Plain (fun _ => true) · 1) q d 0 ∧ ∀ enc, 𝒜.Meets Move.isOracle (Known Move.isOracle enc) q d h →
        B.Meets (fun _ => false) (Known (fun _ => true) fun x => enc (.oracle (.inl x))) q d 0
/-- **Chances by Born's rule.** The chance of a forgery for the shadow is the weight of the winning branches of the quantum run. The same holds for a solver
that gives a verdict, beside `H` and its private oracles. A verifier that calls `H` after a solver goes into `last`. -/
def Played : Prop := ∀ (Γ : Setting) (n : Numbers) C (𝒜 : Forger Γ) q d h, 𝒜.Caps Move.isOracle 1 q d h →
  (∀ M : Mixture (world Γ).env fun _ => true, advantage n C 𝒜.shadow = byBorn M (𝒜.inside (gameCode n C)) ()) ∧
  ∀ (U : PieceSet Γ.ρ) j (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P Prop) i,
    let L := solver n C U j pre last; let E := (World.romWith L.ν).env
    Tabled E (fun _ => true) ∧ ∀ M : Mixture E fun _ => true, Pr (circuitOf n C U j 𝒜 pre last i) = byBorn M (𝒜.through L) i
open JointTest.Quantum (lastPair lastCheck lastTarget) in
/-- **The forger and the solvers in `hardness` are such circuits.** The last steps of the forger, of the distinguishers for MLWE and grid MLWE, and of the solvers
for SelfTargetMSIS make 0, 4 and 3 calls. -/
def NamedCircuits : Prop := ∀ (Γ : Setting) (n : Numbers) C (U : PieceSet Γ.ρ) j (𝒜 : Forger Γ) q d h, Γ.ρ ∈ rows → Counts n 𝒜 q d h →
  let B := forger n C U j 𝒜.shadow
  keyOnly (shownDeal U) B = keyOnlyAt n C U j 𝒜 ∧ hardness U B = hardnessAt n C U j 𝒜 ∧ ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)),
    KeepsSlots n C U j 𝒜 q d h pre lastPair 0 ∧ KeepsSlots n C U j 𝒜 q d h pre lastCheck 4 ∧ KeepsSlots n C U j 𝒜 q d h pre lastTarget 3
open JointTest.Quantum (lastPair lastCheck lastTarget) in
/-- **The parts joined.** For a quantum adversary, the chance of a forgery by Born's rule is near the bound at the advantages of the named circuits,
which keep its slots and layers. These advantages are read on shadows. -/
def AllJoined : Prop := ∀ (Γ : Setting) (n : Numbers) C (U : PieceSet Γ.ρ) j (𝒜 : Forger Γ) q d h (M : Mixture (world Γ).env fun _ => true),
  Γ.Fits n → C ⊆ U.1 → Counts n 𝒜 q d h → let v := sharp q d h; let m := Γ.ρ.m
  let Bounded (x : ℝ) := Near (byBorn M (𝒜.inside (gameCode n C)) ()) (bound n v m x) (rootTerm n v m) (plainTerm n v m)
  Bounded (keyOnlyAt n C U j 𝒜) ∧ Bounded (hardnessAt n C U j 𝒜) ∧ ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)),
    KeepsSlots n C U j 𝒜 q d h pre lastPair 0 ∧ KeepsSlots n C U j 𝒜 q d h pre lastCheck 4 ∧ KeepsSlots n C U j 𝒜 q d h pre lastTarget 3

/-! ## Numbers -/
/-- **The terms in numbers**, for `2¹²⁸` queries in `2⁶⁴` layers, `2⁹⁶` classical calls and `2⁸⁰` steps. They are no security level. In this layer the key-only
term leads, since a search among the challenges of ML-DSA-65 has a chance near `2⁻³³` at these counts, by estimate. -/
def Sizes : Prop := ∀ (n : Numbers) (q d h m : ℕ), q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h ≤ 2 ^ 96 → n.qM ≤ 2 ^ 80 → m ≤ 7 → n.Qa ≤ 2 ^ 72 → n.L ≤ 2 ^ 16 →
  let v := sharp q d h
  rootTerm n v m ^ 2 ≤ 1 / 2 ^ 57 ∧ plainTerm n v m ≤ 1 / 2 ^ 123 ∧ JointTest.Quantum.clash (atCore n v) n.counts n.moves ≤ 1 / 2 ^ 182 ∧
    JointTest.Quantum.fresh (atCore n v) (n.figures m) n.counts n.moves ≤ 1 / 2 ^ 2896
/-- **The bound at the caps**, for the same counts and the figures of the proof. This is the term under the root in `Reaches`. -/
def ReadAtCaps : Prop := ∀ (n : Numbers) (q d h m : ℕ) (x : ℝ), n.AtCaps → q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h ≤ 2 ^ 96 → n.qM ≤ 2 ^ 80 → m ≤ 7 →
  0 ≤ x → 0 ≤ n.spill → let v := sharp q d h
  bound n v m x + plainTerm n v m ≤ 1 / 2 ^ 90 + 2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 1 / 2 ^ 181)
/-- **The root term `x` by depth.** Beside a term `b` under the root, the step adds `2 x √b + x²`. At `b = 2⁻³³` and `2⁶⁴` layers the cross term is at most `2⁻⁴⁴`, and at
`2⁹⁶` layers the square is at most `2⁻²⁵`. For seven hidden parties they are at least `2⁻⁴⁵` and `2⁻²⁶`. In `ReadAtCaps` the advantage has the factor `2^0.47 R`, which
`Crossed` in `Statement/AtCaps` counts. At `2⁹⁶` layers the estimate for the key-only term is near `1/2`, so the bound has no content there. At full depth the term passes 1 from `2¹²⁵` queries on for seven hidden parties and from `2¹²⁷` on for
any number, and `Reaches` then holds for no reason. -/
def Depths : Prop := ∀ (n : Numbers) (h : ℕ), let x (q d m : ℕ) := rootTerm n (sharp q d h) m
  (∀ q ≤ 2 ^ 128, ∀ m ≤ 7, (∀ d ≤ 2 ^ 64, ∀ b ≤ (1 : ℝ) / 2 ^ 33, 2 * x q d m * √b ≤ 1 / 2 ^ 44) ∧ ∀ d ≤ 2 ^ 96, x q d m ^ 2 ≤ 1 / 2 ^ 25) ∧
  1 / 2 ^ 45 ≤ 2 * x (2 ^ 128) (2 ^ 64) 7 * √(1 / 2 ^ 33) ∧ 1 / 2 ^ 26 ≤ x (2 ^ 128) (2 ^ 96) 7 ^ 2 ∧
  (∀ q ≥ 2 ^ 125, 1 ≤ x q q 7) ∧ ∀ q ≥ 2 ^ 127, ∀ m, 1 ≤ x q q m

end Glaze.Game.Quantum
