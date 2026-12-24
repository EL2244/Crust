import Graupel.Statement.Liveness
import Graupel.Witness.Resharing.Spec
/-! # Graupel across resharing: a committee with corrupt members takes the key and signs

The programs below are adversaries of the real game. They move the dealer's key to a later committee, where the adversary
runs the corrupt members itself, by the honest code on the states that it is given. Then honest members of that committee
sign. The claims show that the verifier of ML-DSA-65 accepts their signature if an attempt is lucky and all builds form the same ciphertexts, with the specification's products, and that the rule on released messages decides in both directions, at the dealer's committee and at the later one. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (commitmentIn openerIn batchIn)
open Graupel.Live (Record firstRounds lastRound lucky)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {CT α β : Type}

/-! ## The set-up -/
abbrev Rings (L : Line) (kem : Kem) := (Seat L → kem.EK) × (Seat L → Ring kem)
abbrev Given' (L : Line) (kem : Kem) := Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT
def dealer : Prog Oracles Oracles.Ans Keys := keyGen.via fun z => call (Sum.inl z)
def shares (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) (i : Party) : RQ := ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k
variable (F) in
abbrev Conf := Config (scheme F)
variable (F C) in
def start (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) : Conf F :=
  ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, fun s => (cores F k.1 κ.table (shares κ a) s, k.2 s, k.1), ()⟩
def shown {ι : Type} (C : Finset ι) (f : ι → β) (i : ι) : Option β := if i ∈ C then some (f i) else none

/-! ## The move -/
/-- The step of a machine that the adversary runs itself, on the state that it holds. -/
def localStep (m : (scheme F).State) (x : Given' L kem) : Player F ((Output ⊕ Reply kem.CT) × (scheme F).State) :=
  ((fun y => (y.1.1, y.1.2, y.2, m.2.2)) <$> (m.1.step 0 x).serve (answer F m.2.2 m.1.seat.2) m.2.1).via
    fun z => call (Move.oracle (S := scheme F) z)
variable (F C) in
/-- Gives each participant of the list its input in run 0, and collects the replies. The adversary steps each corrupt
participant itself, on the states loc. -/
def roundL (q : Request L) (x : Number → Given' L kem) : (Seat L → (scheme F).State) → List Number →
    Player F ((Number → Said kem.CT) × (Seat L → (scheme F).State))
  | loc, [] => pure (fun _ => none, loc)
  | loc, k :: l => if q.seat k ∈ C then do
      let y ← localStep (loc (q.seat k)) (x k); let r ← roundL q x (update loc (q.seat k) y.2) l
      pure (update r.1 k (some y.1), r.2)
    else do
      let y ← call (Move.step (S := scheme F) (q.seat k) 0 (x k)); let r ← roundL q x loc l
      pure (update r.1 k (y.map (·.1)), r.2)
variable (F) in
/-- A state for a machine that the adversary does not hold. -/
def dflt (table : Table) : (scheme F).State :=
  (⟨((0 : L.Place), (0 : Party)), table, fun _ => 0, none, fun _ => .idle⟩,
    ⟨kem.keygen.support_nonempty.some.2, 0, fun _ => 0, fun _ _ => none, fun _ _ => 0⟩, fun _ => kem.keygen.support_nonempty.some.1)
variable (F C) in
/-- A whole resharing, where the adversary steps the corrupt participants itself, from the states loc. -/
def movingL (table : Table) (S : Finset Party) (r : L.Place) (change : Party → Values) (loc : Seat L → (scheme F).State) :
    Player F (Seat L → (scheme F).State) := do
  let q := request F table S r
  let among (P : Number → Prop) := (univ.filter P).toList
  let all := among fun k => q.Old k ∨ q.New k; let old := among q.Old; let new := among q.New
  let y ← roundL F C q (fun _ => .inl (.reshare ⟨table.pk, committee 0⟩ (committee r) (.inr (S, q.handle)))) loc all
  let y ← roundL F C q (fun me => .inr (.inr (.greetings (fun k => nonceIn (y.1 k)) fun k => capsulesIn (y.1 k) me))) y.2 all
  let y ← roundL F C q (fun me => .inr (.inr (.tags fun k => tagsIn (y.1 k) me))) y.2 old
  let y ← roundL F C q (fun me => .inr (.inr (.points (fun j => pointsIn (y.1 (oldNo j)) me.party) fun k => tagsIn (y.1 k) me)))
    y.2 new
  let y ← roundL F C q (fun _ => .inr (.inr (.bytes fun i => bytesIn (y.1 (newNo i))))) y.2 new
  let y ← roundL F C q (fun me => .inr (.inr (.tags fun k => tagsIn (y.1 k) me))) y.2 new
  (·.2) <$> roundL F C q (fun _ => .inr (.inr (.lists fun i => (listIn (y.1 (newNo i))).map (· + change i)))) y.2 new

/-! ## A request -/
/-- Gives machine s of the list its input x s in the run, and collects the replies. -/
def stepAt (run : ℕ) (x : Seat L → Given' L kem) : List (Seat L) → Player F (Seat L → Said kem.CT)
  | [] => pure fun _ => none
  | s :: l => do
    let y ← call (Move.step (S := scheme F) s run (x s)); let r ← stepAt run x l
    pure (update r s (y.map (·.1)))
/-- The machines of committee c with the parties of the list. -/
def seatsOf (c : L.Place) (l : List Party) : List (Seat L) := l.map (c, ·)
def outOf : Said CT → Option Output | some (.inl o) => some o | _ => none
/-- Steps B1 to B4 in run 1 at the signers, who are machines of committee c. -/
def prepareAt (c : L.Place) (t : Task) : Player F (Digest × Bodies) := do
  let l := seatsOf c t.signers.toList
  let r ← stepAt 1 (fun _ => .inl (.other (.inl (.inl t)))) l
  let r ← stepAt 1 (fun _ => .inr (.inl (.coinCommitments fun j => commitmentIn (outOf (r (c, j)))))) l
  let r ← stepAt 1 (fun _ => .inr (.inl (.coinOpeners fun j => openerIn (outOf (r (c, j)))))) l
  let x : Bodies := fun a => (∑ j, (((batchIn (outOf (r (c, j)))).2 a).map (·.2)).getD 0,
    fun j => ((batchIn (outOf (r (c, j)))).2 a).map (·.1))
  let _ ← stepAt 1 (fun _ => .inr (.inl (.bodies x))) l
  pure ((batchIn (outOf ((t.signers.toList.head?.map (c, ·)).bind r))).1, x)
/-- The request to the signers of committee c. -/
def requestAt (pk : PK) (c : L.Place) (t : Task) (rid : Digest) (I : Finset Attempt) (msg : Bytes) :
    Common.Threshold.Request (types L kem.EK) :=
  ⟨⟨pk, committee c⟩, t.signers.image (c, ·), msg, .inl (.inr (rid, I))⟩
/-- Prepares a batch, and sends the request (step W1) in run 2 to the parties of the list. -/
def requestedAt (pk : PK) (c : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) (l : List Party) :
    Player F ((Digest × Bodies) × (Seat L → Said kem.CT)) := do
  let b ← prepareAt c t
  (b, ·) <$> stepAt 2 (fun _ => .inl (.sign (requestAt pk c t b.1 I msg))) (seatsOf c l)
variable (F C) in
/-- The adversary moves the dealer's sharing from S to committee r, running the corrupt participants itself, then asks
the signers of l in committee r to sign the message, and then forges it. -/
def afterMove (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) (l : Finset Party) : Adversary F :=
  fun y => do
    let _ ← movingL F C y.1.1 S r 0 (fun s => (y.2 s).getD (dflt F y.1.1))
    let _ ← requestedAt (F := F) y.1.1.pk r t I msg l.toList; breaker F y.1.1.pk msg

/-! ## A signature -/
/-- A command or a message of the signing game, for the machines of committee c. -/
def raised (c : L.Place) : Command Graupel.types ⊕ Input → Given' L kem
  | .inl (.sign r) => .inl (.sign ⟨⟨r.share.key, committee c⟩, r.signers.image (c, ·), r.msg, .inl r.aux⟩)
  | .inl (.other x) => .inl (.other (.inl x))
  | .inl _ => .inl (.other (.inr (∅, 0)))
  | .inr x => .inr (.inl x)
variable (F) in
/-- A coordinator of the signing game talks to the machines of committee c. Run 0 is left to the move. -/
def carried (c : L.Place) (p : Graupel.Control.Player F.base (L.t c) (L.n c) α) : Player F α := p.via fun
  | .oracle z => call (Move.oracle (S := scheme F) (.inl z))
  | .step j run x => Option.map (fun y => let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o)) <$>
      call (Move.step (S := scheme F) (c, j) (run + 1) (raised c x))
  | .corrupt _ | .ideal .. => pure none
/-- The state of signing st with the keys k, and with run n + 1 as run n. -/
def lowered (k : Party → Key) (st : State E) : State E := ⟨{ st.secrets with keys := k }, fun n => st.run (n + 1), st.batch⟩
section
variable (F C) (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- The move, where the adversary runs the corrupt participants, and the first rounds of signing at committee r. -/
def movedFirst (y : (Table × (Seat L → kem.EK)) × (Seat L → Option (scheme F).State)) : Player F Record := do
  let _ ← movingL F C y.1.1 S r 0 fun s => (y.2 s).getD (dflt F y.1.1)
  carried F r (firstRounds F.base _ _ y.1.1.pk t I msg)
/-- Some candidate is a signature on the message that the verifier of ML-DSA-65 accepts under the dealer's key. -/
def deliveredAt : Goal (scheme F) (ByAttempt Sig) := fun σ g => Prog.via (fun z => call (Sum.inl z)) <|
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (σ a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 g.log.pub.1.pk msg)
/-- The chance that the coordinator gets a valid signature from committee r after the move. -/
def deliveryAfter : ℝ := (model F).adv (.random Oracles.dist) C (deliveredAt F msg) fun y =>
  movedFirst F C S r t I msg y >>= fun x => carried F r (lastRound F.base _ _ y.1.1.pk t x)
/-- The machines of committee r, as parties of the signing game. -/
def signersAt (w : Config (scheme F)) : Config (Graupel.scheme F.base (L.t r) (L.n r)) :=
  ⟨⟨w.log.pub.1, []⟩, fun j => (w.state (r, j)).1.held.elim ⟨⟨j, 0, 0, w.log.pub.1, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩
    (lowered (w.state (r, j)).2.1.held), ()⟩
/-- The set-up, the move and the first rounds of signing. -/
def openingAfter : Prog Oracles Oracles.Ans (Keys × Record × Conf F) := do
  let k ← (rings L kem).via (·.elim); let κ ← dealer; let a ← sample (unif _)
  (κ, ·) <$> (movedFirst F C S r t I msg ((κ.table, k.1), shown C (start F C k κ a).state)).serve (model F).answer (start F C k κ a)
/-- The chance that some attempt is lucky at committee r. -/
def luckAfter : ℝ := (Env.random Oracles.dist).Pr <| openingAfter F C S r t I msg >>= fun y =>
  ((fun ok => ∃ a, ok a) <$> each 56 (lucky F.base _ _ y.1 t y.2.1 (signersAt F r y.2.2))).via fun z => call (Sum.inl z)
end

/-! ## Claims -/
/-- The forger's signature does not count once all signers of the dealer's committee have released on one request. It
counts if one signer was not sent the request. -/
def CountsAt : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (t : Task)
  (I : Finset Attempt) (msg : Bytes), Fits C → Opened kem → L.t 0 ≤ #t.signers → (∀ j ∈ t.signers, j.val < L.n 0 ∧ (0, j) ∉ C) →
  I.Nonempty → (∀ a ∈ I, t.Has a) → (∀ table streams, E.passes (E.eval table streams)) →
  let A (l : Finset Party) : Adversary F := fun y => do
    let _ ← requestedAt (F := F) y.1.1.pk 0 t I msg l.toList; breaker F y.1.1.pk msg
  forge F .opened C (A t.signers) = 0 ∧ ∀ j ∈ t.signers, forge F .opened C (A (t.signers.erase j)) = 1
/-- Honest signers S of the dealer's committee move the key to committee r, which may have corrupt members. -/
structure FairL (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) : Prop where
  (fits : Fits C) (later : 0 < r) (many : L.t 0 ≤ #S) (old : ∀ j ∈ S, j.val < L.n 0 ∧ (0, j) ∉ C)
/-- After the move, t r or more honest members of committee r sign. The bound on old signers is that of Ends. -/
def Moved (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) : Prop :=
  FairL C S r ∧ #S ≤ 121 ∧ L.t r ≤ #t.signers ∧ (∀ i ∈ t.signers, i.val < L.n r ∧ (r, i) ∉ C) ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a
/-- The same rule at committee r, if it has fewer corrupt members than its threshold. The signature fails to count unless
the dealer's errors are long, since the move then may not end. -/
def CountsAfter : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C S r t I msg, Opened kem →
  Moved C S r t I → Tolerated C r → (∀ table streams, E.passes (E.eval table streams)) →
  1 - 2 ^ (-1248 : ℝ) ≤ (model F).adv (.random Oracles.dist) C (fun f g => (¬ ·) <$> goal F .opened f g)
      (afterMove F C S r t I msg t.signers) ∧
    ∀ j ∈ t.signers, forge F .opened C (afterMove F C S r t I msg (t.signers.erase j)) = 1
/-- A lucky run at committee r gives a valid signature under the dealer's key, unless the evaluator is wrong for the key or
the dealer's errors are long. Luck is that of the claim on an honest network, and all builds form the same ciphertexts, with the specification's products. -/
def DeliversAfter : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C S r t I msg (ε : ℝ),
  Opened kem → Moved C S r t I → 0 ≤ ε → E.Correct ε → E.Alike →
  luckAfter F C S r t I msg - (ε + 2 ^ (-193 : ℝ) + 2 ^ (-1248 : ℝ)) ≤ deliveryAfter F C S r t I msg
/-- For some evaluator that meets the hypothesis, and some KEM, hash and PRF, each such run gives a valid signature with
positive chance. The example is degenerate: it runs on the key 0 and the matrix 0, with a constant hash. -/
def DeliveredAfter : Prop := ∃ (E : Evaluator) (kem : Kem), E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧ Opened kem ∧ ∀ L : Line,
  ∃ F : Prims E L kem.CT, ∀ C S r t I msg, Moved C S r t I → 0 < luckAfter F C S r t I msg ∧ 0 < deliveryAfter F C S r t I msg
/-- The hypotheses can be met with t r - 1 corrupt members: three of five sign, and two are corrupt. -/
def MetAfter : Prop := ∃ (L : Line) (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt),
  Moved C S r t I ∧ 1 < L.t r ∧ #{j ∈ bad C r | j.val < L.n r} + 1 = L.t r
end Graupel.Reshare.Control
