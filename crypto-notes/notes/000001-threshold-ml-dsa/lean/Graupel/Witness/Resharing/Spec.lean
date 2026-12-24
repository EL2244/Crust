import Graupel.Statement.Resharing.Claim
import Graupel.Witness.RunSpec
/-! # Graupel across resharing: the game can be played and won

The programs below are adversaries of the real game. One is an honest coordinator of a resharing, which may also change
one list. The other is the forger with unbounded time. The claims show that honest parties complete all seven rounds and
keep the key, that the test on the lists refuses a changed list, and that the goal of the game can be reached. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT)

abbrev Player (α : Type) := Prog (Move (scheme F)) Move.Reply α
abbrev Said (CT : Type) := Option (Output ⊕ Reply CT)
/-- Gives each participant of the list its input in run 0, and collects the replies. -/
def round (q : Request L) (x : Number → Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    List Number → Player F (Number → Said kem.CT)
  | [] => pure fun _ => none
  | k :: l => do
    let y ← call (Move.step (S := scheme F) (q.seat k) 0 (x k)); let r ← round q x l
    pure (update r k (y.map (·.1)))
/-- The content of a reply of each kind, or nothing if the reply has another kind. -/
def nonceIn : Said CT → Option Digest | some (.inr (.greeting u _)) => some u | _ => none
def capsulesIn : Said CT → Number → Option CT | some (.inr (.greeting _ c)) => c | _ => fun _ => none
def tagsIn : Said CT → Number → Option Key | some (.inr (.tags t)) | some (.inr (.points _ t)) => t | _ => fun _ => none
def pointsIn : Said CT → ByParty Point | some (.inr (.points x _)) => x | _ => fun _ => none
def bytesIn : Said CT → Option Digest | some (.inr (.bytes b)) => some b | _ => none
def listIn : Said CT → Option Values | some (.inr (.list v)) => some v | _ => none
/-- The request to move the dealer's sharing from the signers S to committee r. -/
def request (table : Table) (S : Finset Party) (r : L.Place) : Request L := ⟨0, first F table, S, r⟩
/-- A whole resharing, where the coordinator adds change i to the list of new party i. -/
def moving (table : Table) (S : Finset Party) (r : L.Place) (change : Party → Values) : Player F Unit := do
  let q := request F table S r
  let among (P : Number → Prop) := (univ.filter P).toList
  let all := among fun k => q.Old k ∨ q.New k; let old := among q.Old; let new := among q.New
  let y ← round F q (fun _ => .inl (.reshare ⟨table.pk, committee 0⟩ (committee r) (.inr (S, q.handle)))) all
  let y ← round F q (fun me => .inr (.inr (.greetings (fun k => nonceIn (y k)) fun k => capsulesIn (y k) me))) all
  let y ← round F q (fun me => .inr (.inr (.tags fun k => tagsIn (y k) me))) old
  let y ← round F q (fun me => .inr (.inr (.points (fun j => pointsIn (y (oldNo j)) me.party) fun k => tagsIn (y k) me))) new
  let y ← round F q (fun _ => .inr (.inr (.bytes fun i => bytesIn (y (newNo i))))) new
  let y ← round F q (fun me => .inr (.inr (.tags fun k => tagsIn (y k) me))) new
  let _ ← round F q (fun _ => .inr (.inr (.lists fun i => (listIn (y (newNo i))).map (· + change i)))) new

/-! ## Claims -/
/-- Decapsulation returns the key of each capsule. -/
def Opened (kem : Kem) : Prop := ∀ k ∈ kem.keygen.support, ∀ c, kem.decaps k.2 (kem.encaps k.1 c).1 = (kem.encaps k.1 c).2
/-- One statement for each move from honest signers of committee 0 to a committee of honest parties. -/
def Honestly (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT),
    Finset (Seat L) → Moment → Finset Party → L.Place → Prop) : Prop :=
  ∀ E L kem F C moment S r, Fits C → Opened kem → 0 < r → L.t 0 ≤ #S → (∀ j ∈ S, j.val < L.n 0 ∧ (0, j) ∉ C) →
    (∀ i : Party, i.val < L.n r → (r, i) ∉ C) → p E L kem F C moment S r
/-- The share that a machine holds. -/
def share (g : Config (scheme F)) (s : Seat L) : Option RQ := (Core.held (g.state s).1).map (·.secrets.share)
/-- Each new party noted the key and holds a share under one name, the new committee is on the key's line, and each set
of t r or more new parties holds the secret that the old signers hold. -/
def moved (S : Finset Party) (r : L.Place) : Goal (scheme F) Unit := fun _ g =>
  let pk := g.log.pub.1.pk
  pure ((∃ name, ∀ i : Party, i.val < L.n r →
      g.log.Noted (r, i) 0 (.key pk) ∧ (Core.held (g.state (r, i)).1).map (·.secrets.handle) = some name) ∧
    (model F).Line g.log true ⟨pk, committee 0⟩ ⟨pk, committee r⟩ ∧
    ∀ P : Finset Party, L.t r ≤ #P → (∀ i ∈ P, i.val < L.n r) →
      ∑ i ∈ P, lagrange P i • (share F g (r, i)).getD 0 = ∑ j ∈ S, lagrange S j • (share F g (0, j)).getD 0)
/-- An honest resharing ends at all new parties, unless the dealer's encryptions of zero have long errors. This holds for
each PRF, so it is stated for 121 signers at most: the blinds of more signers can pass 2 ^ 85 at their largest. -/
def Ends : Prop := Honestly fun _ _ _ F C moment S r => #S ≤ 121 →
  1 - 2 ^ (-1248 : ℝ) ≤ (model F).adv (.random Oracles.dist) C (moved F S r) fun y => moving F y.1.1 S r 0
/-- If the new committee is larger than its threshold, and the list of a party above the first t r is changed, then no new
party stores a share. -/
def Refuses : Prop := Honestly fun _ L _ F C moment S r => ∀ (i : Party) (v : Values), L.t r ≤ i.val → i.val < L.n r → v ≠ 0 →
  (model F).adv (.random Oracles.dist) C (fun _ g => pure (∃ i : Party, (share F g (r, i)).isSome))
    (fun y => moving F y.1.1 S r (Pi.single i v)) = 0
/-- The forger of the claim on signing: it finds a short vector by search, and signs with the nonce 0. -/
def breaker (pk : PK) (msg : Bytes) : Player F (Forgery (types L kem.EK)) :=
  let H (x : Bytes) : Player F Out := call (Move.oracle (S := scheme F) (Sum.inl (Oracle.H x)))
  do let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
     pure ⟨⟨pk, committee 0⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pk)), fun _ => false⟩⟩
/-- The forger wins for sure, with no message to any party, and after a resharing. -/
def Won : Prop := Honestly fun _ _ _ F C moment S r => ∀ msg,
  forge F moment C (fun y => breaker F y.1.1.pk msg) = 1 ∧
  forge F moment C (fun y => do moving F y.1.1 S r 0; breaker F y.1.1.pk msg) = 1
/-- The hypotheses of these claims can be met: two of three parties move the key to three of five, with one corrupt party
in the first committee. -/
def Met : Prop := ∃ (L : Line) (kem : Kem) (C : Finset (Seat L)) (S : Finset Party) (r : L.Place), C.Nonempty ∧ Fits C ∧
  Opened kem ∧ 0 < r ∧ L.t 0 ≤ #S ∧ (∀ j ∈ S, j.val < L.n 0 ∧ (0, j) ∉ C) ∧ (∀ i : Party, i.val < L.n r → (r, i) ∉ C) ∧ L.t r < L.n r
end Graupel.Reshare.Control
