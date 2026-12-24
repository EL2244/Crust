import Graupel.Statement.Resharing.TrueShares
import Graupel.Witness.Resharing.Spec
/-! # Graupel across resharing: the test on the number of old signers is needed

A variant of the scheme drops the test that t or more old signers deal (R1). There one honest party deals alone, and the
lists give forty exact equations modulo 2 on the errors of the table, to an adversary with one corrupt party and one call
of the oracle. Against the real steps the same adversary gets no list. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {sized : Bool}

/-- The step of a machine that tests the number of old signers only if sized holds. -/
def loose (sized : Bool) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Steps E L kem.CT ((Output ⊕ Reply kem.CT) × Core E L) :=
  match action c x with
  | some (.start q) => if (∀ j ∈ q.signers, j.val < L.n q.old) ∧ (sized → L.t q.old ≤ #q.signers) ∧ q.old < q.new then
      (c.role q).elim (pure (.inr .refused, c)) fun me => Prod.map .inr id <$> greet c r q me else pure (.inr .refused, c)
  | _ => c.step r x
section
variable (F sized)
/-- The scheme with this step. -/
def variant : Scheme (types L kem.EK) Oracles Oracles.Ans := { scheme F with
  step _ r x _ m := onOracles <| (fun y => ((y.1.1, notes m.1.table.pk y.1.1), y.1.2, y.2, m.2.2)) <$>
    (loose sized m.1 r x).serve (answer F m.2.2 m.1.seat.2) m.2.1 }
/-- Static corruption, with no caps. -/
def uncapped : Model (variant F sized) := { tolerates c B := #B < c.T }
abbrev Prying (α : Type) := Prog (Move (variant F sized)) Move.Reply α
/-- As round, in the game of the variant. -/
def roundV (q : Request L) (x : Number → Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    List Number → Prying F sized (Number → Said kem.CT)
  | [] => pure fun _ => none
  | k :: l => do
    let y ← call (Move.step (S := variant F sized) (q.seat k) 0 (x k)); let r ← roundV q x l
    pure (update r k (y.map (·.1)))
/-- An honest coordinator of rounds 1 to 6. It keeps the input of the oracle for the weights, and the lists. -/
def listing (pub : Table × (Seat L → kem.EK)) (S : Finset Party) (r : L.Place) :
    Prying F sized ((Digest × ByParty Digest) × ByParty Values) := do
  let q := request F pub.1 S r
  let among (P : Number → Prop) := (univ.filter P).toList
  let all := among fun k => q.Old k ∨ q.New k; let old := among q.Old; let new := among q.New
  let y ← roundV F sized q (fun _ => .inl (.reshare ⟨pub.1.pk, committee 0⟩ (committee r) (.inr (S, q.handle)))) all
  let rid := F.hash (.inr (.run (F.hash (.inr (q.task fun r => F.hash (.inr (roster pub.2 r))))) fun k => nonceIn (y k)))
  let y ← roundV F sized q (fun me => .inr (.inr (.greetings (fun k => nonceIn (y k)) fun k => capsulesIn (y k) me))) all
  let y ← roundV F sized q (fun me => .inr (.inr (.tags fun k => tagsIn (y k) me))) old
  let y ← roundV F sized q (fun me => .inr (.inr (.points (fun j => pointsIn (y (oldNo j)) me.party) fun k => tagsIn (y k) me))) new
  let z := (rid, fun i => bytesIn (y (newNo i)))
  let y ← roundV F sized q (fun _ => .inr (.inr (.bytes fun i => bytesIn (y (newNo i))))) new
  let y ← roundV F sized q (fun me => .inr (.inr (.tags fun k => tagsIn (y k) me))) new
  pure (z, fun i => listIn (y (newNo i)))
def centred (w : Fin 40 → Vec 180 (Fin 256)) : Weights := fun l k => (w l k).val - 128
/-- Party 0 of a committee with threshold 2 deals alone. Its share is half the sum of the key and the share x of the
corrupt party 1. So twice the value of the lists at 0, less a known term, is the weighted sum of the errors plus an even
number. -/
def prying (r : L.Place) : Threshold.Adversary (variant F sized) (Option ((Digest × ByParty Digest) × (Fin 40 → ℤ))) := fun y => do
  let x := ((y.2 (0, 1)).bind (Core.held ·.1)).elim 0 (·.secrets.share)
  let (z, l) ← listing F sized y.1 {0} r
  let w ← call (Move.oracle (S := variant F sized) (Sum.inr z))
  let v := ∑ j with j.val < L.t r, basis point {j | j.val < L.t r} 0 j • (l j).getD 0
  pure (if (l 0).isSome then some (z, fun i => (2 * v i - listOf y.1.1 (centred w) (x, 0) i).valMinAbs % 2) else none)
/-- The key is protected, and the adversary names an input of the oracle for the weights with the parities of the forty
weighted sums of the errors, which are the phases of the encryptions of zero under the opening key. -/
def parities : Goal (variant F sized) (Option ((Digest × ByParty Digest) × (Fin 40 → ℤ))) := fun o g => o.elim (pure False) fun y =>
  (fun w => (uncapped F sized).Protects g.log true ⟨g.log.pub.1.pk, committee 0⟩ ∧ ∀ i,
    y.2 i = (listOf g.log.pub.1 (centred w) (opened (fun s => (g.state s).1) 0 {0, 1}, 0) i).valMinAbs % 2) <$> call (Sum.inr y.1)
end
/-- With the test the variant is the scheme. Without it the adversary wins unless the dealer's errors are long, and with it
the adversary loses. The claim does not say that no other adversary finds these parities. -/
def Leaks : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (r : L.Place), Fits {((0 : L.Place), (1 : Party))} →
  L.t 0 = 2 → Opened kem → 0 < r → variant F true = scheme F ∧
  let chance (sized : Bool) := (uncapped F sized).adv (.random Oracles.dist) {(0, 1)} (parities F sized) (prying F sized r)
  1 - 2 ^ (-1248 : ℝ) ≤ chance false ∧ chance true = 0
end Graupel.Reshare.Control
