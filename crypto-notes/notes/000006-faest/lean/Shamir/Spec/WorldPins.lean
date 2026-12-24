import Shamir.Spec.Pins
import Shamir.Spec.Completeness
import Shamir.Spec.Polynomials
/-!
# The power of the adversary over channels, seeds and stops

The proofs are in `Shamir/Protocol/WorldPins.lean`.
-/
namespace Faest.Shamir
open Rep3 (K Program Output Status)
variable {n : Nat} {α : Type}

/-! ## The channels -/

/-- Wait for k messages from c, and output them after those in heard. -/
def listen (c : Fin n) : (k : Nat) → (heard : List Msg) → Proc n (List Msg)
  | 0, heard => .done heard
  | k + 1, heard => .round (fun _ => none) (· = c) fun got => listen c k (heard ++ [got c])

/-- Send j these messages, and wait for j only after the last. -/
def speak (j : Fin n) : List Msg → Proc n (List Msg)
  | [] => .stop
  | m :: rest => .round (fun k => if k = j then some m else none) (fun k => rest.isEmpty && k = j) fun _ => speak j rest

/-- After any actions, a member has all that a corrupt member has sent to it, in order, and nothing that it has sent to others. -/
def CorruptMembersSendFreely : Prop := ∀ (n : Nat) (corrupt : Members n) (i c : Fin n) k h, corrupt i = false → corrupt c →
  (viewAfter corrupt (fun _ _ _ => listen c k []) h).status i =
    if (joined h i).isSome ∧ k ≤ (queue h c i).length then .output ((queue h c i).take k) else .waiting

/-- A corrupt member reads all that is sent to it before it sends anything. -/
def CorruptMembersRush : Prop := ∀ (n : Nat) (corrupt : Members n) (i c : Fin n) (l : List Msg), corrupt i = false → corrupt c →
  (viewAfter corrupt (fun _ _ _ => speak c l) [.join i [] fun _ => []]).messages i c = l

/-- Between honest members, each delivery brings the next message, and nothing arrives without one. -/
def DeliveryIsScheduled : Prop := ∀ (n : Nat) (corrupt : Members n) (i j : Fin n) (l : List Msg) k r,
  corrupt i = false → corrupt j = false → i ≠ j →
  (viewAfter corrupt (fun a _ _ => if a = i then speak j l else listen i k [])
    (.join i [] (fun _ => []) :: .join j [] (fun _ => []) :: List.replicate r (.deliver i j))).status j =
    if k ≤ r ∧ k ≤ l.length then .output (l.take k) else .waiting

/-! ## Streams -/

def HiddenMeansNotHeld : Prop := ∀ (n : Nat) (corrupt : Members n) s, hidden corrupt s ↔ ∀ i, corrupt i → s.heldBy i = false

/-- A corrupt holder of a stream chooses its value at each honest holder. -/
def SeedsMayDiffer : Prop := ∀ a b : Bool,
  let E : Setting 3 := ⟨(· = 1), fun _ _ => (0, 0), fun _ seed _ => seed.1.bit⟩
  let v := E.real (fun _ _ _ τ => .done ⟨[τ (.group 7) 0], fun _ => []⟩) [.group 7] (fun _ _ => false)
    [.join 0 [] fun _ => [], .join 2 [] fun _ => [], .send 1 0 [.ofBool a, 0], .send 1 2 [.ofBool b, 0], .deliver 0 2, .deliver 2 0,
     .send 1 0 [], .send 1 2 [], .deliver 0 2, .deliver 2 0]
  let read (i : Fin 3) : Bits := match v.status i with | .output o => o.opened | _ => []
  read 0 = [a] ∧ read 2 = [b]

/-! ## Outputs and stops -/

def progress : Status α → Status Unit | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()

/-- In the ideal world a member outputs only its part of what the box has computed. -/
def OutputsComeFromTheBox : Prop := ∀ (n : Nat) (corrupt : Members n) R (P : Program) coins S h i o,
  (ideal corrupt R P coins S h).status i = .output o → ∃ r, boxOutput corrupt R P coins S h = some r ∧ o = R.only (· = i) r

/-- Who waits, stops or finishes depends on the honest inputs and the coins only through what the box leaks, and so do the messages. -/
def StopsAreBlind : Prop := ∀ (n : Nat) (corrupt : Members n) (R : Roles n) (P : Program) coins coins' S h (x : Fin n → Input),
  let g := h.map (Action.withInputs x)
  (boxOutput corrupt R P coins' S g).map (R.only corrupt) = (boxOutput corrupt R P coins S h).map (R.only corrupt) →
    (ideal corrupt R P coins' S g).messages = (ideal corrupt R P coins S h).messages ∧
    ∀ i, progress ((ideal corrupt R P coins' S g).status i) = progress ((ideal corrupt R P coins S h).status i)

/-- The members stop if their input is 1, and otherwise wait for ever. -/
def sulk : Protocol 3 := fun i _ input _ =>
  if (input 0).getD 0 false then .stop else .round (fun _ => none) (· = i) fun _ => .stop

def StopLeakLoses : Prop := ∀ Φ : Frame 3, 1 ≤ Φ.d → Loses Φ sulk secretProgram

/-! ## The hypotheses of Finishes and RarelyStops -/

def FairRunsExist : Prop := ∀ (n : Nat) ident (input : Fin n → Input) N, ∃ h, Fair ident input N h

/-- With five members the example has one check, so it stops with probability below 2^-63. -/
def ExampleRarelyStops : Prop := ∀ via parts branch, andListing.Branch branch →
  let w := stopWeight ((plainSettings (shamir 5) 0 via parts 2 1023).path andProgram.inputs branch)
  2 ^ 64 ≤ w ∧ w < 2 ^ 65

end Faest.Shamir
