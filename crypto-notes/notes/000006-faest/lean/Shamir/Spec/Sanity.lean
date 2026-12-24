import Shamir.Spec.Settings
/-!
# The hypotheses of `Secure` can be met, and its game has teeth
-/
namespace Faest.Shamir
open Rep3 (K Program Listing Party Output)
variable {n : Nat}

/-! ## An example -/

/-- The product of two input bits, opened to all. -/
def andProgram : Program := ⟨fun a => if a = 2 then 0 else 1, 0, fun x _ => ⟨[(x 0).getLsbD 0 && (x 1).getLsbD 0], fun _ => []⟩⟩

def andListing : Listing :=
  .step (.layer [{ name := [], field := .F2, x := (·.val (.input 0 0)), y := (·.val (.input 1 0)) }]) fun _ =>
  .step .check fun _ => .step (.opening [(·.val (.result []))]) fun _ => .done

def ExampleValid : Prop := ∀ (n : Nat) (G : Committee n) king via parts, G.scheme.Laws →
  Choice.Valid ⟨andListing, plainSettings G.scheme king via parts 2 1023⟩ G andProgram (2 ^ 19 * (G.ν + 2) ^ 2)

/-! ## Streams and channels -/

/-- The bits of the streams are distinct bits of the string, so a uniform string gives uniform streams. -/
def StreamsUniform : Prop := ∀ (n B : Nat) (ids : List (StreamId n)),
  (∀ σ σ' s k, cut ids B (σ ^^^ σ') s k = (cut ids B σ s k ^^ cut ids B σ' s k)) ∧
  ∀ τ : Streams n, ∃ σ, ∀ s ∈ ids, ∀ k, k < B → cut ids B σ s k = τ s k

/-- The adversary reads a message to a corrupt member, and only the length of one to an honest member. -/
def ChannelsHide : Prop := ∀ (n : Nat) (corrupt : Members n) (i j : Fin n) (m m' : Msg), corrupt i = false →
  let seen (m : Msg) := (viewAfter (α := Unit) corrupt (fun _ _ _ => .round (fun k => if k = j then some m else none) (fun _ => false) fun _ => .stop)
    [.join i [] fun _ => []]).messages i j
  seen m = seen m' ↔ if corrupt j then m = m' else m.length = m'.length

/-! ## Broken protocols -/

/-- The finder of this simulator never succeeds. -/
def NoCollisions (Φ : Frame n) (sim : Setting n → Streams n → Simulator n) : Prop :=
  ∀ E σ h out, let x := (sim E σ).pair h out; x.1 = x.2 ∨ Φ.hash x.1 ≠ Φ.hash x.2

/-- One secret bit, and no output. -/
def secretProgram : Program := ⟨fun a => if a = 0 then 1 else 0, 0, fun _ _ => ⟨[], fun _ => []⟩⟩

/-- Each member sends the first bit of its input to all others. -/
def leaky : Protocol 3 := fun i _ input _ =>
  .round (fun j => if j = i then none else some [.ofBool ((input 0).getD 0 false)]) (· ≠ i) fun _ => .done ⟨[], fun _ => []⟩

/-- With one corruption, no simulator hides the leak. -/
def LeakyLoses : Prop := ∀ (Φ : Frame 3) sim (ε : Rat), 1 ≤ Φ.d → NoCollisions Φ sim → Φ.Realises leaky secretProgram sim ε → 1 / 2 ≤ ε

/-- With no corruption, the channels hide it. -/
def LeakyWinsUncorrupted : Prop := ∀ Φ : Frame 3, Φ.d = 0 → ∃ sim, NoCollisions Φ sim ∧ Φ.Realises leaky secretProgram sim 0

/-- A protocol that outputs 0 does not realise a program that opens 1. -/
def WrongOutputLoses : Prop := ∀ (Φ : Frame 2) sim (ε : Rat), NoCollisions Φ sim →
  Φ.Realises (fun _ _ _ _ => .done ⟨[false], fun _ => []⟩) ⟨fun _ => 0, 0, fun _ _ => ⟨[true], fun _ => []⟩⟩ sim ε → 1 ≤ ε

/-- The collision term counts exactly the pairs that differ and have one hash. -/
def CollisionsCount : Prop := ∀ (n : Nat) (Φ : Frame n) (P : Program) (sim : Streams n → Simulator n) corrupt Z (x y : Msg),
  (∀ σ h out, (sim σ).pair h out = (x, y)) → Φ.collisionProb P sim corrupt Z = if x ≠ y ∧ Φ.hash x = Φ.hash y then 1 else 0

end Faest.Shamir
