import Shamir.Spec.Sanity
import Shamir.Spec.Simulator
/-!
# What the box, the channels, the streams and the collision finder do

Each statement fails if a definition of `Worlds.lean` gives the simulator more or the adversary less. The proofs are in `Shamir/Protocol/Pins.lean`.
-/
namespace Faest.Shamir
open Rep3 (K Program Party Output)
variable {n : Nat}

/-! ## The box -/

def Action.withInputs (x : Fin n → Input) : Action n → Action n | .join i ident _ => .join i ident (x i) | a => a

/-- The box waits for all honest members, takes their inputs, and runs once. -/
def BoxRunsOnce : Prop := ∀ (n : Nat) (corrupt : Members n) R (P : Program) coins S h o, boxOutput corrupt R P coins S h = some o →
  (∀ i, corrupt i = false → (joined h i).isSome) ∧ (∃ x, o = P.run (R.inputs P fun i => if corrupt i then x else inputOf h i) coins) ∧
  ∀ later, boxOutput corrupt R P coins S (h ++ later) = some o

/-- The corrupt inputs do not depend on the honest ones, and the messages depend on them only through what the box leaks. -/
def SimulatorIsBlind : Prop := ∀ (n : Nat) (corrupt : Members n) (R : Roles n) (P : Program) coins S h (x : Fin n → Input),
  let g := h.map (Action.withInputs x)
  let box := boxOutput corrupt R P coins S
  ((∀ u v : Fin n → Input, (∀ i, corrupt i → u i = v i) → P.run (R.inputs P u) coins = P.run (R.inputs P v) coins) → box g = box h) ∧
  ((box g).map (R.only corrupt) = (box h).map (R.only corrupt) →
    (ideal corrupt R P coins S g).messages = (ideal corrupt R P coins S h).messages)

/-- A set of members gets the opened values and exactly its own private bits. -/
def OutputsArePrivate : Prop := ∀ (n : Nat) (R : Roles n) (Q : Members n) (o : Output) a b, (R.only Q o).opened = o.opened ∧
  ((R.only Q o).given a).getD b false = if Q (R.receiver a b) then (o.given a).getD b false else false

/-! ## The channels -/

/-- A member gets what a corrupt member sends. Nobody can send in the name of an honest member. -/
def ChannelsDeliver : Prop := ∀ (n : Nat) (corrupt : Members n) (i c : Fin n) (m : Msg), corrupt i = false →
  (viewAfter corrupt (fun _ _ _ => .round (fun _ => none) (· = c) fun got => .done (got c)) [.join i [] fun _ => [], .send c i m]).status i =
    if corrupt c then .output m else .waiting

/-! ## Leaks -/

/-- Member 0 sends j the bit g x r j, where x is its input in slot a and r is the first bit of the stream s. -/
def tell (a : Party) (s : StreamId 3) (g : Bool → Bool → Fin 3 → Bool) : Protocol 3 := fun i _ input τ =>
  .round (fun j => if i = 0 ∧ j ≠ 0 then some [.ofBool (g ((input a).getD 0 false) (τ s 0) j)] else none) (fun j => j = 0 ∧ i ≠ 0)
    fun _ => .done ⟨[], fun _ => []⟩

def slotProgram (a : Party) : Program := ⟨fun a' => if a' = a then 1 else 0, 0, fun _ _ => ⟨[], fun _ => []⟩⟩

def Loses (Φ : Frame 3) (π : Protocol 3) (P : Program) : Prop := ∀ sim (ε : Rat), NoCollisions Φ sim → Φ.Realises π P sim ε → 1 / 2 ≤ ε
def Wins (Φ : Frame 3) (π : Protocol 3) (P : Program) : Prop := ∃ sim, NoCollisions Φ sim ∧ Φ.Realises π P sim 0

def EverySlotIsSecret : Prop := ∀ (Φ : Frame 3) a, 1 ≤ Φ.d → Loses Φ (tell a (.own 0) fun x _ _ => x) (slotProgram a)

/-- Member 1 is sent the input under a mask. This is safe only if member 1 does not hold the stream. -/
def MasksMustBeHidden : Prop := ∀ (Φ : Frame 3) a, Φ.d = 1 →
  let masked (s : StreamId 3) := tell a s fun x r j => j = 1 && (x ^^ r)
  (∀ s ∈ [.share 0 1, .share 1 0, .pad 0 1, .pad 1 0, .group 3], Loses Φ (masked s) (slotProgram a)) ∧
  ∀ s ∈ [.own 0, .share 0 2, .pad 2 0, .group 5], s ∈ Φ.ids → 0 < Φ.length → Wins Φ (masked s) (slotProgram a)

/-- A secret that is split between two members is safe against one corruption, and not against two. -/
def CorruptionsCount : Prop := ∀ (Φ : Frame 3) a,
  let split := tell a (.own 0) fun x r j => (j = 2 && x) ^^ r
  (Φ.d = 2 → Loses Φ split (slotProgram a)) ∧ (Φ.d = 1 → .own 0 ∈ Φ.ids → 0 < Φ.length → Wins Φ split (slotProgram a))

/-- A coin for one member. -/
def privateCoin : Program := ⟨fun _ => 0, 1, fun _ c => ⟨[], fun a => if a = 0 then [c.getLsbD 0] else []⟩⟩

/-- Member 0 draws the coin and tells everyone. -/
def shout : Protocol 3 := fun i _ _ τ =>
  .round (fun j => if i = 0 ∧ j ≠ 0 then some [.ofBool (τ (.own 0) 0)] else none) (fun j => j = 0 ∧ i ≠ 0)
    fun _ => .done ⟨[], fun a => if a = 0 then [i = 0 && τ (.own i) 0] else []⟩

def PrivateOutputLeakLoses : Prop := ∀ Φ : Frame 3, 1 ≤ Φ.d → Φ.roles.receiver 0 0 = 0 → Loses Φ shout privateCoin

/-! ## The collision finder of Secure -/

/-- It returns nothing, or what two honest members have published at a comparison. -/
def FinderReturnsPublished : Prop := ∀ (n : Nat) (G : Committee n) inputs choice (E : Setting n) σ h (out : Output),
  let F : Full G := ⟨E.corrupt, (choice (identOf E.corrupt h) : Choice n).path inputs out.opened, streamsAfter E G.ids σ h, fun _ _ => [], sentOf h, out⟩
  let x := (simulator G inputs choice E σ).pair h (some out)
  x = ([], []) ∨ ∃ r i j, (F.op r matches .compare) ∧ E.corrupt i = false ∧ E.corrupt j = false ∧
    x = ((F.state r i).published, (F.state r j).published)

/-- It finds nothing if the corrupt members send only zeros after the set-up, whoever they are and whatever the hash is. -/
def ZerosNeverClash : Prop := ∀ (n : Nat) (G : Committee n) inputs choice (E : Setting n) σ h out,
  (∀ c i, ∀ m ∈ sentOf h c i, ∀ y ∈ m, y = 0) → (simulator G inputs choice E σ).pair h out = ([], [])

end Faest.Shamir
