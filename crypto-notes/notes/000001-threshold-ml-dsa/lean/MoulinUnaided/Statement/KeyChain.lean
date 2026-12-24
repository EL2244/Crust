import MoulinUnaided.Statement.WireKeys
/-! # Keys from a KEM, and stored keys from the PRF, for any program that reads streams

A program `D` reads streams under handles. The key of a pair is the sum of the PRF under two encapsulated secrets, on a context that
holds its *origin* (the task and the pair), the direction and both ciphertexts. The stored key is the PRF under that key, at a
label that names the session. The adversary inside `D` starts each exchange as the game goes. It gives a session one unused
encapsulation to each party, or the two that serve another session of the same origin, so one key may have several names.

*A run counts as lost* if a handle has no key, since no party takes part in a session before its exchanges, or if two handles read
one input under one key. No term prices the second event, which the user of the claim must show to be a collision of its hash.
*Left out:* an active network in the exchange. Both ciphertexts are delivered as sent, so no key of an honest pair meets a
ciphertext of the adversary, and the claim does not show what the second encapsulation protects. Both parties hold the key
that the two decapsulations give, where each party of the protocol uses its own secret for one half. The two differ only on a
failure, and no claim takes that step. The KEM calls no oracle, and its input checks are left out.
*Counts.* The encapsulations are laid out by host before the game, and each solver draws all of them at the start. The bound has
one term for IND-CCA and one failure for each of them, used or not, the chance that two of them to one host are equal, and three
terms for the PRF under many keys, whose keys `Counts` counts. -/
noncomputable section
namespace MoulinUnaided.KeyChain
open Classical Common Common.Channels Finset Function

/-- The handles, the sessions of pairs, their origins, the parties and the labels of stored keys. A handle names a session, and
whether it takes the stored key. -/
structure Plan : Type 1 where
  (H S Org Id Lab : Type) (root : H → Option (S × Bool)) (origin : S → Org) (ends : Org → Id × Id) (label : S → Lab)
variable {O K₀ K X Y Z α : Type} {RO : O → Type} (π : Plan) (κ : Capsule K₀) (σ : Slots)
/-- What the adversary may ask: the public side of the exchange, or the start of an exchange for a session on two slots. -/
abbrev Asks (Z : Type) := Public κ σ Z ⊕ π.S × Fin σ.n × Fin σ.n
abbrev Asks.Ans (Z K : Type) : Asks π κ σ Z → Type := Two (Public.Ans κ σ K) fun _ => Unit
abbrev Reader (O : Type) (RO : O → Type) (Z K X Y : Type) := Prog ((O ⊕ Asks π κ σ Z) ⊕ π.H × X) (Two (Two RO (Asks.Ans π κ σ Z K)) fun _ => Y) Prop
/-- A stream under the key of a session on its two slots, or under the stored key. -/
abbrev Use (X : Type) := (π.S × Fin σ.n × Fin σ.n) × Bool × X
abbrev Gated (O : Type) (RO : O → Type) (Z K X Y : Type) := Prog ((O ⊕ Public κ σ Z) ⊕ Use π σ X) (Two (Two RO (Public.Ans κ σ K)) fun _ => Y)
/-- A key is named by its first slot, and a stored key also by its label. -/
abbrev Key := Fin σ.n × Option π.Lab
/-- The slots of each session, the handle that read each input under each key, and whether the run is lost. -/
structure Kept (X : Type) where (slots : π.S → Option (Fin σ.n × Fin σ.n)) (read : Key π σ × X → Option π.H) (lost : Prop)
variable {π κ σ} (party : Fin σ.U → π.Id) [Inhabited Y]
/-- The session has no slots yet, the slots go to its two parties, and each other session has the same origin and slots, or shares no slot with it. -/
def Free (T : π.S → Option (Fin σ.n × Fin σ.n)) (s : π.S) (a b : Fin σ.n) : Prop := T s = none ∧ σ.host a ≠ σ.host b ∧
  (party (σ.host a), party (σ.host b)) = π.ends (π.origin s) ∧
  ∀ s', ∀ p ∈ T s', π.origin s' = π.origin s ∧ p = (a, b) ∨ a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2
def gate : (y : (O ⊕ Asks π κ σ Z) ⊕ π.H × X) → Kept π σ X →
    Gated π κ σ O RO Z K X Y (Two (Two RO (Asks.Ans π κ σ Z K)) (fun _ => Y) y × Kept π σ X)
  | .inl (.inl y), T => .ask (.inl (.inl y)) fun r => .ret (r, T)
  | .inl (.inr (.inl y)), T => .ask (.inl (.inr y)) fun r => .ret (r, T)
  | .inl (.inr (.inr (s, a, b))), T => pure ((), if Free party T.slots s a b then { T with slots := update T.slots s (a, b) } else T)
  | .inr (h, x), T => match (π.root h).bind fun k => (T.slots k.1).map (k, ·) with
    | some (k, p) => let key : Key π σ := (p.1, if k.2 then some (π.label k.1) else none)
      if ∀ h' ∈ T.read (key, x), h' = h then .ask (.inr ((k.1, p), k.2, x)) fun y => .ret (y, { T with read := update T.read (key, x) h })
      else pure (default, { T with lost := True })
    | none => pure (default, { T with lost := True })
/-- The program wins only if the run is not lost. -/
def gated (D : Reader π κ σ O RO Z K X Y) : Gated π κ σ O RO Z K X Y Prop :=
  (fun r => r.1 ∧ ¬ r.2.lost) <$> D.serve (gate party) ⟨fun _ => none, fun _ => none, False⟩
/-- The contexts of the PRF under an encapsulated secret: one that names a corrupt sender, with the host and the ciphertext, or an
origin with the direction and both ciphertexts. The type keeps the two kinds apart, and the specification's input has no such mark. -/
abbrev Context (π : Plan) (κ : Capsule K₀) (σ : Slots) (Z : Type) := Z × Fin σ.U × κ.CT ⊕ π.Org × Bool × κ.CT × κ.CT
variable [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (D : Reader π κ σ O RO Z K X Y)
/-- **The real keys.** -/
def network : Network κ σ O RO (Context π κ σ Z) K := fun ek => (gated party D).via fun
  | .inl (.inl y) => .ask (.inl y) .ret
  | .inl (.inr .keys) => pure ek
  | .inl (.inr (.send a)) => .ask (.inr (.send a)) .ret
  | .inl (.inr (.half j c z)) => .ask (.inr (.half j c (.inl (z, j, c)))) .ret
  | .inr ((s, a, b), stored, x) => .ask (.inr (.send a)) fun c => .ask (.inr (.send b)) fun c' =>
      .ask (.inr (.half (σ.host a) c (.inr (π.origin s, false, c, c')))) fun k =>
      .ask (.inr (.half (σ.host b) c' (.inr (π.origin s, true, c, c')))) fun k' =>
        .ret (F (if stored then (F (k + k') (.inr (π.label s))).2 else k + k') (.inl x)).1
def chance (E : Env O RO) : ℝ := E.Pr (realKeys F₀ (network party F D))

/-! ## The solvers -/
/-- The public side of the ideal exchange on the drawn keys and ciphertexts `w`. -/
def publicSide {Q : Type} {R : Q → Type} (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : Public κ σ Z) →
    Origins κ σ (Context π κ σ Z) K → Prog Q R (Public.Ans κ σ K y × Origins κ σ (Context π κ σ Z) K)
  | .keys, T => pure (fun j => (w.1 j).1, T)
  | .send a, T => pure ((w.2 a).1, T)
  | .half j c z, T => byOrigin F₀ (fun a => (w.2 a).1) (fun j => (w.1 j).2) (.inr (.half j c (.inl (z, j, c)))) T
def siding {Q : Type} {R : Q → Type} (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : (O ⊕ Public κ σ Z) ⊕ Q) →
    Origins κ σ (Context π κ σ Z) K → Prog (O ⊕ Q) (Two RO R) (Two (Two RO (Public.Ans κ σ K)) R y × Origins κ σ (Context π κ σ Z) K)
  | .inl (.inl y), T => .ask (.inl y) fun r => .ret (r, T)
  | .inl (.inr y), T => publicSide F₀ w y T
  | .inr y, T => .ask (.inr y) fun r => .ret (r, T)
/-- The program runs that public side itself. -/
def sided {Q : Type} {R : Q → Type} (p : Prog ((O ⊕ Public κ σ Z) ⊕ Q) (Two (Two RO (Public.Ans κ σ K)) R) α) : Prog (O ⊕ Q) (Two RO R) α := do
  Prod.fst <$> p.serve (siding F₀ (← sample drawAll)) fun _ => none
/-- The solver for the keys of sessions, each named by its first slot. It derives the stored keys by the challenge. -/
def toSession : Prog (O ⊕ Fin σ.n × (X ⊕ π.Lab)) (Two RO fun _ => Y × K) Prop := (sided F₀ (gated party D)).via fun
  | .inl y => .ask (.inl y) .ret
  | .inr ((_, a, _), false, x) => .ask (.inr (a, .inl x)) fun r => .ret r.1
  | .inr ((s, a, _), true, x) => .ask (.inr (a, .inr (π.label s))) fun r => .ret (F r.2 (.inl x)).1
/-- The solver for the stored keys. It draws the streams under keys of sessions itself. -/
def toStored : Prog (O ⊕ (Fin σ.n × π.Lab) × (X ⊕ π.Lab)) (Two RO fun _ => Y × K) Prop := aside (fun _ : Fin σ.n × X => unif Y) <|
  (sided F₀ (gated party D)).via fun
    | .inl y => .ask (.inl (.inl y)) .ret
    | .inr ((_, a, _), false, x) => .ask (.inr (a, x)) .ret
    | .inr ((s, a, _), true, x) => .ask (.inl (.inr ((a, π.label s), .inl x))) fun r => .ret r.1
/-- The program with no exchange: starts are passed over, and each handle is left open. -/
def ideal : Prog (O ⊕ π.H × X) (Two RO fun _ => Y) Prop := sided F₀ <| D.via fun
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
  | .inl (.inr (.inl y)) => .ask (.inl (.inr y)) .ret
  | .inl (.inr (.inr _)) => pure ()
  | .inr y => .ask (.inr y) .ret
variable (κ σ) in
/-- The faults of the KEM: a failure of decapsulation, or two equal ciphertexts to one host. -/
def faults : ℝ := σ.n * κ.failure +
  ((drawAll (κ := κ) (σ := σ)).map (fun w => ∃ a a', a ≠ a' ∧ σ.host a = σ.host a' ∧ (w.2 a).1 = (w.2 a').1) True).toReal
/-- The advantages against the KEM and the PRF. -/
def terms (E : Env O RO) : ℝ := let N := network party F D
  ∑ a, κ.kem.cca E (toCca F₀ N a) + prfMany E F₀ (toPrfOfSlots F₀ N) + prfMany E F (toSession party F₀ F D) + prfMany E F (toStored party F₀ D)
/-- **Streams under made keys are a random function of handle and input.** -/
def Claim : Prop := ∀ (O K₀ K X Y Z : Type) (RO : O → Type) (π : Plan) (κ : Capsule K₀) (σ : Slots) (party : Fin σ.U → π.Id) [Inhabited Y]
  [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] F₀ (F : K → X ⊕ π.Lab → Y × K) (D : Reader π κ σ O RO Z K X Y)
  (E : Env O RO), chance party F₀ F D E ≤ E.Pr (aside (fun _ => unif Y) (ideal F₀ D)) + faults κ σ + terms party F₀ F D E
/-- **The keys are counted.** The first two terms for the PRF are sums over one key for each slot, and the third over one key for each
of the `t` starts. -/
def Counts : Prop := ∀ (O K₀ K X Y Z : Type) (RO : O → Type) (π : Plan) (κ : Capsule K₀) (σ : Slots) (party : Fin σ.U → π.Id) [Inhabited Y]
  [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] F₀ (F : K → X ⊕ π.Lab → Y × K) (D : Reader π κ σ O RO Z K X Y)
  (E : Env O RO) t, D.Calls (· matches .inl (.inr (.inr _))) t → let N := network party F D
  terms party F₀ F D E = ∑ a, κ.kem.cca E (toCca F₀ N a) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n +
    oneKey E F (toSession party F₀ F D) σ.n + oneKey E F (toStored party F₀ D) t
end MoulinUnaided.KeyChain
