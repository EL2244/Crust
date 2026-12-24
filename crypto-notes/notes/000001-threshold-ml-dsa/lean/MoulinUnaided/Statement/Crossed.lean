import MoulinUnaided.Statement.KeyChain
/-! # Keys from a KEM under an active network, for any program that reads streams

As in `KeyChain`, the key of a pair is the sum of the PRF under two encapsulated secrets, on a context with the origin, the direction and
both ciphertexts, and the stored key is the PRF under it. Here each *side* of a session, which is one of its two parties, derives
its own key. It takes the secret of its own encapsulation, decapsulates the ciphertext that the adversary hands it, and puts both
ciphertexts into the context as it saw them. The adversary may hand it any ciphertext: the one that the peer sent, a changed one,
one of its own making, or one from another session or pair. Each stream names the side that reads it and its input before the
hash, which fixes the session.

The claim ends in a random function of the inputs before the hash. A side that gets its key after its peer, on other ciphertexts
than the peer, is *cut*, and it reads a random function of its own. Two inputs with one hash are priced as a collision, so two
names of one key need no rule.

*A run counts as lost* if a side reads before it has a key, since no party takes part in a session before its exchange.
*Caps.* The encapsulations are laid out by host before the game, as *slots*, and each solver draws all of them at the start. So each host
has a cap. Once the slots to a host are spent, no further side gets a key toward it, whatever is left for other hosts, and the
next read of such a side loses the run. `InUse` prices layouts that are larger than the calls can spend. The map `back` of the slots is not used here.
*Premises.* Each host belongs to one party and each party has one host, so one KEM key never stands for two parties. The KEM calls no
oracle. `Numbers` takes the rate of failures and the largest chance of a secret as premises.
*Left out:* the input checks of the KEM, which only make a party stop.
*Counts.* A side uses one slot, so there are at most as many sides, keys and stored keys as slots. The bound has one term for IND-CCA
and two failures for each slot, used or not, the chance that two slots to one host have equal ciphertexts, and three terms for the
PRF. `Solvers` counts the calls of the solvers, and no claim counts their work. -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Common Common.Channels Finset Function
open KeyChain (Plan Context sided)

variable {O K₀ K X Y Z α : Type} {RO : O → Type} (π : Plan) (κ : Capsule K₀) (σ : Slots)
/-- A session with its first party or its second. The handles of the plan are the inputs before the hash. -/
abbrev Side := π.S × Bool
/-- The adversary asks the public side of the exchange, or it lets a side encapsulate in a slot and hands a ciphertext to its host. -/
abbrev Asks (Z : Type) := Public κ σ Z ⊕ Side π × Fin σ.n × Fin σ.U × κ.CT
abbrev Asks.Ans (Z K : Type) : Asks π κ σ Z → Type := Two (Public.Ans κ σ K) fun _ => Unit
abbrev Reader (O : Type) (RO : O → Type) (Z K Y : Type) :=
  Prog ((O ⊕ Asks π κ σ Z) ⊕ Bool × π.H) (Two (Two RO (Asks.Ans π κ σ Z K)) fun _ => Y) Prop
/-- What a side holds: its slot, its host, and both ciphertexts as it saw them, that of the first party first. -/
structure Held where (slot : Fin σ.n) (host : Fin σ.U) (both : κ.CT × κ.CT)
/-- A stream of a side under its key or under the stored key. -/
abbrev Use := Side π × Held κ σ × Bool × π.H
abbrev Gated (O : Type) (RO : O → Type) (Z K Y : Type) := Prog ((O ⊕ Public κ σ Z) ⊕ Use π κ σ) (Two (Two RO (Public.Ans κ σ K)) fun _ => Y)
variable {π κ σ} (party : Fin σ.U → π.Id) [Inhabited Y]
def Side.owner (s : Side π) : π.Id := if s.2 then (π.ends (π.origin s.1)).2 else (π.ends (π.origin s.1)).1
def Side.peer (s : Side π) : Side π := (s.1, !s.2)
/-- The side has no key yet, `u` is its host, and the slot goes to the host of its peer and is unused. -/
def Free (T : Side π → Option (Held κ σ)) (s : Side π) (a : Fin σ.n) (u : Fin σ.U) : Prop := T s = none ∧ party u = s.owner ∧
  party (σ.host a) = s.peer.owner ∧ σ.host a ≠ u ∧ ∀ s', ∀ p ∈ T s', p.slot ≠ a
def held (s : Side π) (a : Fin σ.n) (u : Fin σ.U) (sent got : κ.CT) : Held κ σ := ⟨a, u, if s.2 then (got, sent) else (sent, got)⟩
/-- The state holds what each side has, and whether the run is lost. -/
def gate : (y : (O ⊕ Asks π κ σ Z) ⊕ Bool × π.H) → (Side π → Option (Held κ σ)) × Prop →
    Gated π κ σ O RO Z K Y (Two (Two RO (Asks.Ans π κ σ Z K)) (fun _ => Y) y × (Side π → Option (Held κ σ)) × Prop)
  | .inl (.inl y), T => .ask (.inl (.inl y)) fun r => .ret (r, T)
  | .inl (.inr (.inl y)), T => .ask (.inl (.inr y)) fun r => .ret (r, T)
  | .inl (.inr (.inr (s, a, u, c))), T => if Free party T.1 s a u then
      .ask (.inl (.inr (.send a))) fun sent => .ret ((), update T.1 s (held s a u sent c), T.2) else pure ((), T)
  | .inr (b, x), T => match (π.root x).bind fun k => (T.1 (k.1, b)).map (k, ·) with
    | some (k, p) => .ask (.inr ((k.1, b), p, k.2, x)) fun y => .ret (y, T)
    | none => pure (default, T.1, True)
/-- The program wins only if the run is not lost. -/
def gated (D : Reader π κ σ O RO Z K Y) : Gated π κ σ O RO Z K Y Prop :=
  (fun r => r.1 ∧ ¬ r.2.2) <$> D.serve (gate party) (fun _ => none, False)
variable [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO Z K Y)
/-- The ciphertext that the side sent, or with the other direction the one that it got. -/
def Held.from (p : Held κ σ) (b : Bool) : κ.CT := if b then p.both.2 else p.both.1
/-- The stream under the key `k` of a session, or under its stored key. -/
def stream (k : K) (s : π.S) (stored : Bool) (x : π.H) : Y := (F (if stored then (F k (.inr (π.label s))).2 else k) (.inl (hashed x))).1
/-- **The real keys.** A side adds the PRF under its own secret and the PRF under the secret that it decapsulates. -/
def real : Prog O RO Prop := do
  let (keys, cap) ← sample (drawAll (κ := κ) (σ := σ))
  (gated party D).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (stream F hashed (F₀ (cap p.slot).2 (.inr (.inr (π.origin s, b, p.both))) +
        F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (π.origin s, !b, p.both)))) s stored x)
def chance (E : Env O RO) : ℝ := E.Pr (real party F₀ F hashed D)

/-! ## The solvers -/
/-- The same as a network of `PairKeys`, where the peer's host decapsulates what the side sent. -/
def network : Network κ σ O RO (Context π κ σ Z) K := fun ek => (gated party D).via fun
  | .inl (.inl y) => .ask (.inl y) .ret
  | .inl (.inr .keys) => pure ek
  | .inl (.inr (.send a)) => .ask (.inr (.send a)) .ret
  | .inl (.inr (.half j c z)) => .ask (.inr (.half j c (.inl (z, j, c)))) .ret
  | .inr ((s, b), p, stored, x) => .ask (.inr (.half (σ.host p.slot) (p.from b) (.inr (π.origin s, b, p.both)))) fun k =>
      .ask (.inr (.half p.host (p.from !b) (.inr (π.origin s, !b, p.both)))) fun k' => .ret (stream F hashed (k + k') s stored x)
/-- A key is named by its origin and both ciphertexts. -/
abbrev Key (π : Plan) (κ : Capsule K₀) := π.Org × κ.CT × κ.CT
/-- The solver for the keys of sessions. It derives the stored keys by the challenge. -/
def toSession : Prog (O ⊕ Key π κ × (X ⊕ π.Lab)) (Two RO fun _ => Y × K) Prop := (sided F₀ (gated party D)).via fun
  | .inl y => .ask (.inl y) .ret
  | .inr ((s, _), p, false, x) => .ask (.inr ((π.origin s, p.both), .inl (hashed x))) fun r => .ret r.1
  | .inr ((s, _), p, true, x) => .ask (.inr ((π.origin s, p.both), .inr (π.label s))) fun r => .ret (F r.2 (.inl (hashed x))).1
/-- The solver for the stored keys. It draws the streams under keys of sessions itself. -/
def toStored : Prog (O ⊕ (Key π κ × π.Lab) × (X ⊕ π.Lab)) (Two RO fun _ => Y × K) Prop := aside (fun _ : Key π κ × X => unif Y) <|
  (sided F₀ (gated party D)).via fun
    | .inl y => .ask (.inl (.inl y)) .ret
    | .inr ((s, _), p, false, x) => .ask (.inr ((π.origin s, p.both), hashed x)) .ret
    | .inr ((s, _), p, true, x) => .ask (.inl (.inr (((π.origin s, p.both), π.label s), .inl (hashed x)))) fun r => .ret r.1

/-! ## The game with cut sides -/
variable (π) in
/-- Programs that cut sides and read streams. -/
abbrev Cutter (O : Type) (RO : O → Type) (Y : Type) := Prog (O ⊕ Side π ⊕ Bool × π.H) (Two RO (Two (fun _ => Unit) fun _ => Y))
/-- Runs the exchanges, and cuts a side that comes second on other ciphertexts than its peer. -/
def judge : (y : (O ⊕ Asks π κ σ Z) ⊕ Bool × π.H) → (Side π → Option (Held κ σ)) →
    Prog ((O ⊕ Public κ σ Z) ⊕ Side π ⊕ Bool × π.H) (Two (Two RO (Public.Ans κ σ K)) (Two (fun _ => Unit) fun _ => Y))
      (Two (Two RO (Asks.Ans π κ σ Z K)) (fun _ => Y) y × (Side π → Option (Held κ σ)))
  | .inl (.inl y), T => .ask (.inl (.inl y)) fun r => .ret (r, T)
  | .inl (.inr (.inl y)), T => .ask (.inl (.inr y)) fun r => .ret (r, T)
  | .inl (.inr (.inr (s, a, u, c))), T => if Free party T s a u then .ask (.inl (.inr (.send a))) fun sent =>
      let p := held s a u sent c
      (·, update T s p) <$> if ∃ q ∈ T s.peer, q.both ≠ p.both then .ask (.inr (.inl s)) .ret else pure () else pure ((), T)
  | .inr y, T => .ask (.inr (.inr y)) fun r => .ret (r, T)
def judged : Cutter π O RO Y Prop := sided F₀ (Prod.fst <$> D.serve (judge party) fun _ => none)
variable (π) in
/-- The sides that are cut, those that have read, and whether a side was cut after it read. -/
structure Sides where (cut read : Side π → Prop) (late : Prop)
def marking : (y : O ⊕ Side π ⊕ Bool × π.H) → Sides π →
    Prog (O ⊕ Option Bool × π.H) (Two RO fun _ => Y) (Two RO (Two (fun _ => Unit) fun _ => Y) y × Sides π)
  | .inl y, T => .ask (.inl y) fun r => .ret (r, T)
  | .inr (.inl s), T => pure ((), ⟨fun t => T.cut t ∨ t = s, T.read, T.late ∨ T.read s⟩)
  | .inr (.inr (b, x)), T => .ask (.inr (if ∃ k ∈ π.root x, T.cut (k.1, b) then some b else none, x)) fun r =>
      .ret (r, { T with read := fun t => T.read t ∨ ∃ k ∈ π.root x, t = (k.1, b) })
/-- A side that is cut reads under its own name. The program wins only if each cut comes before the side reads. -/
def apart (p : Cutter π O RO Y Prop) : Prog (O ⊕ Option Bool × π.H) (Two RO fun _ => Y) Prop :=
  (fun r => r.1 ∧ ¬ r.2.late) <$> p.serve marking ⟨fun _ => False, fun _ => False, False⟩
/-- Answers by a random function, and returns two inputs that it met with one hash. -/
def toClash (p : Prog (O ⊕ Option Bool × π.H) (Two RO fun _ => Y) Prop) (x₀ : π.H) : Prog O RO (π.H × π.H) := do
  let (_, T) ← p.serve (keeps fun _ => unif Y) fun _ => none
  let Met (x : π.H) := ∃ b, T (b, x) ≠ none
  pure (if h : ∃ y : π.H × π.H, Met y.1 ∧ Met y.2 ∧ y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 then h.choose else (x₀, x₀))

/-! ## Counts of calls -/
/-- The call makes host `j` decapsulate: it asks a half for a corrupt peer, or it hands a ciphertext to a side. -/
def Asks.opens (j : Fin σ.U) : Asks π κ σ Z → Bool | .inl (.half u ..) | .inr (_, _, u, _) => u = j | _ => false
/-- The program calls the oracles `k` times, reads `r` streams and makes each host decapsulate `d` ciphertexts, at most. -/
structure Asking (D : Reader π κ σ O RO Z K Y) (k r d : ℕ) : Prop where
  oracles : D.Calls (· matches .inl (.inl _)) k
  streams : D.Calls Sum.isRight r
  opens : ∀ j, D.Calls (Sum.elim (Sum.elim (fun _ => false) (Asks.opens j)) fun _ => false) d
/-- A solver against the KEM that keeps the answers of its oracle in a table. -/
def tabling : (y : O ⊕ κ.CT) → (κ.CT → Option (Option K₀)) →
    Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) (Two RO (fun _ => Option K₀) y × (κ.CT → Option (Option K₀)))
  | .inl y, T => .ask (.inl y) fun r => .ret (r, T)
  | .inr c, T => (T c).elim (.ask (.inr c) fun r => .ret (r, update T c (some r))) fun r => pure (r, T)
def tabled (p : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop) : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop :=
  Prod.fst <$> p.serve tabling fun _ => none
/-- The solver calls the oracles `k` times and its challenge `n` times at most. -/
def Makes {Q : Type} {R : Q → Type} (p : Prog (O ⊕ Q) (Two RO R) Prop) (k n : ℕ) : Prop := p.Calls Sum.isLeft k ∧ p.Calls Sum.isRight n
/-- The calls of all solvers. With a table, a solver against the KEM has the same advantage and asks for `d` decapsulations. -/
structure Counted (E : Env O RO) (k r d : ℕ) : Prop where
  kem : ∀ a, let B := toCca F₀ (network party F hashed D) a
    κ.kem.cca E B = κ.kem.cca E (fun w => tabled (B w)) ∧ ∀ w, Makes (tabled (B w)) k d
  slots : let B := toPrfOfSlots F₀ (network party F hashed D); Makes B k (σ.U * d + 2 * r) ∧ ∀ m, Makes (toOneKey F₀ m B) k (σ.U * d + 2 * r)
  session : let B := toSession party F₀ F hashed D; Makes B k r ∧ ∀ m, Makes (toOneKey F m B) k r
  stored : let B := toStored party F₀ hashed D; Makes B k r ∧ ∀ m, Makes (toOneKey F m B) k r
  clash : ∀ x₀, (toClash hashed (apart (judged party F₀ D)) x₀).Calls (fun _ => true) k

/-! ## Claims -/
variable (κ σ) in
/-- The faults of the KEM: failures of decapsulation, or two equal ciphertexts to one host. -/
def faults : ℝ := KeyChain.faults κ σ + σ.n * κ.failure
/-- The advantages against the KEM and the PRF. -/
def terms (E : Env O RO) : ℝ := let N := network party F hashed D
  ∑ a, κ.kem.cca E (toCca F₀ N a) + prfMany E F₀ (toPrfOfSlots F₀ N) + prfMany E F (toSession party F₀ F hashed D) +
    prfMany E F (toStored party F₀ hashed D)
abbrev Always (p : ∀ (O K₀ K X Y Z : Type) (RO : O → Type) (π : Plan) (κ : Capsule K₀) (σ : Slots) (_ : Fin σ.U → π.Id) [Inhabited Y]
    [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (_ : K₀ → Half κ σ (Context π κ σ Z) → K)
    (_ : K → X ⊕ π.Lab → Y × K) (_ : π.H → X) (_ : Reader π κ σ O RO Z K Y) (_ : Env O RO), Prop) : Prop :=
  ∀ O K₀ K X Y Z RO π κ σ party [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] F₀ F hashed D E,
    p O K₀ K X Y Z RO π κ σ party F₀ F hashed D E
/-- **Streams under keys from an active network are a random function of side and input**, if each party has one host. -/
def Claim : Prop := Always fun _ _ _ _ Y _ _ _ κ σ party _ _ _ _ _ _ F₀ F hashed D E => Injective party → ∀ x₀,
  let p := apart (judged party F₀ D)
  chance party F₀ F hashed D E ≤ E.Pr (aside (fun _ => unif Y) p) + collision E (fun x => pure (hashed x)) (toClash hashed p x₀) +
    faults κ σ + terms party F₀ F hashed D E
/-- **The keys are counted.** Each of the three terms for the PRF is a sum over one key for each encapsulation. -/
def Counts : Prop := Always fun _ _ _ _ _ _ _ _ κ σ party _ _ _ _ _ _ F₀ F hashed D E => let N := network party F hashed D
  terms party F₀ F hashed D E = ∑ a, κ.kem.cca E (toCca F₀ N a) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n +
    oneKey E F (toSession party F₀ F hashed D) σ.n + oneKey E F (toStored party F₀ hashed D) σ.n
/-- Each solver against the KEM gains `ε` at most, and each solver against the PRF under one key gains `ε'` at most. -/
def Hard (E : Env O RO) (ε ε' : ℝ) : Prop := let N := network party F hashed D
  (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) ∧ ∀ m, prf E (fun k x => pure (F₀ k x)) (toOneKey F₀ m (toPrfOfSlots F₀ N)) ≤ ε' ∧
    prf E (fun k x => pure (F k x)) (toOneKey F m (toSession party F₀ F hashed D)) ≤ ε' ∧
    prf E (fun k x => pure (F k x)) (toOneKey F m (toStored party F₀ hashed D)) ≤ ε'
/-- **So the terms are at most `n (ε + 3 ε')`** for `n` encapsulations. -/
def Priced : Prop := Always fun _ _ _ _ _ _ _ _ _ σ party _ _ _ _ _ _ F₀ F hashed D E => ∀ ε ε', Hard party F₀ F hashed D E ε ε' →
  terms party F₀ F hashed D E ≤ σ.n * (ε + 3 * ε')
/-- **The solvers are counted.** Each passes a call of an oracle on once and adds none. -/
def Solvers : Prop := Always fun _ _ _ _ _ _ _ _ _ _ party _ _ _ _ _ _ F₀ F hashed D E => ∀ k r d, Asking D k r d → Counted party F₀ F hashed D E k r d
/-- A solver against the PRF under encapsulated secrets, with its contexts encoded by `enc`, and one that returns two contexts which it met under
one secret with one encoding. -/
def encoded {H C W : Type} (enc : C → W) (B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop) : Prog (O ⊕ H × W) (Two RO fun _ => K) Prop :=
  B.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, enc y.2)) .ret
def toTwins {H C W : Type} (enc : C → W) (B : Prog (O ⊕ H × C) (Two RO fun _ => K) Prop) (x₀ : C) : Prog O RO (C × C) := do
  let (_, T) ← B.serve (keeps fun _ => unif K) fun _ => none
  pure (if h : ∃ y : C × C, (∃ a, T (a, y.1) ≠ none ∧ T (a, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ enc y.1 = enc y.2 then h.choose else (x₀, x₀))
/-- **Contexts may be encoded.** Let `F₀` be a function `G` on an encoding of the context, such as bytes that hold a hash of the task. Then the first term
for the PRF is at most a sum for `G` over one key for each slot, and one collision of the encoding. This is a collision of `enc`.
`Written` names an encoding in the shape of the specification, reduces its collisions to a fixed hash of tasks and counts the calls of both solvers. An encoding with no mark for a corrupt sender has a small term only if the labels `Z` name pairs with a corrupt party alone. With
free labels the network asks a host for its half on the context of an honest pair, and it foretells their streams. In the specification a holder
builds each context itself, from the task and the pair that it runs. -/
def Encodes : Prop := Always fun _ K₀ K _ _ _ _ _ _ σ party _ _ _ _ _ _ F₀ F hashed D E => ∀ (W : Type) (G : K₀ → W → K) enc x₀,
  (∀ k x, F₀ k x = G k (enc x)) → let B := toPrfOfSlots F₀ (network party F hashed D)
  prfMany E F₀ B ≤ oneKey E G (encoded enc B) σ.n + collision E (fun x => pure (enc x)) (toTwins enc B x₀)
/-- Under any key, an encapsulation gives no secret with a chance above `γ`. For a KEM on a fixed hash this is a heuristic premise on that hash. -/
def Spread (κ : Capsule K₀) (γ : ℝ) : Prop := ∀ e k, ((κ.encaps e).map (·.2) k).toReal ≤ γ
/-- **The faults in numbers.** For `n` encapsulations they are at most `3 n` failures and `n² γ`. At `2^38` encapsulations, failures below `2^-174` and
`γ = 2^-240` this is below `2^-134`. -/
def Numbers : Prop := ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) γ, Spread κ γ → faults κ σ ≤ 3 * σ.n * κ.failure + σ.n ^ 2 * γ ∧
  (σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → γ ≤ 1 / 2 ^ 240 → faults κ σ ≤ 1 / 2 ^ 134)
end MoulinUnaided.Crossed
