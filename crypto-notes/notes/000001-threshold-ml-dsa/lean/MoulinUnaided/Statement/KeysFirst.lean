import MoulinUnaided.Statement.Written
/-! # Hashes that depend on the public keys

In `Active`, `InUse` and `Written` the hash of names and digests and the hash of tasks are fixed before the game. In the specification a committee lists
its KEM keys, so both depend on keys that the game draws. Here the tools of `OneKey`, the hash of tasks and the adversary are any functions of the
honest hosts' public keys. The PRF stays one function. The bounds keep their form and their numbers.

*The solvers.* Those for the KEM, the PRF and the hashes run `joint`, which reads the keys first and then runs the game of these keys. Those for the engine's
problems and for ML-DSA-65 run `mixed`, which draws all keys and ciphertexts and then acts as in `Active`. A solver against a hash returns two inputs with
their lists of keys, and it wins only if the lists are equal. So a hash that ignores some keys gives no free collision.

*Prices.* At `2^-76` for each advantage, as for a search with `2^180` evaluations, the keys cost `2^-36` at `2^38` encapsulations. By use the PRF alone costs `2^-3` at
`t = 2^71`, beside the KEM under many keys. Both lie far above the `2^-68`. The search leaves out the lattice problem of ML-KEM-1024, at whose estimates the term for the KEM at `2^38` encapsulations is `2^-26.3` (262.3 bits in gates, `2^18` gates a call) or `2^-34.6` (252.6 bits, core-SVP). Such a search finds a collision of 512 bits with a chance of `2^-153` (`Written.Sizes`).

*Limits.* The hashes read these keys and the model's names alone. In the specification the task of each batch and resharing also holds the last
digest of the session that wrote the share, and a resharing's task holds the hash of the signing key. The number of a share may code the digest after
the final check (`OneKey`), but these values come later in the run, so the engine's names and the hash of tasks lack them, and only key generation can have
the specification's name. The keys of corrupt parties enter only as a function of the honest keys that is fixed before the first call. A corrupt key
that is chosen after an oracle call or during the run is no instance, and that this is harmless is a guess. The adversary may name tasks, senders and
lists of nonces that have no bytes in the specification, since a name has an entry for each membership. So the hash of tasks, `G` and the hash of names
and digests are read on an encoding that extends to them one to one. That a collision under one list of keys gives a collision of
SHA3-512 is the usual argument along the chain, and no claim takes that step. The count of whole values behind the compiler is not restated, and
work is not counted. All else is as `Active`, `InUse` and `Written` list it. -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.KeysFirst
open Classical Common Common.Channels Function
open KeyChain (Plan Context)
open Crossed (Reader Cutter gated judge judged apart toClash stream Asking faults terms Spread)
open InUse (Uses Laid ccaMany toCcaMany)
open Written (Format Sender Input Rising onInput toTasks)
variable {O K₀ K X Y Z Z' : Type} {RO : O → Type}

/-! ## Any program that reads streams -/
/-- Plans with the same sessions, origins, parties and labels. The inputs, the session that an input names and the label of a stored key depend on `e`. -/
structure Plans (E : Type) : Type 1 where
  (S Org Id Lab : Type) (H : E → Type) (root : ∀ e, H e → Option (S × Bool)) (origin : S → Org) (ends : Org → Id × Id) (label : E → S → Lab)
@[reducible] def Plans.at {E : Type} (P : Plans E) (e : E) : Plan := ⟨P.H e, P.S, P.Org, P.Id, P.Lab, P.root e, P.origin, P.ends, P.label e⟩
/-- The plan in which inputs, sessions and origins carry `e`. -/
@[reducible] def Plans.all {E : Type} (P : Plans E) : Plan := ⟨Σ e, P.H e, E × P.S, E × P.Org, P.Id, P.Lab,
  fun x => (P.root x.1 x.2).map fun k => ((x.1, k.1), k.2), fun s => (s.1, P.origin s.2), fun o => P.ends o.2, fun s => P.label s.1 s.2⟩
/-- The public keys of the hosts. -/
abbrev Publics (κ : Capsule K₀) (σ : Slots) := Fin σ.U → κ.EK
abbrev Drawn (κ : Capsule K₀) (σ : Slots) := (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)
variable {κ : Capsule K₀} {σ : Slots}
def Drawn.keys (w : Drawn κ σ) : Publics κ σ := fun j => (w.1 j).1
section
variable {P : Plans (Publics κ σ)} (tag : Publics κ σ → Z → Z')
/-- A context with the keys in it. The label of a corrupt sender takes them by `tag`. -/
def carry (e : Publics κ σ) : Half κ σ (Context (P.at e) κ σ Z) → Half κ σ (Context P.all κ σ Z') :=
  Sum.map id (Sum.map (fun y => (tag e y.1, y.2)) fun y => ((e, y.1), y.2))
variable [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → P.Id)
  (F₀ : K₀ → Half κ σ (Context P.all κ σ Z') → K) (F : K → X ⊕ P.Lab → Y × K) (hashed : ∀ e, P.H e → X) (D : ∀ e, Reader (P.at e) κ σ O RO Z K Y)
/-- **The real keys**, as in `Crossed.real`, where the program, its plan, its hash and the contexts are those of the public keys that were drawn. -/
def real : Prog O RO Prop := do
  let w : Drawn κ σ ← sample drawAll
  let e := w.keys; let f (k : K₀) (x : Context (P.at e) κ σ Z) := F₀ k (carry tag e (.inr x))
  (gated (π := P.at e) party (D e)).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure e
    | .inl (.inr (.send a)) => pure (w.2 a).1
    | .inl (.inr (.half j c z)) => pure (f (κ.decaps (w.1 j).2 c) (.inl (z, j, c)))
    | .inr ((s, b), p, stored, x) => pure (stream (π := P.at e) F (hashed e) (f (w.2 p.slot).2 (.inr (P.origin s, b, p.both)) +
        f (κ.decaps (w.1 p.host).2 (p.from !b)) (.inr (P.origin s, !b, p.both))) s stored x)
def chance (E : Env O RO) : ℝ := E.Pr (real tag party F₀ F hashed D)
/-- One program for all keys. It reads the keys first and puts them into each call. All solvers for the KEM and the PRF run this program. -/
def joint : Reader P.all κ σ O RO Z' K Y := .ask (.inl (.inr (.inl .keys))) fun e => (D e).via fun
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
  | .inl (.inr (.inl .keys)) => pure e
  | .inl (.inr (.inl (.send a))) => .ask (.inl (.inr (.inl (.send a)))) .ret
  | .inl (.inr (.inl (.half j c z))) => .ask (.inl (.inr (.inl (.half j c (tag e z))))) .ret
  | .inl (.inr (.inr (s, y))) => .ask (.inl (.inr (.inr (((e, s.1), s.2), y)))) .ret
  | .inr (b, x) => .ask (.inr (b, ⟨e, x⟩)) .ret
/-- `Crossed.judged` on the drawn keys and ciphertexts `w`. -/
def judgedAt {π : Plan} (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (D : Reader π κ σ O RO Z K Y) (w : Drawn κ σ) :
    Cutter π O RO Y Prop := Prod.fst <$> (Prod.fst <$> D.serve (judge party) fun _ => none).serve (KeyChain.siding F₀ w) fun _ => none
/-- The game with cut sides, for the keys that were drawn. -/
def ideal : Prog O RO Prop := do
  let w : Drawn κ σ ← sample drawAll
  aside (fun _ => unif Y) (apart (judgedAt (π := P.at w.keys) party (fun k x => F₀ k (carry tag w.keys x)) (D w.keys) w))
/-- Two inputs with one hash, met in that game. -/
def toTwo (x₀ : P.all.H) : Prog O RO (P.all.H × P.all.H) :=
  toClash (π := P.all) (fun x => hashed x.1 x.2) (apart (judged (π := P.all) party F₀ (joint tag D))) x₀
abbrev Always (p : ∀ (O K₀ K X Y Z Z' : Type) (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (P : Plans (Publics κ σ)) (_ : Publics κ σ → Z → Z') [Inhabited Y]
    [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → P.Id) (_ : K₀ → Half κ σ (Context P.all κ σ Z') → K)
    (_ : K → X ⊕ P.Lab → Y × K) (_ : ∀ e, P.H e → X) (_ : ∀ e, Reader (P.at e) κ σ O RO Z K Y) (_ : Env O RO), Prop) : Prop :=
  ∀ O K₀ K X Y Z Z' RO κ σ P tag [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] party F₀ F hashed D E,
    p O K₀ K X Y Z Z' RO κ σ P tag party F₀ F hashed D E
/-- **The real game is the game of `Crossed` for the joint program.** -/
def Joint : Prop := Always fun _ _ _ _ _ _ _ _ _ _ P tag _ _ _ _ _ _ party F₀ F hashed D _ =>
  real tag party F₀ F hashed D = Crossed.real (π := P.all) party F₀ F (fun x => hashed x.1 x.2) (joint tag D)
/-- **So streams are a random function of side and input.** The collision is one under a single list of keys. -/
def Claim : Prop := Always fun _ _ _ _ _ _ _ _ κ σ P tag _ _ _ _ _ _ party F₀ F hashed D E => Injective party → (∀ e, Injective (tag e)) → ∀ x₀,
  chance tag party F₀ F hashed D E ≤ E.Pr (ideal tag party F₀ D) + collision E (fun x => pure (x.1, hashed x.1 x.2)) (toTwo tag party F₀ hashed D x₀) +
    faults κ σ + terms (π := P.all) party F₀ F (fun x => hashed x.1 x.2) (joint tag D) E
/-- **The joint program keeps the counts**, so the claims on solvers and prices in `Crossed`, `InUse` and `Written` apply to it. -/
def Counts : Prop := Always fun _ _ _ _ _ _ _ _ _ _ P tag _ _ _ _ _ _ _ _ _ _ D _ => (∀ k r d, (∀ e, Asking (D e) k r d) → Asking (joint tag D) k r d) ∧
  (∀ t, (∀ e, Uses (D e) t) → Uses (joint tag D) t) ∧
  ∀ [LinearOrder P.Id], (∀ e, Rising (π := P.at e) (D e)) → Rising (π := P.all) (joint tag D)
end

/-! ## Inputs in the shape of the specification -/
section
variable (P : Plans (Publics κ σ)) {Tk Dg : Type} (hash : Publics κ σ → Tk → Dg) (task : P.Org → Tk) (number : Tk → P.Id → ℕ) (corrupt : P.Id → Prop) (t₀ : Publics κ σ × Tk)
@[reducible] def formatAt (e : Publics κ σ) : Format (P.at e) := ⟨Tk, Dg, hash e, task, number, corrupt, t₀.2⟩
/-- A task carries the keys. -/
@[reducible] def format : Format P.all := ⟨Publics κ σ × Tk, Dg, fun t => hash t.1 t.2, fun o => (o.1, task o.2), fun t => number t.2, corrupt, t₀⟩
def sender (e : Publics κ σ) (z : Tk × {i // corrupt i} × κ.CT) : Sender (format P hash task number corrupt t₀) κ := ((e, z.1), z.2)
end
/-- **On these inputs the real game reads the hash of the keys that were drawn**, and the solver of `Written.ToHash` returns two tasks under one list of keys.
It calls the oracles as often as the program does. -/
def Tasks : Prop := ∀ (O K₀ K X Y Tk Dg : Type) (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (P : Plans (Publics κ σ)) [Inhabited Y] [AddCommGroup K]
  [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (hash : Publics κ σ → Tk → Dg) task number corrupt t₀ (party : Fin σ.U → P.Id) G,
  let φ := format P hash task number corrupt t₀; let tag := sender P hash task number corrupt t₀
  (∀ e k x, onInput φ party G k (carry tag e (.inr x)) = onInput (formatAt P hash task number corrupt t₀ e) party G k (.inr x)) ∧
  ∀ (F : K → X ⊕ P.Lab → Y × K) (hashed : P.all.H → X) (D : ∀ e, Reader (P.at e) κ σ O RO _ K Y) (E : Env O RO) x₀,
    let B := toTasks φ party G F hashed (joint tag D) x₀
    Written.clash φ party G F hashed (joint tag D) E x₀ ≤ collision E (fun t => pure (t.1, hash t.1 t.2)) B ∧
    ∀ k r d, (∀ e, Asking (D e) k r d) → B.Calls (fun _ => true) k

/-! ## The game on unaided Moulin -/
section
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
open Moulin.Engine (Crs Piece)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {X X' : Type} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin Z.n)
/-- `Active.plainly` on the drawn keys and ciphertexts `w`. -/
def aloneAt {T : Tools (Z.setup C R)} (F₀ : K₀ → Half κ σ (Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ)) (w : Drawn κ σ) :
    Apart.Cutter (heard Q T L n) T.suite (Forgery τ) := fun x => Prod.fst <$> (A x).serve (passing party F₀ w) (fun _ => none, fun _ => none)
def lowerAt {T : Tools (Z.setup C R)} (F₀ : K₀ → Half κ σ (Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ)) (w : Drawn κ σ) :
    EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) := fun i => Prod.fst <$>
  (Apart.simulator 2 (aloneAt party F₀ A w) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
def plainlyAt {T : Tools (Z.setup C R)} (F₀ : K₀ → Half κ σ (Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ)) (w : Drawn κ σ) :
    EngineWire.Asker (rest Q Z C R).face T.engine (Forgery τ) := EngineWire.Apart.guarded T.wider (lowerAt party F₀ A w)
variable (T : Publics κ σ → Tools (Z.setup C R))
/-- For each list of keys, the plan of `Active`. -/
@[reducible] def plans : Plans (Publics κ σ) := ⟨EngineWire.Name (Z.setup C R) × Fin Z.n × Fin Z.n, Job Z C R × Fin Z.n × Fin Z.n, Fin Z.n,
  Fin Z.n × Fin Z.n × Piece, fun e => Plain (T e), fun e => (plan (T e)).root, fun s => (s.1.1, s.2), fun o => o.2, fun e => (plan (T e)).label⟩
/-- One PRF for all lists of keys. -/
structure Storing where
  (prf : Octets 32 → (Early (Z.setup C R) ⊕ Late) ⊕ (plans T).Lab → Stream × Octets 32) (agrees : ∀ e k x, (prf k (.inl x)).1 = (T e).prf k x)
variable {T} (tag : Publics κ σ → X → X') (F₀ : K₀ → Half κ σ (Context (plans T).all κ σ X') → Octets 32) (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ))
def games (e : Publics κ σ) : Reader ((plans T).at e) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  Active.game ((Active.board Q (T e) L n).unanswered 4) (A e)
/-- **The chance of a forgery**, where the tools and the adversary are those of the public keys that were drawn. -/
def forgery : ℝ := chance (P := plans T) tag party F₀ Ψ.prf (fun e => flat (T e)) (games A) (.random Oracle.law)
def keyTerms : ℝ := faults κ σ + terms (π := (plans T).all) party F₀ Ψ.prf (fun x => flat (T x.1) x.2) (joint tag (games A)) (.random Oracle.law)
variable (x₀ : (plans T).all.H)
/-- The solver against the hash returns two inputs, each with its list of keys. -/
def toHash : Prog Oracle Oracle.Answer ((Publics κ σ × Hashed (Z.setup C R)) × Publics κ σ × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes (T x.1.1) y.1 x.1.2 ∧ Hashes (T x.2.1) y.2 x.2.2 ∧ y.1 ≠ y.2 ∧ (T x.1.1).hash y.1 = (T x.2.1).hash y.2 then
    ((x.1.1, h.choose.1), x.2.1, h.choose.2) else ((x.1.1, .inr (.inr (default, .inl .go))), x.1.1, .inr (.inr (default, .inl .go)))) <$>
  toTwo (P := plans T) tag party F₀ (fun e => flat (T e)) (games A) x₀
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (y.1, (T y.1).hash y.2)) (toHash party tag F₀ A x₀)
/-- The adversary against the engine draws the keys and ciphertexts, and then it is that of `Active` for these keys. -/
def mixed (x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N) : EngineWire.Net (rest Q Z C R).face (Forgery τ) := do
  let w : Drawn κ σ ← sample drawAll
  compileParts L (plainlyAt party (T := T w.keys) (fun k y => F₀ k (carry (P := plans T) tag w.keys y)) (A w.keys) w) x
def reduce : Adversary (scheme Q) (Forgery τ) := translate Q (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (mixed party tag F₀ A))
/-- The bound of `Active.total` for these solvers. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := mixed party tag F₀ A
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.guesses (T x₀.1).engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisions party tag F₀ A x₀ + keyTerms party tag F₀ Ψ A
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := mixed party tag F₀ A
  (Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))
abbrev Each (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (L : Limits) (n : ℕ) (K₀ X X' : Type) (κ : Capsule K₀) (σ : Slots)
    [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (T : Publics κ σ → Tools (Z.setup C R)) (_ : Fin σ.U → Fin Z.n) (_ : Publics κ σ → X → X')
    (_ : K₀ → Half κ σ (Context (plans T).all κ σ X') → Octets 32) (_ : Storing T) (_ : ∀ e, Player Q (T e) L n κ σ X (Forgery τ))
    (_ : (plans T).all.H), ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R L n K₀ X X' κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] T party tag F₀ Ψ A x₀ k s m w q d,
    (∀ e, Active.Bounded (A e) k s m w q d) → p Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w q d
/-- **With tools that do not read the keys, this is the game of `Active`.** -/
def Extends : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X X' : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) (tag : Publics κ σ → X → X') F₀ F₁ (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ)),
  (∀ e k x, F₀ k (carry (P := plans fun _ => T) tag e (.inr x)) = F₁ k (.inr x)) →
  forgery party tag F₀ ⟨Ψ.prf, fun _ => Ψ.agrees⟩ (fun _ => A) = Active.forgery party F₁ Ψ A
/-- **A forger is a forger against the scheme**, as in `Active.ToScheme`. -/
def ToScheme : Prop := Each fun Q Z C _ _ _ _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ _ s m w p _ => Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
  forgery party tag F₀ Ψ A ≤ total party tag F₀ Ψ A x₀ s m (w + p) (MoulinUnaided.forgery Q C (reduce party tag F₀ A))
/-- **Calls of the reduction and of the solvers for the KEM, the PRF and the hash**, as in `Active`, `InUse` and `Written`. -/
def Counted : Prop := Each fun _ _ _ _ _ _ K₀ _ _ _ _ _ _ _ T party tag F₀ Ψ A x₀ k s m _ _ d =>
  (∀ i, Law.Calls Move.isOracle (reduce party tag F₀ A i) k) ∧ Sends Move.isOracle (reduce party tag F₀ A) (5 * s + 2 * m) ∧
  let V := joint tag (games A); let h (x : (plans T).all.H) := flat (T x.1) x.2; let k' := k + 39 * s + 5; let r := 1280 * (s + m)
  Crossed.Counted (π := (plans T).all) party F₀ Ψ.prf h V (.random Oracle.law) k' r d ∧ (toHash party tag F₀ A x₀).Calls (fun _ => true) k' ∧
  (∀ t, Uses V t → InUse.Makers (π := (plans T).all) party F₀ Ψ.prf h V k' r t) ∧
  ∀ (W : Type) (G : K₀ → W → Octets 32) enc, Written.Makers (π := (plans T).all) party F₀ Ψ.prf h V G enc k' r d
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Each fun Q Z C _ _ _ _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ k s m w p _ => ∀ α, Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
  Q.names = 1 → IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduce party tag F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total party tag F₀ Ψ A x₀ s m (w + p) (signer + Q.extra k M)
  forgery party tag F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery party tag F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, as in `Written.Figure`, where the hash of tasks reads the keys too. The term `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := ∀ Q (Z : Members) C R L n (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (T : Publics κ σ → Tools (Z.setup C R)) (hash : Publics κ σ → Job Z C R → Dg) number t₀ (party : Fin σ.U → Fin Z.n) G (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ _ (Forgery τ)) k s m w p d x₀ y₀ ε ε',
  let φ := format (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀; let tag := sender (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀
  let F₀ := onInput φ party G; let E := Env.random Oracle.law; let V := joint tag (games A); let h (x : (plans T).all.H) := flat (T x.1) x.2
  let N := Crossed.network (π := (plans T).all) party Ψ.prf h V
  (∀ e, Active.Bounded (A e) k s m w p d) → Z.Ok C → Injective party → (∀ u, Z.card (party u) ∉ C) → (∀ t, Injective (number t)) →
  AtCaps Q Z L n k m w p → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → Written.Random φ party G Ψ.prf h V E ε' →
  let D := reduction Q C (reduce party tag F₀ A)
  let tasks := collision E (fun t => pure (t.1, hash t.1 t.2)) (toTasks φ party G Ψ.prf h V y₀)
  let Holds (keys : ℝ) := let rest := keys + tasks + lattices party tag F₀ A + collisions party tag F₀ A x₀ + 1 / 2 ^ 68
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  (σ.n ≤ 2 ^ 38 → (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → Holds (2 ^ 38 * (ε + 3 * ε'))) ∧
  ∀ t, Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → (∀ e, Uses (games A e) t) → ccaMany E (toCcaMany F₀ N) ≤ ε → Holds (ε + 4 * t * ε')
end
end MoulinUnaided.KeysFirst
