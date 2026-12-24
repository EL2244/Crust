import MoulinUnaided.Requests.Statement
import MoulinUnaided.Requests.Many.Statement
import MoulinUnaided.Refused.Keyed.Statement
/-! # Unaided Moulin on real messages, with lists of attempts and many tries of key generation

One game for the static, classical claim on real messages: requests list attempts (`Requests`), up to `G` tries of key generation are handed over and each makes a key of its own
(`Tries`), a screen refuses messages to a party without its keys (`Refused/Keyed`), and no command to reshare voids the win. A forgery under any key counts.
The screen is that of `Refused/Keyed`, where the place of an empty echo names its session by `keyOf`. The definitions from `onStore` to `game` and from `keyTerms` to `plainly` repeat those
of `Requests` over the new hand-over (`around`). The engine's solvers run `Many.later`, and the reduction ends in `Requests/Many`, which splits each list and then guesses the key.

All limits and differences that `Requests`, `Tries` and `Refused/Keyed` list stay, but for the lost run, the single key and the single attempt. Among them: one committee makes all tries with the
same members and KEM keys, refusals of the game keep `G` and the other caps, committees are fit and fixed ahead, and the ideal parts are those of `Active`. The prices are those
of `Tries`: one bit of the core for each doubling of `G`, and `G/2^71` for the checks. The forger against the scheme with one key and single attempts makes 128 moves and 2,497 calls of the
oracles for each move in the game with lists, and the solvers for ML-DSA-65's problems run `reduction` around it. `OwnSide` and the ties to `Active` are not restated. -/
noncomputable section
namespace MoulinUnaided.Requests.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists)
open OneKey (AtCaps)
open Active (Ora)
open Active.Keyed (members)
open Moulin.Engine (Crs Top)
open EngineWire (Limits Read naming compileParts)
open IdealSigner (Oracle)

/-! ## The screen of `Refused/Keyed`, on the moves of this protocol -/
section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} (σ : Slots)
/-- What the screen notes: the slot of each side that has its key, the party, task and nonces of each run of the engine, the runs that have answered a reply,
and the sessions of the later rounds. -/
structure Known where
  (keyed : Crossed.Side (plan T) → Option (Fin σ.n)) (runs : List (Fin Z.n × Job Z C R)) (nonces : ℕ → Option (Fin Z.n → ℕ ⊕ ℕ))
  (moved : Set ℕ) (named : Set (ℕ × Task))
variable {T σ} (party : Fin σ.U → Fin Z.n) (w : Known T σ)
/-- The party of run `c` holds a key toward each honest peer. -/
def Known.Ready (c : ℕ) : Prop := ∀ y ∈ w.runs[c]?, ∀ ns ∈ w.nonces c, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, Z.card j ∉ C →
  ∃ s, (w.keyed s).isSome ∧ early s y.1 (EngineWire.keyOf (y.2, ns) y.1 j, min y.1 j, max y.1 j)
/-- The honest parties of the task hold their keys for the later rounds. -/
def Known.Serves (x : ℕ × Task) : Prop := ∀ i ∈ members x.2, ∀ j ∈ members x.2, i ∉ C → j ∉ C → i ≠ j →
  ∃ s, (w.keyed s).isSome ∧ later s i (x, min i j, max i j)
/-- `Crossed.Free` on the slots. -/
def Known.Free (s : Crossed.Side (plan T)) (a : Fin σ.n) (u : Fin σ.U) : Prop := w.keyed s = none ∧ party u = s.owner ∧
  party (σ.host a) = s.peer.owner ∧ σ.host a ≠ u ∧ ∀ s', w.keyed s' ≠ some a
abbrev Asked (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X
abbrev Asked.Ans : Asked Q T L n κ σ X → Type := Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))
/-- **The screen.** -/
def screen : (y : Asked Q T L n κ σ X) → Known T σ → Prog (Asked Q T L n κ σ X) Asked.Ans (y.Ans × Known T σ)
  | .inl (.step i k (.inr (x, .passed a tags past))), w => if T.suite.keyOf a.1 ∈ w.named ∧ a.2 = (T.suite.keyOf a.1).2.S then
      .ask (.inl (.step i k (.inr (x, .passed a tags past)))) fun r => .ret (r, w) else pure (none, w)
  | .inl (.ideal c (.inl (.engine (.inl (.start j t))))), w => .ask (.inl (.ideal c (.inl (.engine (.inl (.start j t)))))) fun r =>
      .ret (r, if r = some (some true) then { w with runs := w.runs ++ [(j, t)] } else w)
  | .inl (.ideal c (.inl (.engine (.inl (.begin k ns))))), w => .ask (.inl (.ideal c (.inl (.engine (.inl (.begin k ns)))))) fun r =>
      .ret (r, if r.join.join.isSome then { w with nonces := update w.nonces k ns } else w)
  | .inl (.ideal c (.inl (.engine (.inl (.reply k r held sum tags))))), w => if w.Ready k then
      .ask (.inl (.ideal c (.inl (.engine (.inl (.reply k r held sum tags)))))) fun m =>
        .ret (m, if m.join.join.isSome then { w with moved := insert k w.moved } else w)
      else pure (some (some none), w)
  | .inl (.ideal c (.inl (.engine (.inl (.pass k v tags))))), w =>
      if w.Ready k ∧ k ∈ w.moved ∧ ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) then
        .ask (.inl (.ideal c (.inl (.engine (.inl (.pass k v tags)))))) fun m =>
          .ret (m, { w with named := w.named ∪ {x | ∃ y ∈ w.runs[k]?, x = (v.sid, taskOf v.key y.2)} })
      else pure (some (some none), w)
  | .inr (.inr (s, a, u, c)), w => .ask (.inr (.inr (s, a, u, c))) fun r =>
      .ret (r, if w.Free party s a u then { w with keyed := update w.keyed s a } else w)
  | y, w => .ask y fun r => .ret (r, w)
/-- The adversary behind the screen. -/
def screened (A : Player Q T L n κ σ X α) : Player Q T L n κ σ X α := fun x =>
  Prod.fst <$> (A x).serve (screen party) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩
end

/-! ## The game -/
variable (G : ℕ) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}
/-- `Requests.around`, where the store takes `G` key generations. -/
def around (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : Top (rest Q Z C R).face) → Store Z C R → Prog Oracle Oracle.Answer (x.Reply _ × Store Z C R)
  | .enter v e, w => let t := taskOf v.key e.t; let b := w.1.1
    if Joined.Many.Takes G Q C b v.sid t then (fun f => (some (), ({ Joined.Many.name G Q C b v.sid t with drawn := update b.drawn v.sid (some f) },
      update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
    else pure (some (), w)
  | x, w => Requests.around Q Z C R x w
def onStore : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Active.Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => Active.inner (around G Q Z C R x w)
  | .inr y, w => .ask (.inr (.inr y)) fun r => .ret (r, w)
/-- The protocol on the network whose streams name their reader. -/
@[reducible] def heard : Protocol τ' (Ora (Z.setup C R)) (Active.Ora.Ans _) rounds' where
  In := In ⊕ Lists.Reply
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := State × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => ((.init, fun _ => none), ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> Active.inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid l, z => pure ((∃ i ∈ c, ¬ bad i) ∧ ∀ a ∈ l, z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore G Q) z.2
  verify p k m s := Active.inner ((protocol Q).verify p k m s)
/-- The rules of `Lists.model'`. -/
def board : Model (heard G Q T L n).onBoard :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
variable {Q T L n} {κ : Capsule K₀} {σ : Slots}
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (heard G Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def upward (A : Player Q T L n κ σ X α) : Beside (heard G Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α := fun w => (A w).via fun
  | .inl x => (up G x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
variable {G}
def logged (win : Goal (heard G Q T L n).onBoard α) : LogGoal (heard G Q T L n) α :=
  onLog win (fun _ => ((.init, fun _ => none), ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
/-- The real game with the exchange and all streams of honest pairs left open. A stream names its input and the party that reads it. -/
abbrev named (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) := readGame (board G Q T L n) C (logged win) (upward G A)
/-- The same, where a stream names the side that reads it. -/
def game (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (named win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
/-- The chance to reach a goal behind the screen, where no run is lost. -/
def chance (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (Crossed.unvoided party F₀ Ψ.prf (flat T) (game win (screened party A)))
variable (G) (A : Player Q T L n κ σ X (Forgery τ'))
/-- **The chance of a forgery under any of the keys**, which neither commands nor missing keys void. -/
def forgery : ℝ := chance party F₀ Ψ ((board G Q T L n).bearing.unanswered 4) A

/-! ## The solvers, around an adversary `A` that holds the screen -/
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTerms : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl (.inl .go))), .inr (.inr (default, .inl (.inl .go))))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (game ((board G Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (.inl ⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash G party F₀ A)
/-- Passes moves on, runs the ideal exchange on the drawn keys and ciphertexts `w`, and cuts a side as `Crossed.judge` does. -/
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)) →
    Prog (Move (Real (heard G Q T L n) T.suite) ⊕ Apart.Cut (τ := τ') T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (up G x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if Crossed.Free party U.2 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def alone : Apart.Cutter (heard G Q T L n) T.suite (Forgery τ') := fun x => do
  Prod.fst <$> (A x).serve (passing G party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev Book := Log (heard G Q T L n).onBoard × (ℕ → Set ℕ)
variable {G} in
/-- Passes each move and each cut on, keeps the log and answers where a party refuses. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (heard G Q T L n).onBoard) → Book G Q T L n → Lower Q T (x.Reply × Book G Q T L n)
  | .oracle (.inl z), w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below (.oracle z)
  | .oracle (.inr (.inl (.inl p))), w => .ask (.inr p) fun r => .ret (r, w)
  | .oracle (.inr (.inl (.inr _))), w => pure (False, w)
  | .oracle (.inr (.inr _)), w => pure (((default, 0), 0), w)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board G Q T L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q T.engine y then pure (some none, w) else .ask (.inl y) fun r => .ret (some (some r), w)
    else pure (none, w)
/-- The adversary against the engine's network with cut sides, which simulates the channels of the later rounds. -/
def lower : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ') := fun i => Prod.fst <$>
  (Apart.simulator 2 (alone G party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the network with no cuts, and the one against the scheme with lists over ideal preprocessing. -/
def plainly : EngineWire.Asker (rest Q Z C R).face T.engine (Forgery τ') := EngineWire.Apart.guarded T.wider (lower G party F₀ A)
def reduce : Adversary (Lists.Keys.lists G Q) (Forgery τ') := Many.translate G (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compileParts L (plainly G party F₀ A)))
/-- The bound, if `x` bounds the chance in the game of the scheme with lists and `G` keys, for `s` steps, `m` messages and `q` calls of the engine's hash. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let K := Many.later G Q Z C R; let B := compileParts L (plainly G party F₀ A)
  Engine.Shared.trapdoorTerms ν (rules n) K B + Engine.soundnessError n + Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) K B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 128 + (s + 256 * m) / 2 ^ 256 + collisions G party F₀ A + keyTerms G party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let K := Many.later G Q Z C R; let B := compileParts L (plainly G party F₀ A)
  (Engine.Shared.trapdoorTerms ν (rules n) K B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) K B - n * 2 ^ (-135 : ℝ))
/-- The calls of the reduction, and the whole values that a solver draws behind the compiler. -/
def Calls (k s m w : ℕ) : Prop :=
  (∀ i, Law.Calls Move.isOracle (reduce G party F₀ A i) k) ∧ Sends Move.isOracle (reduce G party F₀ A) (5 * s + 2 * m) ∧
  ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
    let p := (EngineWire.wiredParts L (plainly G party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
      (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
    compileParts L (plainly G party F₀ A) x = EngineWire.parted (Prod.fst <$> p) ∧
      p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m

/-! ## Claims -/
abbrev Always (p : ∀ (_ : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : Storing T) (_ : Player Q T L n κ σ X (Forgery τ')),
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ G Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s m w q d, Bounded A k s m w q d →
    p G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d
/-- **With one try this is the game of `Requests` for the adversary behind the screen.** -/
def One : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ')), forgery 1 party F₀ Ψ A = Requests.forgery party F₀ Ψ (screened party A)
/-- **A forger under any key is a forger against the scheme with lists and `G` keys** over ideal preprocessing, but for the terms of the engine, the keys and the hash. -/
def ToScheme : Prop := Always fun G Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  let B := screened party A
  forgery G party F₀ Ψ A ≤ total G party F₀ Ψ B s m (w + p) (Lists.Keys.forgery G Q C (reduce G party F₀ B))
/-- **Calls of the reduction, of the forgers against the scheme with one key, and of the solvers for the KEM, the PRF and the hash.** -/
def Counted : Prop := Always fun G Q _ C _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m w _ d => let B := screened party A
  Calls G party F₀ B k s m w ∧
  Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) (k + 1248 * s + 5) (1280 * (s + m)) d ∧
  (toHash G party F₀ B).Calls (fun _ => true) (k + 1248 * s + 5) ∧ ∀ g, let D := atKey g C (Lists.Keys.unlist C (reduce G party F₀ B))
    (∀ i, Law.Calls Move.isOracle (D i) (k + 2497 * (5 * s + 2 * m))) ∧ Sends Move.isOracle D (128 * (5 * s + 2 * m))
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and, for each guess of the key, ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun G Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → let M := 5 * s + 2 * m; k + 2497 * M + 558 * (128 * M) ≤ 2 ^ 256 → let B := screened party A
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B)))
  let bound (Y : ℕ → ℝ) := total G party F₀ Ψ B s m (w + p)
    (∑ g ∈ Finset.range G, IdealSigner.bound Q.resharings Q.attempts α (Y g) + G * Q.extra (k + 2497 * M) (128 * M))
  forgery G party F₀ Ψ A ≤ bound (fun g => IdealSigner.toLattices Q.signer (D g)) ∧
  forgery G party F₀ Ψ A ≤ bound fun g => IdealSigner.toForgery Q.signer (D g) + hashed (k + 2497 * M) (128 * M) / 2 ^ 512
/-- **In numbers**, at the caps and premises of `Active.Tries.Figure`, where `2^60` caps the listed attempts, and for any count `d` of decapsulations. -/
def Figure : Prop := Always fun G Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', let B := screened party A
  Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B))); let ν := naming L (Z.setup C R)
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgery G party F₀ Ψ A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toLattices Q.signer (D g) + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery G party F₀ Ψ A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toForgery Q.signer (D g) + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open Moulin.Engine (learning Q0) in
open Engine.Shared in
/-- **The engine's terms in one number.** If each solver against the engine's LWE problems gains `δ` at most, they cost `1.0003 · 2^93 δ`, for each `G`. -/
def Lattices : Prop := ∀ G Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ (A : Player Q T L n κ σ X (Forgery τ')) (δ : ℝ), L.tries ≤ 2 ^ 22 → n ≤ 2 ^ 62 + 2 ^ 55 →
  let ν := naming L (Z.setup C R); let ρ := rules n; let K := Many.later G Q Z C R; let B := compileParts L (plainly G party F₀ A)
  (∀ r, learning 16 Q0 6 6 ((forTrapdoor ν ρ K r).run B) ≤ δ) →
  (∀ i back, learning 1 Engine.Q 1 3 ((solving ν ρ K i back (forCk ν)).run B) ≤ δ ∧
    (∀ x, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν x)).run B) ≤ δ) ∧
    learning 1 Engine.Q 1 1 ((solving ν ρ K i back (forUk ν)).run B) ≤ δ ∧ learning 1 Engine.Q 1 177 ((solving ν ρ K i back (forSk ν)).run B) ≤ δ) →
  lattices G party F₀ A ≤ 1.0003 * 2 ^ 93 * δ
end MoulinUnaided.Requests.Tries
