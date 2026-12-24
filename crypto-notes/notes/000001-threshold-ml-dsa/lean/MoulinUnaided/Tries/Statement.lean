import MoulinUnaided.Refused.Keyed.Statement
import MoulinUnaided.Refused.Joined.Statement
/-! # Unaided Moulin on real messages, with many tries of key generation

About 4 honest key generations in 100 fail a test after the engine's final check (section 6 of specs/moulin-unaided.md), and a coordinator can stop any run. The
committee then tries again. In `Active` one try is handed over to the later rounds. Here up to `G` are, each makes a key of its own, and a forgery under any of them
counts. So `G` is at most the paper's `Q_kg`, which also counts the tries that stop earlier. All starts of tries and of resharings count against `L.tries`.

*The game* is that of `Refused/Keyed`: an active network, keys of pairs from the KEM, a screen, and no win voided by a command. Only the hand-over differs (`around`), and the
definitions from `onStore` to `game` and from `passing` to `lower` repeat those of `Active` over it. The solvers judge by the win of `Refused/Active`, the engine's solvers run
`Many.Refused.later`, the reduction ends in `ManyKeys`, and the counts are `Level.Wide`.

*Less than the protocol gives.* One committee makes all tries, with the same members and KEM keys. A retry without a party that stopped, or keys of several
committees, cannot be played. Each try spends slots for ciphertexts, and the screen refuses tries once these are spent. A refusal at the hand-over keeps `G`, which no
party does. The caps on resharings, batches, attempts, runs and starts count over all keys. All other limits are those of `Active` and `Refused/Keyed`.

*Prices.* The core and the checks after the final check are paid once for each guess of the attacked key, so each doubling of `G` costs one bit. The coordinator alone can spend
`G`, and the reading with no refusal is `G = L.tries`, or 22 bits at the cap. Tries that fail the key test cost a full term here, where
proofs/moulin-unaided-restarts.md prices them at 0.17 bit under a further rule. The other terms have no factor `G`. For ring-LWE and the final check this saves the factor of Theorem 1
of proofs/moulin-unaided.md. The terms for module-LWE, the KEM and the PRF grow with the starts and the slots, which count each try. The count of whole draws, `Ties` and
`OwnSide` are not restated. -/
noncomputable section
namespace MoulinUnaided.Active.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream Hashed closed AtCaps)
open Moulin.Engine (Crs Top)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-! ## The game -/
/-- `Joined.around`, where the store takes `G` key generations. -/
def around (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : Top (rest Q Z C R).face) → Store Z C R → Prog Oracle Oracle.Answer (x.Reply _ × Store Z C R)
  | .enter v e, w => let t := taskOf v.key e.t; let b := w.1.1
    if Many.Takes G Q C b v.sid t then (fun f => (some (), ({ Many.name G Q C b v.sid t with drawn := update b.drawn v.sid (some f) },
      update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
    else pure (some (), w)
  | x, w => Joined.around Q Z C R x w
def onStore : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => inner (around G Q Z C R x w)
  | .inr y, w => .ask (.inr (.inr y)) fun r => .ret (r, w)
/-- The protocol `Active.heard` on this store. -/
@[reducible] def heard : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore G Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def board : Model (heard G Q T L n).onBoard := capped _ Q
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
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
abbrev named (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) := readGame (board G Q T L n) C (logged win) (upward G A)
/-- The real game with the exchange and all streams of honest pairs left open. -/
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
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
/-- The chance to reach a goal behind the screen, where no run is lost. -/
def chance (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (Crossed.unvoided party F₀ Ψ.prf (flat T) (game win (Keyed.screened party A)))
variable (G) (A : Player Q T L n κ σ X (Forgery τ))
/-- **The chance of a forgery under any of the keys**, which neither commands nor missing keys void. -/
def forgery : ℝ := chance party F₀ Ψ ((board G Q T L n).bearing.unanswered 4) A

/-! ## The solvers, around an adversary `A` that holds the screen -/
def keyTerms : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (game ((board G Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash G party F₀ A)
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)) →
    Prog (Move (Real (heard G Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (up G x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if Crossed.Free party U.2 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def alone : Apart.Cutter (heard G Q T L n) T.suite (Forgery τ) := fun x => do
  Prod.fst <$> (A x).serve (passing G party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev Book := Log (heard G Q T L n).onBoard × (ℕ → Set ℕ)
variable {G} in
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
def lower : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) := fun i => Prod.fst <$>
  (Apart.simulator 2 (alone G party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the engine's network, and the one against the scheme with `G` keys over ideal preprocessing. -/
def compiled := compileParts L (EngineWire.Apart.guarded T.wider (lower G party F₀ A))
def reduce : Adversary (many G Q) (Forgery τ) := Many.translate G (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compiled G party F₀ A))
/-- The bound, if `x` bounds the chance in the game of the scheme with `G` keys, for `s` steps, `m` messages and `q` calls of the engine's hash.
The term `2^-129` pays for `2^190` calls of the hash of commitments. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let K := Many.Refused.later G Q Z C R; let B := compiled G party F₀ A
  Engine.Shared.trapdoorTerms ν (rules n) K B + Engine.soundnessError n + Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) K B + x) +
    EngineWire.guesses T.engine m q + (1 / 2 ^ 149 + 1 / 2 ^ 129) + (s + 256 * m) / 2 ^ 256 + collisions G party F₀ A + keyTerms G party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let K := Many.Refused.later G Q Z C R; let B := compiled G party F₀ A
  (Engine.Shared.trapdoorTerms ν (rules n) K B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) K B - n * 2 ^ (-135 : ℝ))

/-! ## Claims -/
abbrev Always (p : ∀ (_ : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : MadeKeys.Storing T) (_ : Player Q T L n κ σ X (Forgery τ)),
    ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ G Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s m w q, Level.Wide A k s m w q →
    p G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q
/-- **With one try this is the game of `Refused/Keyed`.** -/
def One : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)), forgery 1 party F₀ Ψ A = Keyed.forgery party F₀ Ψ A
/-- **A forger under any key gives forgers against the scheme with one key**, one for each guess. -/
def ToScheme : Prop := Always fun G Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p => Z.Ok C → Injective party →
  let B := Keyed.screened party A
  forgery G party F₀ Ψ A ≤ total G party F₀ Ψ B s m (w + p) (∑ g ∈ Finset.range G, MoulinUnaided.Refused.forgery Q C (atKey g C (reduce G party F₀ B)))
/-- **Calls of the reductions and of the solvers for the KEM, the PRF and the hash**, if the holder of one KEM key decapsulates `d` ciphertexts at most. -/
def Counted : Prop := Always fun G Q _ C _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ => let B := Keyed.screened party A; let M := 5 * s + 2 * m
  (∀ g, (∀ i, Law.Calls Move.isOracle (atKey g C (reduce G party F₀ B) i) (k + 39 * M)) ∧ Sends Move.isOracle (atKey g C (reduce G party F₀ B)) (2 * M)) ∧
  ∀ d, (∀ j x, (A x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) →
    Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
    (toHash G party F₀ B).Calls (fun _ => true) (k + 39 * s + 5)
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and, for each guess, ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun G Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 1155 * (5 * s + 2 * m) ≤ 2 ^ 256 → let B := Keyed.screened party A; let M := 5 * s + 2 * m
  let D g := reduction Q C (atKey g C (reduce G party F₀ B))
  let bound (Y : ℕ → ℝ) := total G party F₀ Ψ B s m (w + p)
    (∑ g ∈ Finset.range G, IdealSigner.bound Q.resharings Q.attempts α (Y g) + G * Q.extra (k + 39 * M) (2 * M))
  forgery G party F₀ Ψ A ≤ bound (fun g => IdealSigner.toLattices Q.signer (D g)) ∧
  forgery G party F₀ Ψ A ≤ bound fun g => IdealSigner.toForgery Q.signer (D g) + hashed (k + 39 * M) (2 * M) / 2 ^ 512
/-- **In numbers**, at the caps of `OneKey.Figure` and the premises of `Active.Figure` on the KEM, with `2^190` calls of the oracles and `2^200` calls of the engine's hash for one part,
as in `Keyed.Figure`. Each try costs one term for the core and `2^-71`. The term `lattices` sums `2^93` advantages at most. Tries and resharings
share the cap of `2^22` starts. -/
def Figure : Prop := Always fun G Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p => ∀ ε ε', let B := Keyed.screened party A
  Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D g := reduction Q C (atKey g C (reduce G party F₀ B)); let ν := naming L (Z.setup C R)
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgery G party F₀ Ψ A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toLattices Q.signer (D g) + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery G party F₀ Ψ A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toForgery Q.signer (D g) + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open Moulin.Engine (learning Q0) in
open Engine.Shared in
/-- **The engine's terms in one number.** If each solver against the engine's LWE problems gains `δ` at most, they cost `1.0003 · 2^93 δ`, for each `G`. -/
def Lattices : Prop := ∀ G Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ (A : Player Q T L n κ σ X (Forgery τ)) (δ : ℝ), L.tries ≤ 2 ^ 22 → n ≤ 2 ^ 62 + 2 ^ 55 →
  let ν := naming L (Z.setup C R); let ρ := rules n; let K := Many.Refused.later G Q Z C R; let B := compiled G party F₀ A
  (∀ r, learning 16 Q0 6 6 ((forTrapdoor ν ρ K r).run B) ≤ δ) →
  (∀ i back, learning 1 Engine.Q 1 3 ((solving ν ρ K i back (forCk ν)).run B) ≤ δ ∧
    (∀ x, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν x)).run B) ≤ δ) ∧
    learning 1 Engine.Q 1 1 ((solving ν ρ K i back (forUk ν)).run B) ≤ δ ∧ learning 1 Engine.Q 1 177 ((solving ν ρ K i back (forSk ν)).run B) ≤ δ) →
  lattices G party F₀ A ≤ 1.0003 * 2 ^ 93 * δ
end MoulinUnaided.Active.Tries
