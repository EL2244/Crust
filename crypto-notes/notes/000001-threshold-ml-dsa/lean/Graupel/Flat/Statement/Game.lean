import Graupel.Flat.Statement.Steps
import Common.Threshold
/-! # Flat Graupel in the security game for threshold signatures

The model has a dealer, one committee, static corruption of fewer than T parties, at most 2 ^ 64 blocks, counted at each
honest party's P1, and at most 2 ^ 60 prepared attempts, each counted at its first honest P3. A step past a cap is
refused, and each P3 asks for room for 56 more attempts, so the last 56 may stay unused. The key serves this form
alone. A message counts as signed once an attempt on it is released: all honest signers of one request have sent R3 on
the same inputs of both pads, for the true gate key and the true value v, which the rejection test accepts. The game
keeps the dealer's keys and reads these three values in the clear. A released attempt need not give a signature: no party
checks the sums W, and the tests on the norm of z and on the hints come later. The message counts as signed all the same.

The game runs 128 machines. Those numbered N or more take part in no task, hold shares too, and count among the corrupt
parties if the adversary names them. A message is the formatted string M' of FIPS 204's internal functions.

The game does not model repeated randomness, copied or restored state (if all honest signers are restored to their state after R1, two runs on two reported gate
keys give s₁ with no approval), the dealer's seeds (Seeded treats those of ρ and the signing key) and samplers,
builds that are updated, draw coins or differ in the test of a block, the read-outs, c s₁, the matrices or the noise,
centres that read more than the value and its Origin, key generation with no dealer, resharing, adaptive corruption,
quantum calls, or side channels. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold

/-- A command names a task, or a batch with some of its attempts. -/
abbrev types : Types where
  Id := Party
  Card := Party
  Pub := Table
  Key := PK
  Msg := Bytes
  Sig := Sig
  Label := Unit
  Aux := Task ⊕ Digest × Finset Attempt
  Mark := Mark
/-- Any T of the parties 0 to N - 1 sign. -/
def committee (T N : ℕ) : Committee types := ⟨T, {j | j.val < N}, ()⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The table's hash. -/
def Primitives.name (pub : Published) : Digest := F.hash (.table pub)
/-- The first state of party i, for the shares and a key for each pair i ≤ j. -/
def dealt (table : Table) (share : Party → RQ) (K : Party × Party → Key) (i : Party) : State E :=
  ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N), share i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
/-- The points of a random polynomial of degree T - 1 with the value 0 at 0. -/
def zeroShares : PMF (Party → RQ) :=
  (unif (Fin (T - 1) → RQ)).map fun a i => ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
/-- The dealer shares the opening key by a random polynomial of degree T - 1. -/
def deal : Prog Oracle Oracle.Ans (Table × (Party → State E) × Keys) := do
  let κ ← keyGen (fun z => call (Sum.inl (Sum.inr z))) F.name
  let z ← sample (zeroShares T); let K ← sample (unif (Party × Party → Key))
  pure (κ.2, dealt F T N κ.2 (fun i => ringElement κ.1.ok + z i) K, κ.1)
/-- How the calls of a party's code are answered. -/
def primitives (keys : Party → Key) : (x : Call E) → Prog Oracle Oracle.Ans x.Ans
  | .oracle z => call z
  | .hash x => pure (F.hash x)
  | .prf j x => pure (F.prf (keys j) x)
/-- The input that a command or a message gives to a run. Messages cannot start a run, and a request must name the
party's own key and committee. -/
def input (p : Secrets) : Command types ⊕ Input → Option Input
  | .inl (.other (.inl t)) => some (.start t)
  | .inl (.sign ⟨h, signers, msg, .inr (rid, I)⟩) =>
      if h = ⟨p.table.pk, committee p.T p.N⟩ then some (.sign signers rid I msg) else none
  | .inl _ | .inr (.start _) | .inr (.sign ..) => none
  | .inr x => some x
/-- At R3 a party notes one release for each attempt that it answers. -/
def notes : Output → List (Note types)
  | .responseShares x => (List.finRange 56).filterMap fun a => (x a).map fun y => .release y.1
  | _ => []
/-- The scheme for the acts X p of the party with the secrets p. -/
def schemeOf (X : Secrets → Acts (Call.Ans (E := E)) E) : Scheme types Oracle Oracle.Ans where
  In := Input
  Out := Output
  State := State E
  Shared := Keys
  setup := deal F T N
  card _ i := i
  given pub h := h = ⟨pub.pk, committee T N⟩
  coins := pure ()
  step _ r x _ s := onOracles <| (input s.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, notes y.1), y.2)) <$> (step (X s.secrets) s r x).via (primitives F s.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Sum.inl (Top.inner (.inl (.H x))))) 55 pk msg σ
variable (X : Secrets → Acts (Call.Ans (E := E)) E)
/-- The blocks that honest parties were asked to start, counted at each party. -/
def blocks (w : Log (schemeOf F T N X)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.inl t))) .. => t.extra.val + 1 | _ => 0).sum
/-- The attempts for which an honest party has sent P3. -/
def prepared (w : Log (schemeOf F T N X)) : Set Name :=
  {τ | ∃ i run x y n, .step i run x (Output.bodies τ.1 y) n ∈ w.events ∧ (y τ.2).isSome}
/-- Static corruption of fewer than T parties and the two caps. A step P3 runs only if 56 more attempts fit. -/
def modelOf : Model (schemeOf F T N X) where
  tolerates c B := #B < c.T
  allows w i run x := blocks F T N X (w.add (.step i run x Output.refused [])) ≤ 2 ^ 64 ∧
    ∀ o, x = .inr (Input.coinOpeners o) → (prepared F T N X w).ncard + 56 ≤ 2 ^ 60
/-- The mark names the true gate key and the true value v, and the rejection test accepts. -/
def Mark.Holds (κ : Keys) (y : Mark) : Prop :=
  let b := (generate (seedOf κ.sk) y.streams).1; let k := y.lock.attempt.position
  let r := rejectionTest b k y.pick.2 κ.s κ.Γ
  y.report.Names (gateKey b k) ∧ y.value = r.1 ∧ r.2 (rangeOf y.value)
/-- A valid signature on a message with no released attempt (TS-UF-4 in the hierarchy of Bellare, Tessaro and Zhu, read
at the release). -/
def goalOf : Goal (schemeOf F T N X) (Forgery types) := fun f g => do
  pure ((← (modelOf F T N X).valid g.log 4 f) ∧
    ∀ y : Mark, y.Holds g.shared → (modelOf F T N X).New g.log (g.log.Released y) true 4 f)
/-- The chance that A forges, with the parties of C corrupt. -/
def forgeOf (C : Finset Party) (A : Adversary (schemeOf F T N X) (Forgery types)) : ℝ :=
  (modelOf F T N X).adv (.random Oracle.dist) C (goalOf F T N X) A

/-! ## The scheme itself, in which each party runs its own acts -/
abbrev scheme := schemeOf F T N Acts.own
abbrev model := modelOf F T N Acts.own
abbrev goal := goalOf F T N Acts.own
abbrev Adversary := Threshold.Adversary (scheme F T N) (Forgery types)
abbrev forge := forgeOf F T N Acts.own
end Graupel.Flat
