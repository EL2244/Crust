import Graupel.Turns.Request.Statement.Scheme
import Graupel.Statement.LastMessage.Claim
import Graupel.Statement.OneMore.Claim
import Graupel.Statement.Strong.Claim
/-! # Graupel with the response on request: the bounds on forgery

Each bound on forgery for Graupel holds for the form on request, with the same terms. The terms are read at the relay of
the adversary, which plays Graupel's game. The relay runs the adversary once, passes its oracle calls and its messages
of Graupel on, keeps the shares of z that Graupel's parties send, and answers requests for a share and orders itself.
Its own steps write, read and erase entries of a table. It keeps one share of 4,960 bytes and one digest of 64 bytes for
each party and attempt that was not yet asked for or dropped, and two digests for each party and signing run. This grows
by at most 281,344 bytes a message, and stays under 2 ^ 79.3 bytes at the caps. No claim counts this memory or any
time. M counts the moves that are no oracle calls, refused or not, apart from requests for a share and orders. These may
come in any number, since the relay answers them itself. An order is cheap only with a table keyed by view, since as
written it reads a party's whole store.
Transfers carries the other claims on Graupel's forgers in the same way (standard problems in place of terms, costs and
named solvers). Request/Carried/Statement states the forms with standard problems (FromStandard), and that the relay meets the premises of the others (Meets).
Graupel across resharing is another scheme, and has no form here.

The premises and limits are those of the claims on Graupel.
* They take a dealer, random oracles, N ≤ 128, fewer than T static corruptions, 2 ^ 64 blocks, 2 ^ 60 attempts and the
  premise E.Correct ε. An evaluator that passes no block meets this premise, so no rate of signing follows.
* Circular security, the generator, the lock's problem and ε are no standard problems, and the key-only forger sees all
  of t.
* No bound is under ε + 2 ^ (-136.6), so at the circuit's ε = 2 ^ (-130.9) the claims show about 131 bits at most. Take
  this ε, 2 ^ 84 oracle calls, 2 ^ 64 messages, 2 ^ (-128) for key-only forgery and 0 for all other advantages. Then the
  classical bound is at most 2 ^ (-126.9) at the opening and 2 ^ (-125.8) at the locks (Graupel/Witness/BoundSpec and
  LossSpec, where Searched sets 2 ^ (-128) beside a search and the higher price of lattice attacks).
* With the same ε and messages and all advantages 0, the bounds at both moments are near 2 ^ (-125.9) for 2 ^ 128
  classical calls, and near 2 ^ (-123.9), 2 ^ (-91.9) and 2 ^ (-59.9) for 2 ^ 64, 2 ^ 96 and 2 ^ 128 quantum calls at depth
  2 ^ 64. These four figures come from code/calc/graupel/lean_bounds.py, and no claim proves them. The strong bound has a further term, which voids it from about
  2 ^ 192.5 calls, and its quantum form from about 2 ^ 188.5 classical calls or d q ^ 2 near 2 ^ 378 (the same script, and Collisions in LossSpec).

The form on request adds these.
* The counts at the last message now fall at the locks. So a message counts as signed, and an attempt excuses a
  signature or a commitment hash, once all honest signers have sent their locks, on an attempt that was accepted or not,
  on a true value or not, and also if no share of z ever leaves. One request to sign excuses up to 56 signatures or
  hashes. No bound counts at the request for a share. Release counts at a pass.
* The same bounds hold for each other choice of keep and serve (AnyStore in Witness/Spec), so a drop earns no guarantee.
  A message still counts as signed after an order or a new opening has dropped its shares. No claim shows when an
  approval ends.
* No claim covers the test on the summed lock by which a coordinator asks for shares on a pass alone, or the bytes that this saves. -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

abbrev Player (α : Type) := Threshold.Adversary (scheme F T N) α
/-- The adversary against Graupel that the relay makes of A. -/
def relay (A : Player F T N α) : Threshold.Adversary (Graupel.scheme F T N) α := (rule F T N).relay.run A
/-- A makes at most qH oracle calls and sends at most M messages, beside requests for a share and orders. -/
def Bounded (A : Player F T N α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (rule F T N).isMessage (A x) M
/-- The relay forges in Graupel's games with the chance of A, within the same bounds on oracle calls and messages.
Requests for a share and orders cost it no message. -/
def Transfers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ moment A, forge F T N moment C A = Graupel.forge F T N moment C (relay F T N A)) ∧
  (∀ A, forgeMore F T N C A = Graupel.forgeMore F T N C (relay F T N A)) ∧
  (∀ A, forgeStrong F T N C A = Graupel.forgeStrong F T N C (relay F T N A)) ∧
  ∀ α, Counts ((rule F T N).relay (α := α)) 1 ∧ Lifts ((rule F T N).relay (α := α)) ∧ (rule F T N).Absorbs α

/-! ## Classical adversaries -/
/-- The premises that all bounds share, for adversaries with outputs in α. -/
def ForClassical (α : Type) (p : ∀ {E : Evaluator} (F : Primitives E) (T N : ℕ), Finset Party → ℝ → Player F T N α → ℕ → ℕ → Prop) :
    Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Player F T N α) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M → p F T N C ε A qH M
/-- The bound of Graupel.Unforgeable, for a message that is not opened. -/
def Unforgeable : Prop := ForClassical _ fun F T N C ε A qH M => let A' := relay F T N A
  forge F T N .opened C A ≤ bound (calls qH M) ε (Graupel.advPrf F T N C A' .opened + advCollision F T N C A')
    (Graupel.advOpening F T N C A' + Graupel.advCircular F T N C A' + Graupel.advGenerator F T N C A' +
      Graupel.advLock F T N C A') (Graupel.advForgery F T N C A')
/-- The bound of Graupel.UnforgeableAtLastMessage, counted at the locks. -/
def UnforgeableAtLocks : Prop := ForClassical _ fun F T N C ε A qH M => let A' := relay F T N A
  forge F T N .answered C A ≤ bound (calls qH M) ε (Graupel.advPrf F T N C A' .answered + advCollision F T N C A')
    (LastMessage.machinery F T N C A') (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')
/-- The bound of Graupel.OneMoreUnforgeable, counted at the locks, for a list of at most n signatures. -/
def OneMoreUnforgeable : Prop := ForClassical _ fun F T N C ε A qH M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  let A' := OneMore.packed F T N n (relay F T N A)
  forgeMore F T N C A ≤ OneMore.advMsis F T N C n (relay F T N A) + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.StronglyUnforgeableAtLastMessage, counted at the locks. -/
def StronglyUnforgeable : Prop := ForClassical _ fun F T N C ε A qH M =>
  let A' := Marked.first F T N (relay F T N A); let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N (relay F T N A)) + n ^ 2 / 2 ^ 387 + bound n ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')

/-! ## Quantum adversaries -/
/-- A quantum program in the interface of the game on request. It calls the random oracles in superposition, and its
messages are classical. -/
abbrev QuantumPlayer (α : Type) :=
  Quantum.Attacker (Table × (Party → Option (State E × Store))) (Move (scheme F T N)) Move.Reply α
/-- The quantum program that runs B once under the relay's code, on the registers of B. -/
def quantumRelay (B : QuantumPlayer F T N α) : Quantum.Attacker (Given E) (Move (Graupel.scheme F T N)) Move.Reply α :=
  B.inside (rule F T N).relay
/-- The shared premises. B makes at most q calls in superposition in at most d layers and at most h classical oracle
calls, and sends at most M messages, beside requests for a share and orders. -/
def ForQuantum (α : Type) (p : ∀ {E : Evaluator} (F : Primitives E) (T N : ℕ), Finset Party → ℝ → QuantumPlayer F T N α →
    (q d h M : ℕ) → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumPlayer F T N α) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (rule F T N).isMessage (B.shadow x) M) → p F T N C ε B q d h M
/-- The bound of Graupel.QuantumUnforgeable, for a message that is not opened. -/
def QuantumUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N B).shadow
  forge F T N .opened C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε
    (Graupel.advPrf F T N C A' .opened + advCollision F T N C A')
    (Graupel.advOpening F T N C A' + Graupel.advCircular F T N C A' + Graupel.advGenerator F T N C A' +
      Graupel.advLock F T N C A') (Graupel.advForgery F T N C A')
/-- The bound of Graupel.QuantumUnforgeableAtLastMessage, counted at the locks. -/
def QuantumUnforgeableAtLocks : Prop := ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N B).shadow
  forge F T N .answered C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε
    (Graupel.advPrf F T N C A' .answered + advCollision F T N C A') (LastMessage.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')
/-- The bound of Graupel.QuantumOneMoreUnforgeable, counted at the locks, for a list of at most n signatures. -/
def QuantumOneMoreUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M => ∀ n,
  (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A := (quantumRelay F T N B).shadow; let A' := OneMore.packed F T N n A
  forgeMore F T N C B.shadow ≤ OneMore.advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.QuantumStronglyUnforgeableAtLastMessage, counted at the locks. -/
def QuantumStronglyUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M =>
  let A := (quantumRelay F T N B).shadow; let A' := Marked.first F T N A
  let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
  forgeStrong F T N C B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 + quantumBound D ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')

/-! ## The converse -/
/-- After the locks, ask for the share of each of the 56 attempts of the run's batch, and join the answers to the locks. -/
def askAll : (rule F T N).Recall where
  asks run y s := match y with | .locks _ => List.ofFn (.response (s.session run).1) | _ => []
  join y l := match y with
    | .locks x => .responseShares fun a => (x a).bind fun u => match l[a.val]? with | some (.response z) => some (u, z) | _ => none
    | y => read y
/-- The adversary against the form on request that asks for each share at once. -/
def atOnce (A : Threshold.Adversary (Graupel.scheme F T N) α) : Player F T N α := (askAll F T N).atOnce.run A
/-- The form on request is no harder to attack than Graupel. Each adversary against Graupel keeps its chance, within the
same bound on oracle calls and 57 times the bound on messages, where the requests for a share are counted. -/
def Converse : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ moment A, forge F T N moment C (atOnce F T N A) = Graupel.forge F T N moment C A) ∧
  (∀ A, forgeMore F T N C (atOnce F T N A) = Graupel.forgeMore F T N C A) ∧
  (∀ A, forgeStrong F T N C (atOnce F T N A) = Graupel.forgeStrong F T N C A) ∧
  ∀ α, Counts ((askAll F T N).atOnce (α := α)) 57 ∧ Lifts ((askAll F T N).atOnce (α := α))
end Graupel.OnRequest
