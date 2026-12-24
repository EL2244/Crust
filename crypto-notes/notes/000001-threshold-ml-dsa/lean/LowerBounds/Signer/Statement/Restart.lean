import LowerBounds.Copies.Statement.Nonce
/-! # What restarts cost a signer

A signer prepares an *object*, such as a shared nonce, and *spends* it when it releases a response
$\mathbf{z} = c\mathbf{s}_1 + \mathbf{y}$. The claims say who must know the object for this to be safe, how many
restarts void a prepared object, and that a restart lets a party sign twice. No claim asks that a response verifies, and
the attacks on objects end at the key $\mathbf{s}_1$, with no forger.

**The model.** A party runs its code in steps. A step reads the party's state, the messages that the network delivers,
a public input (the chain and the clock) and a fresh coin. It returns a new state, messages to parties and public posts.
Links are private, authenticated and keep order, and the network chooses how many waiting messages each step gets. A
restart starts the party from its files, and the network drops what the party had sent and not yet delivered. A *world*
is a choice of all keys and coins.

**Spending.** For the claims on objects, the code is the part of the design that makes, moves and combines the points
of the object, with the pads and seeds that enter them. The response is a sum of answers. Each answer is a key term plus
an object term, and the party computes the object term from its state and public data. The claims ask nothing else of
the key terms or of the code. Checks only decide which steps take place, so they lie in the schedule, which may depend
on public data. No step reads posts. A chain whose records carry padded points is one more party, which gets and passes
on the records as messages, and whose state and messages are public.

**The attacks** are written out, and each claim holds world by world. The corrupt sets are fixed before the world.
Corrupt parties run the honest code, and in the last claim they go back once to an earlier state. -/
namespace LowerBounds.Signer.Restart
open Finset Function

/-- The code of the parties `P`, the files within a state, and the start from files. -/
structure Design (P : Type) where
  (State Files Msg Shown Coin : Type)
  step : P → State → (P → List Msg) → Shown → Coin → State × (P → List Msg) × List Msg
  files : State → Files
  boot : P → Files → State

variable {P : Type} [DecidableEq P] (D : Design P)

/-- A step of a party, which gets the first `pick q` messages that wait from each party `q`, or its restart. -/
inductive Event where
  | step (who : P) (pick : P → ℕ) (shown : D.Shown)
  | restart (who : P)

/-- The slot of a party: its state, and what it has sent to each party and the network has not yet delivered. -/
structure Slot where
  state : D.State
  sent : P → List D.Msg

/-- A moment of a run: the slots, and the public posts with their authors. -/
structure Cfg where
  slot : P → Slot D
  posts : List (P × D.Msg)

variable {D}

/-- The parties of `R` start again from their files, and what they had not delivered is lost. -/
def restart (R : Finset P) (c : Cfg D) : Cfg D :=
  ⟨fun p => if p ∈ R then ⟨D.boot p (D.files (c.slot p).state), fun _ => []⟩ else c.slot p, c.posts⟩

/-- One event. -/
def act (c : Cfg D) (coin : D.Coin) : Event D → Cfg D
  | .restart p => restart {p} c
  | .step p pick shown =>
    let r := D.step p (c.slot p).state (fun q => ((c.slot q).sent p).take (pick q)) shown coin
    let rest := fun q => update (c.slot q).sent p (((c.slot q).sent p).drop (pick q))
    ⟨fun q => if q = p then ⟨r.1, fun d => rest p d ++ r.2.1 d⟩ else ⟨(c.slot q).state, rest q⟩,
      c.posts ++ r.2.2.map fun m => (p, m)⟩

/-- A schedule, whose events take the coins of the tape in order. -/
def run : List (Event D) → (ℕ → D.Coin) → Cfg D → Cfg D
  | [], _, c => c
  | e :: es, tape, c => run es (fun n => tape (n + 1)) (act c (tape 0) e)

/-- All parties start from their files, and nothing has been sent. -/
def launch (disk : P → D.Files) : Cfg D := ⟨fun p => ⟨D.boot p (disk p), fun _ => []⟩, []⟩

/-- The parties of `S` have no event and none of their messages arrives. They are silent, or the network delays them. -/
def Apart (S : Finset P) (es : List (Event D)) : Prop :=
  ∀ e ∈ es, match e with
    | .step p pick _ => p ∉ S ∧ ∀ q ∈ S, pick q = 0
    | .restart p => p ∉ S

/-! ## Who must hold an object -/

/-- A spending in the world `ω`, seen from a moment of the run: the public data, the moment, the events from there to
the answers with their coins, the parties that answer, and the two terms of each answer. -/
structure Spending (D : Design P) (Ω Pub M : Type) where
  pub : Ω → Pub
  moment : Ω → Cfg D
  later : Pub → List (Event D)
  tape : Ω → ℕ → D.Coin
  answer : Pub → Finset P
  keyTerm : Ω → P → M
  term : Pub → P → D.State → M

namespace Spending
variable {Ω Pub M : Type} [AddCommGroup M] (σ : Spending D Ω Pub M)

/-- The states at the answers, when the later events run from `c` on the coins `tape`. -/
def final (π : Pub) (tape : ℕ → D.Coin) (c : Cfg D) (p : P) : D.State := ((run (σ.later π) tape c).slot p).state
/-- The object's part: the sum of the object terms. -/
def part (π : Pub) (tape : ℕ → D.Coin) (c : Cfg D) : M := ∑ p ∈ σ.answer π, σ.term π p (σ.final π tape c p)
/-- The response: the sum of the answers. -/
def response (ω : Ω) : M :=
  ∑ p ∈ σ.answer (σ.pub ω), (σ.keyTerm ω p + σ.term (σ.pub ω) p (σ.final (σ.pub ω) (σ.tape ω) (σ.moment ω) p))
/-- The sum of the key terms, which is $c\mathbf{s}_1$ in a correct design. -/
def keyPart (ω : Ω) : M := ∑ p ∈ σ.answer (σ.pub ω), σ.keyTerm ω p

/-- The object was prepared before the moment: coins that are drawn later do not change its part. This is all that the
claims use of an object. It leaves out a response to which a party adds fresh noise after the moment. -/
def Prepared (ω : Ω) : Prop :=
  ∀ tape, σ.part (σ.pub ω) tape (σ.moment ω) = σ.part (σ.pub ω) (σ.tape ω) (σ.moment ω)
/-- The parties of `S` take no part after the moment. -/
def Silent (S : Finset P) : Prop := ∀ π, Apart S (σ.later π) ∧ Disjoint (σ.answer π) S
/-- Outside `S`, only the parties of `W` hold the object at the moment: the rule `g` computes the slot of each other
party from public data. So a party with a pad or seed that enters the object is a holder, and a message under way
counts for its sender. -/
def HeldBy (W S : Finset P) (g : Pub → P → Slot D) (ω : Ω) : Prop :=
  ∀ p, p ∉ W → p ∉ S → (σ.moment ω).slot p = g (σ.pub ω) p

/-- The attack. It reads the slots of `W` at the moment and the public data, fills the other slots by `g`, runs the
later events once on coins of its own, and adds the object terms. Its cost is one run of `g` and of these events. -/
def replay (W : Finset P) (g : Pub → P → Slot D) (coins : ℕ → D.Coin) (π : Pub) (seen : W → Slot D) : M :=
  σ.part π coins ⟨fun p => if h : p ∈ W then seen ⟨p, h⟩ else g π p, []⟩
/-- What the attack returns in the world `ω`. -/
def guess (W : Finset P) (g : Pub → P → Slot D) (coins : ℕ → D.Coin) (ω : Ω) : M :=
  σ.replay W g coins (σ.pub ω) fun p => (σ.moment ω).slot p
/-- The response less the attack's value is the sum of the key terms, whatever coins the attack uses. -/
def Opens (W : Finset P) (g : Pub → P → Slot D) (ω : Ω) : Prop :=
  ∀ coins, σ.response ω - σ.guess W g coins ω = σ.keyPart ω
/-- The response is the sum of the key terms plus the value of the object, such as the nonce $\mathbf{y}$. -/
def Correct (value : Ω → M) (ω : Ω) : Prop := σ.response ω = σ.keyPart ω + value ω

end Spending

/-- **The holders open the response.** Take a moment at which only `W` holds a prepared object, among the parties that
still take part. Then the slots of `W` at that moment open each later response, also when `W` passes points to others in
between. The run is the same when `W` is corrupt and `S` is honest and delayed. So no response is safe after a moment
with at most `f` such holders. This reading needs that `pub` is what an outsider sees, that `g`, `later`, `answer`
and `term` are cheap to compute, and that one rule `g`, fixed before the world, serves all worlds. If a coin picks the holders, the attack wins in the worlds where it picks `W`. -/
def Holders : Prop :=
  ∀ (P : Type) [DecidableEq P] (D : Design P) (Ω Pub M : Type) [AddCommGroup M] (σ : Spending D Ω Pub M)
    (W S : Finset P) (g : Pub → P → Slot D) (ω : Ω), σ.Silent S → σ.HeldBy W S g ω → σ.Prepared ω → σ.Opens W g ω

/-- **The stall.** Take such a moment in two worlds that show the same public data and the same slots of `W`. If the
object has different values in them, the response is correct in one of them at most. So where these data fit each
value, as `f` points of a polynomial of degree `f` do, no schedule spends the object. Where they fix the value, the
claim says nothing, and `Holders` gives the attack. -/
def Stall : Prop :=
  ∀ (P : Type) [DecidableEq P] (D : Design P) (Ω Pub M : Type) [AddCommGroup M] (σ : Spending D Ω Pub M)
    (W S : Finset P) (g : Pub → P → Slot D) (value : Ω → M) (ω ω' : Ω),
    σ.Silent S → σ.HeldBy W S g ω → σ.HeldBy W S g ω' → σ.Prepared ω → σ.pub ω = σ.pub ω' →
    (∀ p ∈ W, (σ.moment ω).slot p = (σ.moment ω').slot p) → σ.Correct value ω → σ.Correct value ω' → value ω = value ω'

/-- **The key, for an invertible challenge.** The attack ends with one division. -/
def KeyUnit : Prop :=
  ∀ (P : Type) [DecidableEq P] (D : Design P) (Ω Pub R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (σ : Spending D Ω Pub M) (W : Finset P) (g : Pub → P → Slot D) (ω : Ω) (c : R) (s : M),
    σ.Opens W g ω → σ.keyPart ω = c • s → IsUnit c → ∀ coins, Ring.inverse c • (σ.response ω - σ.guess W g coins ω) = s

open Common LowerBounds.Copies in
/-- **The key, at ML-DSA-65.** For a short key every nonzero challenge will do. The attack's value is the response to
the challenge 0 on the same nonce, so it divides as for two challenges, over the rationals. The challenge has absolute
sum at most 49, as in ML-DSA-65, and the key's coefficients may be as large as 42,757, where the standard's are at most
4. -/
def KeyShort : Prop :=
  ∀ (P : Type) [DecidableEq P] (D : Design P) (Ω Pub : Type) (n : ℕ) (σ : Spending D Ω Pub (Vec n Fq)) (W : Finset P)
    (g : Pub → P → Slot D) (ω : Ω) (c : Fin 256 → ℤ) (s : Vec n ℤ),
    σ.Opens W g ω → σ.keyPart ω = scale c (modq s) → c ≠ 0 → ∑ k, |c k| ≤ 49 → size s ≤ 42757 →
    ∀ coins, extractMod c 0 (σ.response ω) (σ.guess W g coins ω) = fun i => (s i : ℚ)

/-! ## Restarts void prepared objects -/

/-- The party of an event. -/
def Event.who : Event D → P
  | .step p _ _ | .restart p => p

/-- Events in order, each with its coin. -/
def play (es : List (Event D × D.Coin)) (c : Cfg D) : Cfg D := es.foldl (fun c e => act c e.2 e.1) c

/-- **Order.** While no message passes between `Y` and the others, the events of `Y` may come after all others, and each
slot ends as before. -/
def Reorder : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (D : Design P) (Y : Finset P) (es : List (Event D × D.Coin)) (c : Cfg D),
    (∀ e ∈ es, Apart Y [e.1] ∨ Apart Yᶜ [e.1]) →
    (play es c).slot = (play (es.filter fun e => e.1.who ∈ Y) (play (es.filter fun e => e.1.who ∉ Y) c)).slot

/-- **Restarts.** There are `3f + 1` parties beside those of `B`, which stand for the chain.
* The network cuts `f` parties `Y` off from the launch on, so the others prepare alone in the events `early`. The events
  of `Y` in this time are listed after the moment, as `Reorder` allows.
* Then the parties of `R` restart and those of `S` fall silent, with `|S| + |R| > f`.
* Disks give nothing of the object: the rule `start` computes from public data the states in which `Y` and `R` start.
* The rule `chain` computes the slots of `B` from public data. Both rules are read as `g` is in `Holders`.

Then the other parties `W` number `2f + 1 - |S| - |R| ≤ f`, and they alone hold what was prepared so far, for as long
as `S` stays silent and however fast the network then is. So they open each response that spends such an object. For
bare points of degree `f` the bound acts through `Stall`: the slots of `W` do not fix the value, and no correct response
follows. Where seeds or short pad keys fix it, a safe design releases none. The claim limits progress when `S` has at most `f` parties. That a design must prepare
without `Y` and go on without `S` follows from the rule that nothing waits for more than `N - f` parties, and is not
part of the claim. -/
def Restarts : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (f : ℕ) (B Y S R : Finset P) (D : Design P) (Ω Pub M : Type)
    [AddCommGroup M] (σ : Spending D Ω Pub M) (early : Pub → List (Event D)) (start : Pub → P → D.State)
    (chain : Pub → P → Slot D),
    Fintype.card P = 3 * f + 1 + #B → #Y = f → List.Pairwise Disjoint [B, Y, S, R] → f < #S + #R →
    (∀ π, Apart Y (early π)) → σ.Silent S →
    let W := (B ∪ Y ∪ S ∪ R)ᶜ
    let g : Pub → P → Slot D := fun π p => if p ∈ B then chain π p else ⟨start π p, fun _ => []⟩;
    #W + #S + #R = 2 * f + 1 ∧ #W ≤ f ∧ ∀ (ω : Ω) (disk : P → D.Files) (coins : ℕ → D.Coin),
      let c := run (early (σ.pub ω)) coins (launch disk)
      σ.moment ω = restart R c → (∀ p ∈ Y, D.boot p (disk p) = start (σ.pub ω) p) →
      (∀ p ∈ R, D.boot p (D.files (c.slot p).state) = start (σ.pub ω) p) → (∀ p ∈ B, c.slot p = chain (σ.pub ω) p) →
      σ.HeldBy W S g ω ∧ (σ.Prepared ω → σ.Opens W g ω)

/-! ## A restart lets a party sign twice -/

/-- The parties that have posted the statement `a`. -/
def signers [Fintype P] [DecidableEq D.Msg] (c : Cfg D) (a : D.Msg) : Finset P := univ.filter fun p => (p, a) ∈ c.posts

/-- The corrupt parties `C` go back to what they held in `c₀`. -/
def rewind (C : Finset P) (c₀ c : Cfg D) : Cfg D := ⟨fun p => if p ∈ C then c₀.slot p else c.slot p, c.posts⟩

/-- The attack. It runs the first schedule, restarts `j`, sets `C` back, and runs the second schedule. -/
def twice (C : Finset P) (j : P) (es es' : List (Event D)) (tape tape' : ℕ → D.Coin) (c₀ : Cfg D) : Cfg D :=
  run es' tape' (rewind C c₀ (restart {j} (run es tape c₀)))

/-- The public inputs that the parties outside `G` are shown, in order. -/
def shown (G : Finset P) (es : List (Event D)) : List D.Shown :=
  es.filterMap fun | .step p _ s => if p ∈ G then none else some s | .restart _ => none

/-- **Signing twice.** The `3f + 1` parties are `j` and three sets `C`, `X`, `Y` of `f` each, so `X` with `j` has
`f + 1`. The relation `le s s'` says that the input `s'` can follow `s` on one chain and one clock. Take two runs of the
honest code from `c₀`.
* In the first, `Y` is delayed, and `2f + 1` parties sign `a`.
* In the second, `j` has just restarted, `X` is delayed, and `2f + 1` parties sign `b`.
* What parties are shown in the second run can follow all that is shown in the first. The inputs of a set `G` are left
  free. Take `G = ∅` if inputs carry certificates, and `G = C` for inputs that `C` can make up, such as proposals.
* The files of `j` keep nothing of the first run, and not only nothing of the statement.

A delayed party takes no step. This is fair if processes may be slow, or if a step with no message changes nothing.
Then the attack needs no fork and turns no clock back. It holds the posts of both runs, so each statement has `2f + 1`
signers, and the honest party `j` signs both. There is no such pair of runs if a process signs nothing that is older
than its start, or if the chain fixes which statement is signed.

The two honest runs are premises. That a design has them follows from the rule that nothing waits for more than
`N - f` parties, and is not part of the claim. The clause on `le` joins the three premises on it and adds nothing. -/
def Twice : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (f : ℕ) (C X Y G : Finset P) (j : P) (D : Design P) [DecidableEq D.Msg]
    (le : D.Shown → D.Shown → Prop) (c₀ : Cfg D) (es es' : List (Event D)) (tape tape' : ℕ → D.Coin) (a b : D.Msg),
    Fintype.card P = 3 * f + 1 → #C = f → #X = f → #Y = f → insert j (C ∪ X ∪ Y) = univ → c₀.posts = [] →
    let first := run es tape c₀
    let second := run es' tape' (restart {j} c₀)
    Apart Y es → Apart X es' → 2 * f + 1 ≤ #(signers first a) → 2 * f + 1 ≤ #(signers second b) →
    (shown G es).Pairwise le → (shown G es').Pairwise le → (∀ s ∈ shown G es, ∀ s' ∈ shown G es', le s s') →
    D.boot j (D.files (first.slot j).state) = D.boot j (D.files (c₀.slot j).state) →
    let both := twice C j es es' tape tape' c₀
    (shown G (es ++ es')).Pairwise le ∧ both.posts = first.posts ++ second.posts ∧
      2 * f + 1 ≤ #(signers both a) ∧ 2 * f + 1 ≤ #(signers both b) ∧ j ∉ C ∧ j ∈ signers both a ∧ j ∈ signers both b

end LowerBounds.Signer.Restart
