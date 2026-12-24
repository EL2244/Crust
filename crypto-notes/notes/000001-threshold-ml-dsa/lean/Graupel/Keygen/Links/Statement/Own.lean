import Graupel.Keygen.Links.Statement.Made
import Graupel.Keygen.Links.Statement.Derived
/-! # Each party passes its own last echo and goes on with its own rows

In Joined the rows of all honest parties go on when the least of them passes round 22. Here nothing is handed over. A party tests the
tags of the last echo itself, takes its rows from its own run, and begins round 23 on the name, the replies and the keys of this run.
Only the task that deals nothing goes on, as in the specification. A reduction makes the least honest party pass when the first
party does, with the tags that it has seen. This costs two more guesses of a tag for each test.

The keys of pairs come from the KEM as in Made, and the coins of rounds 23 to 32 come from hk as in Derived. In the specification the
nonce comes from hk too, and the engine's coins, the pieces of tosses and the seeds of the KEM come from the same three keys of a run.
All these are fresh here. The other limits, terms and figures are those that Made, Many, Wire and Tools list, and the new terms are
below 2 ^ (-182) at 2 ^ 64 messages. With 2 ^ 10 sessions of 128 honest parties and no restart the figure of Made is near 2 ^ (-113.6), where
the bound of proofs/graupel-keygen.md gives 2 ^ (-118.8) (computed). Witness/JoinedSpec plays the game to a store along one path, with honest parties alone and no test on loading. -/
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open Moulin.Engine (Crs scene honest)
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules everyChance Sized)
open Program.Dealerless (Bound)
open Cut (session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}

/-! ## The game -/
abbrev Later := (rest (many J.late T N C loads F Q) T N C R).after Program.layout
/-- Party i takes its rows x in the session s, which begins if it is new and fewer than Q sessions have begun. -/
def seat (s : J.late.Name) (i : Party) (x : Held) (l : List (J.late.Name × (wire J.late T N C loads F).S)) :
    List (J.late.Name × (wire J.late T N C loads F).S) :=
  let new : (wire J.late T N C loads F).S := ((Seat.blank, firstState, []), ⟨fun _ _ => none, 0, fun _ => none⟩)
  (if l.lookup s = none ∧ l.length < Q then l ++ [(s, new)] else l).map fun y =>
    if y.1 = s then (s, (update y.2.1.1 i { y.2.1.1 i with held := x, round := 22 }, y.2.1.2), y.2.2) else y
where firstState : Config (scheme F T N) := ⟨⟨View.start.table, C.toList.map .corrupt⟩,
  fun i => ⟨⟨i, T, N, View.start.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ()⟩
/-- The tag that party i expects from j at the last echo, on the digest d. -/
def expected (k : Named J.engine) (i j : Fin N) (d : Moulin.Engine.Digest (Program.setup T N C R)) :
    Named.Open (Later J loads F Q) J.engine RX Key :=
  let x : EngineWire.Input _ (Moulin.Engine.Digest _) (Name (Program.setup T N C R)) := .inl (.final, j, i, between j i d, [])
  if j ∈ (Program.setup T N C R).C then pure (k.read i j x).1 else .ask (.inr (.inr (i, .inl x))) fun r => .ret r.1.1
/-- The network, the later protocol, and the replies on which each party passed in each session. In the network w, the runs are
w.2.2.1.runs and the named keys are w.2.2.2.1.1. -/
abbrev State := (EngineWire.Whole J.engine × (Later J loads F Q).σ) × (J.late.Name × Party → Option (List J.late.Past))
/-- **The answers.** A pass is the last echo of any run, and an order to begin is filled in from this run. -/
def host (s : Crs (Program.setup T N C R)) : (x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → State J loads F Q →
    Named.Open (Later J loads F Q) J.engine RX (Two (Asking (J.face loads F Q) J.engine) RX x × State J loads F Q)
  | .inl (.inl (.pass c _ tags)), ((w, k), p) => do
    let some a := w.2.2.1.runs[c]? | pure (none, (w, k), p)
    let some (kept, out) := a.kept.bind fun y => y.out.map (y, ·) | pure (none, (w, k), p)
    let d := a.dg; let i : Party := .ofNat 128 a.party; let name := nameOf d
    if d.1.to = none ∧ d.1.old = univ ∧ p (name, i) = none then
      let t ← ((univ.erase a.party).sort (· ≤ ·)).mapM fun j => (· = tags j) <$> expected J loads F Q w.2.2.2.1.1 a.party j d
      let x := Program.held (Program.unlisted (out.held.map ((scene (rules T N C R n) s d.1).share a.party kept.σ)))
      pure (if ∀ ok ∈ t, ok then (some (), (w, (k.1.1, seat J loads F Q name i x k.1.2), k.2), update p (name, i) d.2) else (none, (w, k), p))
    else pure (none, (w, k), p)
  | .inl (.inl (.base (.inl (.name _)))), u => pure (some (), u)
  | .inl (.inl (.base (.inl (.within name (.inr (.inr (.inr (i, .begin ..)))))))), (u, p) => match p (name, i) with
    | some l => (fun r => (r.1, r.2, p)) <$> Named.host J.wider (rules T N C R n) L s (Later J loads F Q)
        (.inl (.inl (ordered J loads F Q name i (.begin name (closingReply :: l) (fun _ => some i) fun j =>
          if h : i.val < N ∧ j.val < N then u.1.2.2.2.1.1 (keyOf name ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)))) u
    | none => pure (some none, u, p)
  | x, (u, p) => (fun r => (r.1, r.2, p)) <$> Named.host J.wider (rules T N C R n) L s (Later J loads F Q) x u
variable {J loads F Q}
/-- **The game of all rounds**, with the further calls and the streams of honest pairs left open, as in Joined. -/
def reading (A : Player J loads F Q RX) : Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad) Prop :=
  (do let s ← constants
      let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)
      (· = true) <$> ((Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret : Named.Open (Later J loads F Q) J.engine RX Prop).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1

/-! ## The adversary of Joined -/
variable (J) in
/-- The record of Joined, the tags of each run that sent its last echo, the parties that passed, and the sessions that went on. -/
structure Notes where (b : Record J) (final : ℕ → Option (List Key)) (done : J.late.Name × Party → Prop) (went : J.late.Name → Prop)
/-- The tag of j for i that the reduction has seen or can compute, on the replies l of the session s. -/
def Notes.tag (w : Notes J) (s : J.late.Name) (l : List J.late.Past) (i j : Fin N) : Option Key :=
  if j ∈ (Program.setup T N C R).C then some (w.b.named.read i j (.inl (.final, j, i, between j i (s.1, l), []))).1 else do
    let c ← (s.2 j).getLeft?; let t ← w.final c
    if w.b.runs[c]? = some (j, s.1) ∧ w.b.nonces c = some s.2 ∧ w.b.seen c = l then t[((univ.erase j).sort (· ≤ ·)).idxOf i]? else none
/-- Tests the last echo on these tags, and makes the least honest party pass first. The record follows the layer of Joined. The last echo
is the message that has tags and lists no value. -/
def passing : (x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → Notes J →
    Prog ((Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) (Two (Asking (J.face loads F Q) J.engine) RX)
      (Two (Asking (J.face loads F Q) J.engine) RX x × Notes J)
  | .inl (.inl (.pass c v tags)), w => match w.b.runs[c]?, w.b.nonces c, w.final c with
    | some (i, t), some ns, some _ => let s := (t, ns); let l := w.b.seen c; let i' : Party := .ofNat 128 i
      if t.to = none ∧ t.old = univ ∧ ¬ w.done (s, i') ∧ ∀ j ∈ univ.erase i, w.tag s l i j = some (tags j) then
        (fun _ => (some (), { w with done := fun y => w.done y ∨ y = (s, i'), went := fun y => w.went y ∨ y = s })) <$>
          if w.went s then pure none else ((honest t.old).head?.bind fun h => (ns h).getLeft?.map (h, ·)).elim (pure none) fun h =>
            .ask (.inl (.inl (.pass h.2 v fun j => (w.tag s l h.1 j).getD 0))) .ret
      else pure (none, w)
    | _, _, _ => pure (none, w)
  | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inr (i, .begin a b c d)))))))), w => if w.done (s, i) then
      .ask (.inl (.inl (ordered J loads F Q s i (.begin a b c d)))) fun r => .ret (r, w) else pure (some none, w)
  | .inl (.inl (.start j t)), w => .ask (.inl (.inl (.start j t))) fun r =>
      .ret (r, if r then { w with b := { w.b with runs := w.b.runs ++ [(j, t)] } } else w)
  | .inl (.inl (.begin c ns)), w => .ask (.inl (.inl (.begin c ns))) fun r =>
      .ret (r, if r.isSome then { w with b := { w.b with nonces := update w.b.nonces c ns } } else w)
  | .inl (.inl (.key a i j k)), w => .ask (.inl (.inl (.key a i j k))) fun r =>
      .ret (r, { w with b := { w.b with named := w.b.named.set a i j k } })
  | .inl (.inl (.reply c r held sum tags)), w => .ask (.inl (.inl (.reply c r held sum tags))) fun m => .ret (m,
      match m, w.b.runs[c]?, w.b.nonces c with
      | some m, some (i, t), some ns => let r := { r with nonces := if w.b.seen c = [] then ns else r.nonces }
        { w with b := { w.b with seen := update w.b.seen c ((if i ∈ t.old then J.engine.fill t (bare r) else r) :: w.b.seen c) }
                 final := if m.listed = [] ∧ m.tags ≠ [] then update w.final c m.tags else w.final }
      | _, _, _ => w)
  | x, w => .ask x fun r => .ret (r, w)
/-- The adversary of Joined, which runs A once. -/
def passed (A : Player J loads F Q RX) : Player J loads F Q RX := fun y =>
  Prod.fst <$> (A y).serve passing ⟨.init J, fun _ => none, fun _ => False, fun _ => False⟩

/-! ## Keys from the KEM -/
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key))
/-- The game under the keys of pairs, with the coins left open. -/
def real : Prog (Outer J) Outer.Ans Prop := Crossed.real party (OnKem.half party G) J.prf J.flat (reading L n A)
/-- **The chance of a forgery**, with no hand-over and with the coins of rounds 23 to 32 from the keys hk. -/
def forgery (Φ : Rooted J.late) : ℝ := (Env.random Public.dist).Pr (derived Φ (real L n party G A))
/-- The terms of Derived, the faults and terms of the KEM and of the PRF under keys of pairs, and a collision of the hash. -/
def keyTerms (Φ : Rooted J.late) (M : ℕ) : ℝ := rootTerms Φ (real L n party G A) (.random Public.dist) M + Crossed.faults κ σ +
  Crossed.terms party (OnKem.half party G) J.prf J.flat (reading L n A) (.random Outer.dist) +
  collisions (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))

/-! ## Claims -/
abbrev Always (p : ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q (_ : Limits) (_ : ℕ),
    (forgery keyTerms : ℝ) → Cutting J loads F Q → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N C R J loads E F Q L n qH q₂ M m q₁ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
    (party : Fin σ.U → Fin N) G A Φ, Sized T N C → Injective party → Bounded A qH q₂ M m q₁ →
    p T N C R J loads E F Q L n (forgery (κ := κ) L n party G A Φ) (keyTerms L n party G A Φ M) (OnKem.alone party G (passed A)) qH q₂ M m q₁
/-- **From real messages with no hand-over to many sessions over the ideal engine.** -/
def ToEngine : Prop := Always fun T N C _ J loads _ F Q L n forgery keyTerms B _ _ _ m q₁ =>
  forgery ≤ total L n B m q₁ (everyChance (many J.late T N C loads F Q) N C (lowered L n B)) + keyTerms + 512 * m / 2 ^ 256
/-- **Calls of the adversaries over ideal channels**, as in Made. -/
def Counts : Prop := Always fun T N C _ _ loads _ F _ L n _ _ B qH _ M _ _ => ∀ g,
  Whole.Counted T N C loads F (simulate T N C F (atRun g (lowered L n B))) (qH + 8963 * M) M
/-- The claim for a bound b over ideal channels. -/
def Holds (b : Bound) : Prop := Always fun _ _ _ _ _ _ E _ _ L n forgery keyTerms B qH q₂ M m q₁ => ∀ ε : ℝ, 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → forgery ≤ total L n B m q₁ (summed L n b ε B qH q₂ M) + keyTerms + 512 * m / 2 ^ 256
/-- **Theorem 1 for one committee, in a coarser form**, down to the problems of the signing claim. -/
def Secure : Prop := Holds Program.Dealerless.plain
/-- The same with the terms of Dealerless.FromStandard. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Program.Dealerless.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Program.Dealerless.replaced x (advStock passes pre S))
end Graupel.Keygen.Links.Own
