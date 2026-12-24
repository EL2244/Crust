import Graupel.Keygen.Joins.Statement.Joined
/-! # All rounds of key generation on real messages, with no hand-over, followed by any later game

The game is that of Graupel.Keygen.Links.Statement.Own, with one later game beside up to Q sessions, as in Many in this folder. The keys of
pairs come from the KEM and the coins of rounds 23 to 32 come from hk. The limits and terms are those that Own, Made, Wire and Tools
list in that folder. With one session, no restart, all advantages 0, no faults of the KEM, 2 ^ 100 calls and 2 ^ 64 messages, the bound at b = 0
is near 2 ^ (-129.4), 2 ^ (-125.9) and 2 ^ (-123.6) for 1, 25 and 128 honest parties (computed). The later game reads no key of key generation but those that a party stores. So a form that uses the KEM
keys or hk again has keys of its own here, and OneKey takes the KEM keys. Each solver runs the later game, so the terms have content only if it is a feasible program.
Solvers counts the calls of the solvers for the KEM, the PRF and the hash of key generation, and no claim counts those of the engine. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs scene honest)
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules everyChance Sized)
open Cut (session)
open Links.Own (Notes)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {α : Type}
  (F : After J.late.Hist α) (Q : ℕ) (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}

/-! ## The game -/
/-- Rounds 23 to 32 with the later game, as the engine's network reads them. -/
abbrev Later := (rest (many J.late T N C loads F Q) T N C R).after Program.layout
/-- Party i takes its rows x in the session s, which begins if it is new and fewer than Q sessions have begun. -/
def seat (s : J.late.Name) (i : Party) (x : Held) (l : List (J.late.Name × Sitting J.late)) : List (J.late.Name × Sitting J.late) :=
  (if l.lookup s = none ∧ l.length < Q then l ++ [(s, .first _)] else l).map fun y =>
    if y.1 = s then (s, (update y.2.1.1 i { y.2.1.1 i with held := x, round := 22 }, y.2.1.2), y.2.2) else y
/-- The tag that party i expects from j at the last echo, on the digest d. -/
def expected (k : Named J.engine) (i j : Fin N) (d : Moulin.Engine.Digest (Program.setup T N C R)) :
    Named.Open (Later J loads F Q) J.engine RX Key :=
  let x : EngineWire.Input _ (Moulin.Engine.Digest _) (Name (Program.setup T N C R)) := .inl (.final, j, i, between j i d, [])
  if j ∈ (Program.setup T N C R).C then pure (k.read i j x).1 else .ask (.inr (.inr (i, .inl x))) fun r => .ret r.1.1
/-- The network, the later protocol, and the replies on which each party passed in each session. In the network w, the runs are
w.2.2.1.runs and the named keys are w.2.2.2.1.1. -/
abbrev State := (EngineWire.Whole J.engine × (Later J loads F Q).σ) × (J.late.Name × Party → Option (List J.late.Past))
/-- **The answers.** A pass is the last echo of any run, and an order to begin is filled in from this run. -/
def host (s : Crs (Program.setup T N C R)) : (x : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → State J loads F Q →
    Named.Open (Later J loads F Q) J.engine RX (Two (Asking (face J loads F Q) J.engine) RX x × State J loads F Q)
  | .inl (.inl (.pass c _ tags)), ((w, k), p) => do
    let some a := w.2.2.1.runs[c]? | pure (none, (w, k), p)
    let some (kept, out) := a.kept.bind fun y => y.out.map (y, ·) | pure (none, (w, k), p)
    let d := a.dg; let i : Party := .ofNat 128 a.party; let name := nameOf d
    if d.1.to = none ∧ d.1.old = univ ∧ p (name, i) = none then
      let t ← ((univ.erase a.party).sort (· ≤ ·)).mapM fun j => (· = tags j) <$> expected J loads F Q w.2.2.2.1.1 a.party j d
      let x := Program.held (Program.unlisted (out.held.map ((scene (rules T N C R n) s d.1).share a.party kept.σ)))
      pure (if ∀ ok ∈ t, ok then (some (), (w, (k.1.1, seat J Q name i x k.1.2), k.2), update p (name, i) d.2) else (none, (w, k), p))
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
      let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, ((J.late.neN.default, none, F.init), []), []), fun _ => none)
      (· = true) <$> ((Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret : Named.Open (Later J loads F Q) J.engine RX Prop).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1

/-! ## The adversary of Joined -/
/-- Tests the last echo on these tags, and makes the least honest party pass first. The record follows the layer of Joined. The last echo
is the message that has tags and lists no value. -/
def passing : (x : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → Notes J →
    Prog ((Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X) (Two (Asking (face J loads F Q) J.engine) RX)
      (Two (Asking (face J loads F Q) J.engine) RX x × Notes J)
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
/-- **The chance of a win**, with no hand-over and with the coins of rounds 23 to 32 from the keys hk. -/
def forgery (Φ : Rooted J.late) : ℝ := (Env.random Public.dist).Pr (derived Φ (real L n party G A))
/-- The terms of Derived, the faults and terms of the KEM and of the PRF under keys of pairs, and a collision of the hash. -/
def keyTerms (Φ : Rooted J.late) (M : ℕ) : ℝ := rootTerms Φ (real L n party G A) (.random Public.dist) M + Crossed.faults κ σ +
  Crossed.terms party (OnKem.half party G) J.prf J.flat (reading L n A) (.random Outer.dist) +
  collisions (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))

/-! ## Claims -/
/-- A bound after the ideal key generation, by the calls of oracles and the messages. -/
abbrev Bound (F : After J.late.Hist α) := Ideal.Adversary F → ℕ → ℕ → ℝ
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
/-- The sum over the guesses of the session. -/
def summed (b : Bound F) (B : Cutting J loads F Q) (qH q M : ℕ) : ℝ := ∑ g ∈ range Q,
  (checks (qH + 7 * M) + price (b (guessed L n B g) (qH + 9 * M) (M + 1)) + 2 * guesses (q + 128 * M) M)
variable (J loads F) in
abbrev Always (p : ∀ Q (_ : Limits) (_ : ℕ), (forgery keyTerms : ℝ) → Cutting J loads F Q → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q L n qH q₂ M m q₁ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
    (party : Fin σ.U → Fin N) G A Φ, Sized T N C → Injective party → Bounded A qH q₂ M m q₁ →
    p Q L n (forgery (κ := κ) L n party G A Φ) (keyTerms L n party G A Φ M) (alone party G (passed A)) qH q₂ M m q₁
variable (J loads) in
/-- **The chance of a win lies under the terms of key generation, around the bound b.** -/
def Within (b : Bound F) : Prop := Always J loads F fun _ L n forgery keyTerms B qH q₂ M m q₁ =>
  forgery ≤ total L n B m q₁ (summed L n b B qH q₂ M) + keyTerms + 512 * m / 2 ^ 256
/-- **From real messages to the ideal key generation**, for each later game. -/
def ToIdeal : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α : Type) (F : After J.late.Hist α),
  Within J loads fun B _ _ => Ideal.chance T N C F B
/-- **Calls of the adversaries after the ideal key generation.** -/
def Counts : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α : Type) (F : After J.late.Hist α),
  Always J loads F fun _ L n _ _ B qH _ M _ _ => ∀ g, Ideal.Counted (guessed L n B g) (qH + 9 * M) (M + 1)
/-- **Each bound after the ideal key generation carries over.** -/
def Carries : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α : Type) (F : After J.late.Hist α) (b : Bound F),
  (∀ B qH M, Ideal.Counted B qH M → Ideal.chance T N C F B ≤ b B qH M) → Within J loads b
end Graupel.Keygen.Links.Joins.Own
