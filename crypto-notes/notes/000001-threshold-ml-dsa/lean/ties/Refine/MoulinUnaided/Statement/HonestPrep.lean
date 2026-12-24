import Refine.MoulinUnaided.Statement.HonestRun
import Refine.MoulinUnaided.Statement.Making
/-! # Honest batches and key generations on bytes

Honest signers and an honest coordinator run these sessions on the specification. A run ends, or it stops at a test of the
engine, of the program or of values. No check of the channel stops it. That the tests pass is not claimed, and no witness
reaches the end of a run. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

def refusal {α : Type} : Except Abort α → Option Abort | .error a => some a | .ok _ => none
/-- The honest network of relay. It stops at a party's abort, and it gives each party's answer to the last reply. -/
def relayAll {σ A B : Type} (O : Calls) (S : ℕ → Session σ A B) (T : Session σ A B) :
    ℕ → (ℕ → Option (Party σ)) → (ℕ → Bytes) → Coordinator σ → Except Abort (B × (ℕ → Except Abort (Step A)))
  | 0, _, _, _ => .error .OutOfTurn
  | n + 1, ps, ys, c => do
    let c ← c.owing.foldlM (fun c j => (fun _ => (c.take j (ys j)).2) <$> (c.take j (ys j)).1) c
    let t ← (c.close O T).1
    let next j := Party.round O (S j) (ps j) (t.reply j)
    match t.done with
    | some b => pure (b, fun j => (next j).1)
    | none => match (c.ch.parties.places .all).findSome? fun j => refusal (next j).1 with
      | some a => .error a
      | none => relayAll O S T n (fun j => (next j).2) (fun j => spoken (next j).1) (c.close O T).2
variable {ε ω : Type}
/-- The engine's message d has the form of its fields. -/
def Engine.Sends (E : Engine ε ω) (n : ℕ) (s : EngineStep) (d : List Bytes) : Prop :=
  List.Forall₂ (fun (f : Field) x => Fits f.entry x) (E.fields s n) d
/-- The tests of the engine and of the programs, and those on drawn, dealt and opened values. -/
def Tested (a : Abort) : Prop := a ∈ [.JointKey, .OwnProjection, .Projection, .OwnTerms, .OwnResponse, .Response, .Claim, .Link,
  .Openings, .OpenedValue, .FewCandidates, .Draw, .DegreeModP, .MacCheck, .KeyRefused, .DegreeModQ]
/-- The value meets R, or a test refuses. -/
def Passes {α : Type} (x : Except Abort α) (R : α → Prop) : Prop := match x with | .ok y => R y | .error a => Tested a
/-- The coordinator's engine has fields for the signers ps. -/
def Engine.Shaped (C : Engine ε ω) (ps : Parties) : Prop := let n := ps.signers.length
  ∀ s, ∀ f ∈ C.fields s n, f.src = .signers ∧ f.Fine ps ∧ (f.route = .listed ∨ f.route = .summed ∨
    f.route = .products C.shown.length ((List.range n).map fun j => (C.held j n).length) ∧ ∃ v, f.entry = [v] ∧ 0 < v.count)
/-- A signer's engine E sends messages in the form of these fields, and it refuses only at tests. -/
structure Engine.Formed (E C : Engine ε ω) (n : ℕ) : Prop where
  fields : E.fields = C.fields
  early : ∀ crs S j f, let x := E.upload crs S j f; C.Sends n .upload x.2.1 ∧ ∀ l i f pad, let y := E.jointKey x.1 l i f pad
    C.Sends n .jointKey y.2 ∧ ∀ l i t f, Passes (E.multiply y.1 l i t f) (C.Sends n .multiply ·.2.1)
  projected : ∀ e l i, Passes (E.projected e l i) fun _ => True
  commit : ∀ e t w f, Passes (E.commit e t w f) (C.Sends n .commit ·.2)
  respond : ∀ e l i t, Passes (E.respond e l i t) (C.Sends n .respond ·.2)
  check : ∀ e l i, Passes (E.check e l i) fun _ => True
/-- The holders S and the coordinator go through the same rounds on the sums of the shares. They end with values that meet
End, or the coordinator stops at a test. -/
inductive Along {β : Type} (S : List ℕ) (End : (ℕ → β) → β → Prop) : (ℕ → Steps β) → Steps β → Prop
  | done {s : ℕ → Steps β} {b z} : (∀ j ∈ S, s j = .done (.ok (b j))) → End b z → Along S End s (.done (.ok z))
  | stop {s : ℕ → Steps β} {a} : Tested a → Along S End s (.done (.error a))
  | round {s : ℕ → Steps β} {x : ℕ → List Fp} {next : ℕ → List Fp → Steps β} {y : List Fp} {on : List Fp → Steps β} :
      (∀ j ∈ S, s j = .round (x j) (next j) ∧ (x j).length = y.length) → y.length ≤ 2 ^ 28 →
      (let v := List.ofFn fun i : Fin y.length => (S.map fun j => (x j).getD i 0).sum; Along S End (next · v) (on v)) →
      Along S End s (.round y on)
/-- The signers at their places and the coordinator c hold one task, as the starts leave them, and y j is the nonce of j. -/
def Begun (ps : Parties) (ch : ℕ → Chan) (c : Chan) (coins : ℕ → Coins) (y : ℕ → Bytes) : Prop :=
  ps.Fine ∧ ps.new = 0 ∧ Alike ps c.dg ch ∧ c.parties = ps ∧ ¬ c.party ∧ c.task ≠ none ∧
    ∀ j ∈ ps.places .all, (ch j).task = c.task ∧ (ch j).next = 1 ∧ (coins j).st ≠ none ∧ (y j).length = 64
/-- The program of a batch goes along, all holders keep the same attempts with the same public values, and the signers' shares meet Q. -/
def BatchRun.Along (run : BatchRun ω) (S : List ℕ) (Q : (ℕ → BatchKept) → Prop) : Prop := ∀ (fresh products : ℕ → List Fp) opened,
  Wire.Along S (fun k x => (∀ j ∈ S, (k j).1.2 = x.1.2 ∧ (k j).1.1.pub = x.1.1.pub) ∧ x.1.2.length ≤ 32 ∧ Q fun j => (k j).1)
    (fun j => run (some (fresh j, products j, decide (j = 0))) opened) (run none opened)
/-- A batch stops at a test, or the coordinator ends with its batch. Then all signers end with batches on which each request
meets OneBatch, or all abort at the MAC check. Which holds is read from shares k, of which only Q is known. -/
def BatchEnds : Prop := ∀ (ε ω : Type) O (E : ℕ → Engine ε ω) C (run : BatchRun ω) ps ch c (s : ℕ → Batching ε ω) z y Q,
  let S := ps.places .signers
  C.Shaped ps → (∀ j ∈ S, (E j).Formed C ps.signers.length) → run.Along S Q → Begun ps ch c (fun j => (s j).coins) y →
  (∀ j ∈ S, (s j).phase = .nonces ∧ (s j).n = z.n ∧ (s j).k = z.k ∧ (s j).pk = z.pk) → z.phase = .nonces →
  ∃ n, Passes (relayAll O (fun j => batching O (E j) run) (batching O C run) n (fun j => some ⟨ch j, s j, ⟨nonces .signers, [y j]⟩⟩) y
      (opens c z (nonces .signers))) fun x => ∃ k, Q k ∧
    let D := (S.map fun j => ps.weight Fp j • (s j).sh - (k j).1.batch.1).sum
    if (S.map fun i => (k i).1.batch.check D).sum = 0 then ∃ b : ℕ → Batch, (∀ j ∈ S, x.2 j = .ok (.done (b j))) ∧ ∀ ns msg c y,
      x.1.ch.sid.length < 2 ^ 61 → msg.length < 2 ^ 61 → (x.1.request O ns msg).1 = .ok (c, y) → OneBatch O b x.1 ns msg c y
    else ∀ j ∈ S, x.2 j = .error .MacCheck
/-- The signers hold the coordinator's committee and the task, and ML-KEM is right on the encapsulations of this run. -/
def Keyed (O : Calls) (K : Kem) (ps : Parties) (ch : ℕ → Chan) (c : Chan) (s : ℕ → Making ε ω) (z : Making ε ω) (y : ℕ → Bytes) : Prop :=
  Begun ps ch c (fun j => (s j).coins) y ∧ ¬ ps.reshare ∧ z.phase = .nonces ∧ z.old = none ∧ ∃ task, c.task = some task ∧
    ∀ i ∈ ps.places .signers, ((s i).phase = .nonces ∧ (s i).old = none ∧ (s i).new = z.new ∧ (s i).ctx = z.ctx) ∧
      ∃ k mine, (s i).coins.derive O (O.digest "sid" (task ++ (ps.places .signers).map y)) = .ok k ∧
        encapsulate O K (ch i) (k.erase .dither) z.new z.new = .ok mine ∧ ∀ j ∈ ps.keyed i,
          let x := mine.getD ((ps.keyed i).idxOf j) default; K.dec (s j).kem x.1 = some x.2 ∧ x.1.length = 1568
/-- The program of a key generation stops at a test before its first round, or it goes along. -/
def KeyRun.Along (R : KeyRun ω) (S : List ℕ) : Prop := ∀ (fresh products : ℕ → List Fp) opened t,
  Passes (R.run none opened t) fun z => ∃ (x : ℕ → List Fp) (next : ℕ → List Fp → Steps (KeyKept × ω)),
    (∀ j ∈ S, R.run (some (fresh j, products j, decide (j = 0))) opened t = .ok (x j, next j) ∧ (x j).length = z.1.length) ∧
    6 ≤ z.1.length ∧ z.1.length ≤ 2 ^ 28 ∧ ∀ v, Wire.Along S (fun _ _ => True) (next · v) (z.2 v)
/-- A key generation stops at a test, or each signer ends with a share that names the coordinator's public key. -/
def KeygenEnds : Prop := ∀ (ε ω : Type) O expand K (E : ℕ → Engine ε ω) C (R : KeyRun ω) ps ch c (s : ℕ → Making ε ω) z y,
  let S := ps.places .signers
  C.Shaped ps → (∀ j ∈ S, (E j).Formed C ps.signers.length) → R.Along S → Keyed O K ps ch c s z y →
  ∃ n, Passes (relayAll O (fun j => making O expand K (E j) R) (making O expand K C R) n
      (fun j => some ⟨ch j, s j, ⟨nonces .signers, [y j]⟩⟩) y (opens c z (nonces .signers)))
    fun x => ∀ j ∈ S, ∃ a, x.2 j = .ok (.done a) ∧ a.group.pk = x.1.pk
/-- Two signers can begin both sessions, whatever the engine. The witness has an empty committee and task. -/
def Begin : Prop := ∀ (ε ω : Type) O, ∃ K ps ch c, ∃ (s : ℕ → Making ε ω), ∃ z y, ps.signers.length = 2 ∧ Keyed O K ps ch c s z y
def HonestPrep : Prop := BatchEnds ∧ KeygenEnds ∧ Begin
end Refine.MoulinUnaided.Wire
