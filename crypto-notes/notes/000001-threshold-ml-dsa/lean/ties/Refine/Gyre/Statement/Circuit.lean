import Gyre.Band.Circuit.Statement
import Refine.Gyre.Statement.Values
import Rust.Gyre.Funs.Finish
/-! # The circuits of the crate are those of the model

A party runs each circuit of `Gyre.Circuit` and `Gyre.Band.Circuit` on its own shares, with `S = Fq`. The claims hold for all
tapes, keys and opened values, true or not. The opening of `ρ` in `Generates` and that of `m` in `FinishesWide` name the shares
and call nothing. The code that shows them is bound through `Members`. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre
open _root_.Gyre.Circuit

/-- From the state `s`, the calls `ask`, `take` and `ready` run the circuit, whose rounds have the listed sizes. `ask` gives the
model's round. On any answer of its size, `take` says false exactly if the model ends as void, and else the rest follows. -/
def Follows {σ ρ β : Type} (ask : σ → Result circuit.Round) (take : σ → Slice U32 → Result (Bool × σ)) (ready : σ → Result ρ)
    (Is : ρ → β → Prop) : List ℕ → Circ Fq (Option β) → σ → Prop
  | [], .ret (some b), s => ready s ⦃ r => Is r b ⦄
  | n :: ns, .ask r k, s => r.gates.length + r.plain.length = n ∧ ask s ⦃ x => RoundIs x r ⦄ ∧
      ∀ (o : Slice U32) v, Holds o.val v → v.length = n →
        take s o ⦃ live s' => if live then Follows ask take ready Is ns (k v) s' else k v = .ret none ⦄
  | _, _, _ => False
/-- The circuit opens the `n` plain values that `call` gives, and on any answer `P` holds of the answer and the rest. -/
def Opens {α : Type} (c : Circ Fq α) (n : ℕ) (call : Result field.Shares) (P : Slice U32 → List Fq → Circ Fq α → Prop) : Prop :=
  ∃ v k, c = .ask ⟨[], v⟩ k ∧ v.length = n ∧ call ⦃ r => Holds r.val v ⦄ ∧
    ∀ (o : Slice U32) w, Holds o.val w → w.length = n → P o w (k w)

def MaterialIs (k : circuit.FreshKey) (m : Material Fq) : Prop :=
  Holds k.rho.val (List.ofFn m.rho) ∧ Holds k.s1.val (List.ofFn m.s1) ∧ Holds k.s2.val (List.ofFn m.s2)
def ReadyIs (r : circuit.Ready) (m : Ready Fq) : Prop :=
  Holds r.xi.val (List.ofFn m.xi) ∧ Holds r.m.val (List.ofFn m.m) ∧ r.m2.val = [] ∧ Holds r.x.val (List.ofFn m.x) ∧
  Holds r.e.val (List.ofFn m.e) ∧ Holds r.d.val (List.ofFn m.d)
def WideIs (r : circuit.Ready) (m : Gyre.Band.Circuit.Ready Fq) : Prop :=
  Holds r.xi.val (List.ofFn m.xi) ∧ Holds r.m.val (List.ofFn m.m) ∧ Holds r.m2.val (List.ofFn m.m') ∧
  Holds r.x.val (List.ofFn m.x) ∧ Holds r.e.val (List.ofFn m.e) ∧ Holds r.d.val (List.ofFn m.d)
/-- The values that the rounds of an attempt open. -/
def sizes : circuit.Form → List ℕ
  | .Short => [86088, 11295, 2830, 16896, 9216, 3072, 3072, 3072, 1536, 1536]
  | .Wide => [110405, 5660, 2830, 16896, 9216, 3072, 3072, 3072, 1536, 1536]
/-- The calls on an attempt, under the matrix `a`. -/
abbrev Attempts {β : Type} (a : mldsa.ring.Matrix) (Is : circuit.Ready → β → Prop) :=
  Follows circuit.Attempt.ask (circuit.Attempt.take · a ·) circuit.Attempt.impl.ready Is

/-- The code names the lengths of tapes and rounds. -/
def Sizes : Prop :=
  circuit.attempt_values .Short ⦃ n => n.val = 137077 ⦄ ∧ circuit.attempt_values .Wide ⦃ n => n.val = 155759 ⦄ ∧
  circuit.KEY_VALUES ⦃ n => n.val = 11544 ⦄ ∧ circuit.ATTEMPT_ROUNDS.val = 10 ∧ circuit.KEY_ROUNDS.val = 2 ∧
  (∀ form (i : Usize), i.val < 10 → circuit.Attempt.opens form i ⦃ n => n.val = (sizes form).getD i.val 0 ⦄) ∧
  ∀ i : Usize, i.val < 2 → circuit.Keygen.opens i ⦃ n => n.val = [5904, 5640].getD i.val 0 ⦄
/-- **Preparation**, in both forms. -/
def Prepares : Prop := ∀ a, Shaped a →
  (∀ (tape : field.Shares) τ, Holds tape.val (List.ofFn τ) →
    circuit.Attempt.new .Short tape ⦃ s => Attempts a ReadyIs (sizes .Short) (prepare (matrixOf a) τ) s ⦄) ∧
  ∀ (tape : field.Shares) τ, Holds tape.val (List.ofFn τ) →
    circuit.Attempt.new .Wide tape ⦃ s => Attempts a WideIs (sizes .Wide) (Gyre.Band.Circuit.prepare (matrixOf a) τ) s ⦄
/-- **Key generation**: two rounds, then `ρ` and `t`. -/
def Generates : Prop :=
  (∀ (tape : field.Shares) κ, Holds tape.val (List.ofFn κ) → circuit.Keygen.new tape ⦃ s =>
    Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs [5904, 5640] (keyPrepare κ) s ⦄) ∧
  ∀ (rho : field.Shares) (s1 s2 : Slice U32) (k : Material Fq), Holds rho.val (List.ofFn k.rho) →
    Holds s1.val (List.ofFn k.s1) → Holds s2.val (List.ofFn k.s2) →
    Opens (keyFinish E k) 16 (.ok rho) fun o _ c => finish.seed_of o ⦃ seed => mldsa.sample.expand_a .MlDsa65 seed ⦃ a =>
      Opens c 1536 (finish.public_vector a s1 s2) fun _ t c => c = .ret (Rust.fixed 32 seed.val, (t.getD · 0)) ⦄ ⦄
/-- The code's ExpandA is the standard's, and a key is built exactly where it ends and `t` holds 1,536 values below `q`. -/
def Expands : Prop :=
  (∀ rho, ∀ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (List.ofFn rho), E rho = Fips204.toMat A) ∧
  ∀ seed (t : Slice U32), finish.Key.new seed t ⦃ r =>
    (r.isSome ↔ Ends (Rust.fixed 32 seed.val) ∧ ∃ v : Vec 6 Fq, Holds t.val (List.ofFn v)) ∧
    ∀ k ∈ r, ∀ v : Vec 6 Fq, Holds t.val (List.ofFn v) → KeyIs k (Rust.fixed 32 seed.val) v ⦄
/-- The bytes that the code forms from the last opening are the model's signature. They are formed exactly where Assemble
of the interface to ML-DSA succeeds on the high bits that the challenge was made from. -/
def Signed (key : finish.Key) (ch : finish.Challenge) (σ : Sig) (r : Option (alloc.vec.Vec U8)) : Prop :=
  (∀ b ∈ r, Rust.bytes b.val = encode σ) ∧ r.map (Rust.bytes ·.val) =
    Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (Rust.bytes key.encoded.val) σ.ct
      (.ofFn fun i => .ofFn fun j => σ.z (finProdFinEquiv (i, j))) (Mldsa.vi ch.w1.val 6)
/-- **Completion** on `μ` with short masks: three openings and the public test. -/
def Finishes : Prop := ∀ key rho t (share : Slice U32) (s1 : Vec 5 Fq), KeyIs key rho t → Holds share.val (List.ofFn s1) →
  finish.transformed key share ⦃ hat => ∀ ready r (mu : Array U8 64#usize), ReadyIs ready r →
    Opens (finish H (E rho) t s1 r (Rust.bytes mu.val)) 308 (finish.digits ready) fun o₁ _ c =>
    finish.challenge mu ready.d.deref o₁ ⦃ ch => Opens c 2816 (finish.responses hat.deref ready ch) fun o₂ _ c =>
    finish.accepts key ch o₂ ⦃ pass => if pass then Opens c 640 (finish.mask ready) fun o₃ _ c =>
      ∃ σ, c = .ret (some σ) ∧ finish.signature key ch o₂ o₃ ⦃ Signed key ch σ ⦄ else c = .ret none ⦄ ⦄ ⦄
/-- **Completion** on `μ` with wide masks: the band opens if it is small, and `m` if the verdict accepts. -/
def FinishesWide : Prop := ∀ key rho t (share : Slice U32) (s1 : Vec 5 Fq), KeyIs key rho t → Holds share.val (List.ofFn s1) →
  finish.transformed key share ⦃ hat => ∀ ready r (mu : Array U8 64#usize), WideIs ready r →
    Opens (Gyre.Band.Circuit.finish H (E rho) t s1 r (Rust.bytes mu.val)) 308 (finish.digits ready) fun o₁ _ c =>
    finish.challenge mu ready.d.deref o₁ ⦃ ch => Opens c 2816 (do
      let own ← finish.responses hat.deref ready ch
      let own ← band.masked own.deref ready.m.deref ready.m2.deref
      .ok ⟨own⟩) fun o₂ _ c =>
    finish.Doubt.new key ch ready.d.deref o₂ ⦃ doubt => finish.Doubt.goes_on doubt ⦃ small => finish.Doubt.opens doubt ⦃ n =>
      if small then n.val ≤ 120 ∧ Opens c n.val (finish.Doubt.masks doubt ready) fun o₃ _ c =>
        finish.Doubt.accepts doubt o₃ ⦃ pass => if pass then Opens c 1280 (.ok ready.m) fun o₄ _ c =>
          ∃ σ, c = .ret (some σ) ∧ finish.Doubt.signature doubt key ch o₄ ⦃ Signed key ch σ ⦄ else c = .ret none ⦄
      else n.val = 0 ∧ c = .ret none ∧ finish.Doubt.masks doubt ready ⦃ v => v.val = [] ⦄ ∧
        ∀ o, finish.Doubt.accepts doubt o ⦃ pass => pass = false ⦄ ⦄ ⦄ ⦄ ⦄ ⦄
/-- The completion with short masks in the clear: one party holds the values themselves, so what it releases is what opens. -/
def clear (key : finish.Key) (share : Slice U32) (ready : circuit.Ready) (mu : Array U8 64#usize) :
    Result (Option (alloc.vec.Vec U8)) := do
  let hat ← finish.transformed key share
  let digits ← finish.digits ready
  let ch ← finish.challenge mu ready.d.deref digits.deref
  let psi ← finish.responses hat.deref ready ch
  let pass ← finish.accepts key ch psi.deref
  if pass then do
    let m ← finish.mask ready
    finish.signature key ch psi.deref m.deref
  else .ok none
/-- The same with wide masks. -/
def clearWide (key : finish.Key) (share : Slice U32) (ready : circuit.Ready) (mu : Array U8 64#usize) :
    Result (Option (alloc.vec.Vec U8)) := do
  let hat ← finish.transformed key share
  let digits ← finish.digits ready
  let ch ← finish.challenge mu ready.d.deref digits.deref
  let own ← finish.responses hat.deref ready ch
  let psi ← band.masked own.deref ready.m.deref ready.m2.deref
  let doubt ← finish.Doubt.new key ch ready.d.deref psi
  let masks ← finish.Doubt.masks doubt ready
  let pass ← finish.Doubt.accepts doubt masks.deref
  if pass then finish.Doubt.signature doubt key ch ready.m.deref else .ok none
/-- The code gives nothing where the model's attempt `m` gives nothing. Where it gives `σ`, the code gives the encoding of `σ`, and
Verify of FIPS 204 accepts it, provided that SampleInBall ends on the commitment hash within the code's 256 bytes. -/
def Agrees (key : finish.Key) (mu : Array U8 64#usize) (m : Option Sig) (out : Option (alloc.vec.Vec U8)) : Prop :=
  match m with
  | none => out = none
  | some σ => (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∃ b ∈ out, Rust.bytes b.val = encode σ ∧
      Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (Rust.bytes key.encoded.val) (Rust.bytes mu.val) (Rust.bytes b.val) = some true
/-- **On true values the code signs.** Let a key and an attempt come from any tapes, with true openings. -/
def Signs : Prop := ∀ key rho t κ k (share : Slice U32) ready (mu : Array U8 64#usize), KeyIs key rho t →
  (keyPrepare κ).run.2 = some k → (keyFinish E k).run.2 = (rho, t) → Holds share.val (List.ofFn k.s1) →
  (∀ τ r, (prepare (E rho) τ).run.2 = some r → ReadyIs ready r →
    clear key share ready mu ⦃ Agrees key mu (finish H (E rho) t k.s1 r (Rust.bytes mu.val)).run.2 ⦄) ∧
  ∀ τ r, (Gyre.Band.Circuit.prepare (E rho) τ).run.2 = some r → WideIs ready r →
    clearWide key share ready mu ⦃ Agrees key mu (Gyre.Band.Circuit.finish H (E rho) t k.s1 r (Rust.bytes mu.val)).run.2 ⦄
end Refine.Gyre
