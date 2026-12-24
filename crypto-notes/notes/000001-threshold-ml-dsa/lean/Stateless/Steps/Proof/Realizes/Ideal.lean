import Stateless.Steps.Proof.Realizes.Ops
import Nunatak.Engine.Proof.Check.Dealer
import Common.Tools.OracleTable
/-! # Three ways to answer the operations

* `std` answers them as the statement does, on random oracles and random functions under the keys that `J` lacks.
* `ahead` does the same, but draws the weights of a proof as soon as its first hash is drawn, and each point with its hash.
* `ideal` takes hashes under hidden salts from tables of their own, refuses a MAC that no honest party gave, keeps the plain
  messages of hidden links, and simulates each honest proof toward `J`. It notes a *clash* where an operation does not fit what it
  kept, and it marks a run *bad* when a new hash meets an old value or a false proof leaves a doomed state.

The salts, the MACs and the keys `Δ` on masks are *cells*: `ideal` draws them when `std` would, and reads a MAC only once it is given. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 Stream LevelVals FinalPair Weights relCap simLevelVals)
open Nunatak.Engine.Check.Field (level pair₁ pair₂ nodes ofBit)

variable (P : Setup)

/-! ## Worlds -/
variable {P} in
/-- The host of all operations, from a host `k` of the first kind and a host `e` of the second. -/
def world {Memo σ τ : Type} (k : (x : Core P) → σ → PMF (Core.Reply P x × σ))
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) : (x : Op P Memo) → σ × τ → PMF (Op.Reply P x × (σ × τ))
  | .inl x, u => (k x u.1).map fun r => (r.1, (r.2, u.2))
  | .inr x, u => (e x u.2).map fun r => (r.1, (u.1, r.2))

/-! ## The operations as the statement runs them -/
/-- The oracles and the draws. -/
abbrev Plain := Call P ⊕ Draw P
abbrev Plain.Reply : Plain P → Type := Two (Call.Reply P) (Draw.Reply P)
def Plain.law : (x : Plain P) → PMF (Plain.Reply P x) | .inl x => Call.law P x | .inr x => Draw.law P x
variable {P}
/-- After a first hash, its weights; after a later hash of a chain, its point. -/
def along {Q : Type} {R : Q → Type} (ro : (x : Call P) → Prog Q R (Call.Reply P x)) : (x : Call P) → Prog Q R (Call.Reply P x)
  | .start s VP => do let h ← ro (.start s VP); let _ ← ro (.weights VP h); pure h
  | .chain s h m => do let h' ← ro (.chain s h m); let _ ← ro (.point h'); pure h'
  | x => ro x
section Std
variable (J : Party) (held : Held P)
/-- A call of an oracle, and a value under a stored key. -/
def plainRo (x : Call P) : Prog (Plain P) (Plain.Reply P) (Call.Reply P x) := call (R := Plain.Reply P) (.inl x)
def plainDraw (x : Draw P) : Prog (Plain P) (Plain.Reply P) (Draw.Reply P x) :=
  if (x.key P).HeldBy J then pure (held x) else call (R := Plain.Reply P) (.inr x)
/-- As the statement runs them. -/
def std (x : Core P) (T : Tab (Plain.Reply P)) : PMF (Core.Reply P x × Tab (Plain.Reply P)) :=
  lawWith (ro (Plain.law P)) (x.run plainRo (plainDraw J held)) T
/-- With the coins of a chain drawn along with its hashes. -/
def ahead (x : Core P) (T : Tab (Plain.Reply P)) : PMF (Core.Reply P x × Tab (Plain.Reply P)) :=
  lawWith (ro (Plain.law P)) (x.run (along plainRo) (plainDraw J held)) T
end Std

/-! ## The tables of the ideal answers -/
variable (P)
/-- The points of the main table: the oracles; a prover's view and the hashes of a chain under a hidden salt; the source of a
ciphertext on a hidden link; the draws of a simulated proof; and the MAC on the masks of `J`. -/
inductive Pt
  | pub (x : Call P) | vp (y : Place) (V : B64) | hs (VP : B64) (i : Fin 6)
  | u (i l : Party) (V : B64) | zk (VP : B64) | vh (VP : B64) | tag (V : B64)
abbrev Pt.Reply : Pt P → Type
  | .pub x => Call.Reply P x | .vp .. => B64 | .hs .. => B64 | .u .. => Body P | .zk .. => Stream P.F | .vh .. => P.F.E
  | .tag .. => P.F.E
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
def Pt.law : (x : Pt P) → PMF (Pt.Reply P x)
  | .pub x => Call.law P x | .vp .. => unif B64 | .hs .. => unif B64 | .u .. => unif (Body P) | .zk .. => unif (Stream P.F)
  | .vh .. => unif P.F.E | .tag .. => unif P.F.E
/-- The name of a salt. -/
abbrev Salt := KeyName × B64
/-- The cells: a salt, a MAC, and the key `Δ` of the MAC on the masks of `J`. -/
inductive Cell | salt (x : Salt) | mac (x : Mac P) | delta (V : B64)
abbrev Cell.Reply : Cell P → Type | .salt .. => B32 | .mac .. => B32 | .delta .. => P.F.E
def Cell.law : (x : Cell P) → PMF (Cell.Reply P x) | .salt .. => unif B32 | .mac .. => unif B32 | .delta .. => unif P.F.E
/-- The main table, the streams under the seed that `J` lacks, and the cells. -/
abbrev Base := Pt P ⊕ (B64 ⊕ Cell P)
abbrev Base.Reply : Base P → Type := Two (Pt.Reply P) (Two (fun _ => Planes) (Cell.Reply P))
/-- The main table. -/
abbrev Table := Tab (Pt.Reply P)
variable {P}
/-- The value of 64 bytes that a point gives, if it gives one. -/
def Pt.out : (x : Pt P) → Pt.Reply P x → Option B64
  | .pub (.first ..), v | .pub (.next ..), v | .pub (.slot ..), v | .pub (.prover ..), v | .pub (.start ..), v
  | .pub (.chain ..), v | .pub (.verdict ..), v | .pub (.used ..), v | .vp .., v | .hs .., v => some v
  | _, _ => none
/-- The values of 64 bytes that a point names. -/
def Pt.names : Pt P → Set B64
  | .pub (.next V slots) => insert V {h | ∃ x y, x ≠ y ∧ slots x y = some h}
  | .pub (.prover _ V _) | .pub (.start _ V) | .pub (.chain _ V _) | .pub (.point V) | .vp _ V | .hs V _ => {V}
  | .pub (.weights VP h) => {VP, h}
  | _ => ∅
/-- The points that count as calls of the oracles. -/
def Pt.counts : Pt P → Bool | .pub .. | .vp .. | .hs .. => true | _ => false
/-- The values that the table gave or that its points name. -/
def Names (T : Table P) : Set B64 := {h | ∃ x v, T x = some v ∧ (x.out v = some h ∨ h ∈ x.names)}
/-- A new point gives a value that the table gave or named, or that it names itself. -/
def Dup (T : Table P) (x : Pt P) (v : Pt.Reply P x) : Prop := T x = none ∧ ∃ h, x.out v = some h ∧ (h ∈ Names T ∨ h ∈ x.names)
/-- No two points gave one value. -/
def Inj (T : Table P) : Prop := ∀ x x' v v' h, T x = some v → T x' = some v' → x.out v = some h → x'.out v' = some h → x = x'
/-- One new point with no such value. -/
def Fresh (T T' : Table P) : Prop := ∃ x v, T x = none ∧ ¬ Dup T x v ∧ T' = update T x (some v)
/-- Growth by such points. -/
def Grow : Table P → Table P → Prop := Relation.ReflTransGen Fresh
/-- A point, with the coin that is drawn along with it. -/
def Pt.step : (x : Pt P) → Prog (Pt P) (Pt.Reply P) (Pt.Reply P x)
  | .pub x => along (fun x => call (R := Pt.Reply P) (.pub x)) x
  | .hs VP i => do
    let h ← call (R := Pt.Reply P) (.hs VP i)
    if i = 0 then do let _ ← call (R := Pt.Reply P) (.pub (.weights VP h)); pure h
    else do let _ ← call (R := Pt.Reply P) (.pub (.point h)); pure h
  | x => call x

/-! ## False proofs -/
variable (P) in
/-- What a proof is about: the tables of both verifiers, the first verifier's stream and the second's pad. -/
structure Inst where (T₁ T₂ : Side) (st : Stream P.F) (pv : P.F.E)
/-- The relations on two tables hold. -/
def Holds (T₁ T₂ : Side) : Prop := Nunatak.Engine.Check.Holds T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2
/-- The tables have one shape, of the sizes that a session has. -/
def Fine (T₁ T₂ : Side) : Prop := T₂.1 = T₁.1 ∧ T₁.1.sum ≤ 2 ^ 20 ∧ T₁.1.length ≤ relCap
/-- The weights as a sequence. -/
def weightSeq (w : Weights P.F) : ℕ → P.F.E := fun j => if hj : j < relCap then w ⟨j, hj⟩ else 0
/-- The table holds a chain of coins under `salt` from the view `VP`, with its weights and its first `j` levels and points. -/
def Chain (T : Table P) (salt : B32) (VP : B64) (hs : ℕ → B64) (w : Weights P.F) (ms : Levels P) (pts : Fin 5 → P.F.E) (j : ℕ) :
    Prop :=
  T (.pub (.start salt VP)) = some (hs 0) ∧ T (.pub (.weights VP (hs 0))) = some w ∧ ∀ i : Fin 5, (i : ℕ) < j →
    T (.pub (.chain salt (hs i) (ms i))) = some (hs (i + 1)) ∧ ∃ z, T (.pub (.point (hs (i + 1)))) = some z ∧ z.1 = pts i
/-- Each chain on a false statement is doomed, where `Cl T VP` names the statement of the proof from the view `VP`. -/
def Safe (Cl : Table P → B64 → Inst P → Prop) (T : Table P) : Prop := ∀ VP x salt hs w ms pts, ∀ j ≤ 5, Cl T VP x →
  Chain T salt VP hs w ms pts j → ¬ Holds x.T₁ x.T₂ →
  Nunatak.Engine.Check.Doomed (ofBit P.F) (nodes P.F) x.T₁.1 x.T₁.2.1 x.T₂.2.1 x.T₁.2.2 x.T₂.2.2 (weightSeq w)
    (Nunatak.Engine.Check.Field.stream P.F x.st) x.pv (fun i => Nunatak.Engine.Check.Field.vals P.F (ms i)) pts j
/-- What the bound on false proofs needs of the statements: one for each view, fixed once the view is named, read from a view
that the oracle gave, and of the sizes of a session. -/
structure Decodes (Cl : Table P → B64 → Inst P → Prop) : Prop where
  unique : ∀ T VP x x', Inj T → Cl T VP x → Cl T VP x' → x = x'
  back : ∀ T T' VP x, Fresh T T' → VP ∈ Names T → Cl T' VP x → Cl T VP x
  view : ∀ T VP x, Cl T VP x → ∃ y V a, T (.pub (.prover y V a)) = some VP
  fine : ∀ T VP x, Cl T VP x → Fine x.T₁ x.T₂

/-! ## The host of the tables -/
variable (P) in
/-- The main table with its mark, the streams and the cells. -/
structure Tabs where (T : Table P) (bad : Prop) (S : B64 → Option Planes) (C : Tab (Cell.Reply P))
/-- The tables, drawn as they are read. A step of the main table marks the run bad if it gives an old value, or if after it a
chain on a false statement is not doomed. -/
def base (Cl : Table P → B64 → Inst P → Prop) : (x : Base P) → Tabs P → PMF (Base.Reply P x × Tabs P)
  | .inl x, β => (lawWith (ro (Pt.law P)) x.step β.T).map fun r =>
      (r.1, { β with T := r.2, bad := β.bad ∨ Dup β.T x r.1 ∨ ¬ Safe Cl r.2 })
  | .inr (.inl V), β => (ro (V := fun _ : B64 => Planes) (fun _ => unif Planes) V β.S).map fun r => (r.1, { β with S := r.2 })
  | .inr (.inr x), β => (ro (Cell.law P) x β.C).map fun r => (r.1, { β with C := r.2 })

/-! ## The ideal answers -/
variable (P)
/-- What the ideal answers keep of an honest proof: its keys, its first view, its tables, its levels and coins, and the pair of the
verifier that `J` is not. -/
structure Proof where
  (k₁ k₂ : KeyName) (V₀ : B64) (T₁ T₂ : Side) (ms : Levels P) (c : Coins P) (pair : FinalPair P.F)
/-- What they keep alike in both games: the MACs given, the tests of MACs not given, the masks of `J` under a MAC and the tests of
other masks, and the salt that each hidden view or chain reads. -/
structure Log where
  (issued : Set (Mac P)) (tests : List (Mac P × B32)) (etas : B64 → Option Tops) (etaTests : List (B64 × Tops × P.F.E))
  (names : (Place × B64) ⊕ B64 → Option Salt)
/-- What they keep apart: a clash, the plain message of each hidden link, the shares in each hidden view, and the proofs. -/
structure Kept where
  (clash : Prop) (chan : Party × Party × B64 → Option (Body P)) (prov : Place × B64 → Option Planes) (prf : B64 → Option (Proof P))
/-- A program on the tables. -/
abbrev OnBase := Prog (Base P) (Base.Reply P)
/-- A step of the ideal answers. -/
abbrev Step := StateT (Log P × Kept P) (OnBase P)
variable {P}
def pt (x : Pt P) : OnBase P (Pt.Reply P x) := call (R := Base.Reply P) (.inl x)
def cell (x : Cell P) : OnBase P (Cell.Reply P x) := call (R := Base.Reply P) (.inr (.inr x))
def pub (x : Call P) : OnBase P (Call.Reply P x) := pt (.pub x)
/-- Notes a clash. -/
def clash : Step P Unit := modify fun g => (g.1, { g.2 with clash := True })
/-- The pad `pv` that gives the second verifier the value `vh` at the last point. -/
def padFor (T₂ : Side) (pts : Fin 5 → P.F.E) (vh : P.F.E) : P.F.E :=
  (vh - (pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 0 0 0 pts).1) /
    Nunatak.Engine.Check.lag (nodes P.F) 0 (Nunatak.Engine.Check.width T₂.1.sum 4) 0 (pts 4)

section Ideal
variable (J : Party) (held : Held P)
/-- The oracles, and the values that `J` names. -/
def open' : Hook P (Base P) (Base.Reply P) Unit := bare pub fun x => pure (held x)
/-- A MAC, as `J` names it. -/
def Mac.named (x : Mac P) : B32 := Id.run (x.read (M := Id) held)
/-- The pad of a link as `u - b₀`, where `b₀` is the first message on it. -/
def padOf (i l : Party) (V : B64) (b : Body P) : Step P (Body P) :=
  if (KeyName.pair s(i, l)).HeldBy J then pure (held (.pad i l V)) else do
    let u ← liftM (pt (P := P) (.u i l V))
    let b₀ := ((← get).2.chan (i, l, V)).getD b
    modify fun g => (g.1, { g.2 with chan := update g.2.chan (i, l, V) (some b₀) })
    pure (u - b₀)
/-- The view of an evaluator's proof. -/
def viewOf (y : Place) (V V₀ : B64) (k : KeyName) (sh : Planes) : Step P B64 :=
  if k.HeldBy J then liftM (pub (P := P) (.prover y V (some (held (.salt k V₀), sh)))) else do
    let _ ← liftM (cell (P := P) (.salt (k, V₀)))
    let VP ← liftM (pt (P := P) (.vp y V))
    let g ← get
    if g.1.names (.inl (y, V)) = none ∧ g.2.prov (y, V) = none then
      set (({ g.1 with names := update g.1.names (.inl (y, V)) (some (k, V₀)) },
        { g.2 with prov := update g.2.prov (y, V) (some sh) }) : Log P × Kept P)
    else if g.1.names (.inl (y, V)) = some (k, V₀) ∧ g.2.prov (y, V) = some sh then pure () else clash
    pure VP
/-- Keeps a proof. -/
def keep (VP : B64) (ρ : Proof P) : Step P Unit := modify fun g => (g.1, { g.2 with prf := update g.2.prf VP (some ρ) })
/-- An honest proof toward a corrupt second verifier: uniform levels, and the first verifier's pair set by the test. -/
def simTwo (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : OnBase P (Proof P) := do
  let R ← pt (.zk VP)
  let ms := simLevelVals P.F T₁.1 R
  let c ← chain (open' held) (held (.salt k₂ V₀)) VP fun _ _ => ms
  let b := pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 c.2.2 ms (held (.proofTwo k₂ VP)) c.2.1.2
  let uh := Nunatak.Engine.Check.streamOf R (Nunatak.Engine.Check.offset T₁.1.sum 4)
  pure ⟨k₁, k₂, V₀, T₁, T₂, ms, c.2.1, (uh, uh * b.1 - b.2)⟩
/-- An honest proof under a hidden salt: coins from a chain of its own, and the second verifier's pair set by the test. -/
def simOne (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : OnBase P (Proof P) := do
  let _ ← cell (.salt (k₂, V₀))
  let h₀ ← pt (.hs VP 0)
  let w ← weightsAt (open' held) VP h₀
  let pts ← each 5 fun i => do
    let h ← pt (.hs VP i.succ)
    Subtype.val <$> pub (.point h)
  let vh ← pt (.vh VP)
  let st := held (.proofOne k₁ VP)
  let a := pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 w st pts
  pure ⟨k₁, k₂, V₀, T₁, T₂, level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 w st (padFor T₂ pts vh) pts, (h₀, pts),
    (vh, a.1 * vh - a.2)⟩
/-- The prover. -/
def proveAt (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : Step P (Levels P × Coins P) :=
  if k₁.HeldBy J ∧ k₂.HeldBy J then liftM (prove (open' held) k₁ k₂ (held (.salt k₂ V₀)) VP T₁ T₂) else do
    match (← get).2.prf VP with
    | some ρ => do
      if ρ.k₁ = k₁ ∧ ρ.k₂ = k₂ ∧ ρ.V₀ = V₀ ∧ ρ.T₁ = T₁ ∧ ρ.T₂ = T₂ then pure () else clash
      pure (ρ.ms, ρ.c)
    | none =>
      if Fine T₁ T₂ ∧ Holds T₁ T₂ ∧ (k₁.HeldBy J ∨ k₂.HeldBy J) then
        if k₂.HeldBy J then do
          let ρ ← liftM (simTwo held k₁ k₂ V₀ VP T₁ T₂)
          keep VP ρ; pure (ρ.ms, ρ.c)
        else do
          let ρ ← liftM (simOne held k₁ k₂ V₀ VP T₁ T₂)
          modify fun g => ({ g.1 with names := update g.1.names (.inr VP) (some (k₂, V₀)) }, g.2)
          keep VP ρ; pure (ρ.ms, ρ.c)
      else do clash; pure 0
/-- The first verifier. -/
def firstAt (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side) : Step P (FinalPair P.F) :=
  if k₁.HeldBy J then liftM do
    let w ← weightsAt (open' held) VP c.1
    pure (pair₁ P.F T.1 T.2.1 T.2.2 w (held (.proofOne k₁ VP)) c.2)
  else do
    match (← get).2.prf VP with
    | some ρ => do
      if ρ.k₁ = k₁ ∧ ρ.c = c ∧ ρ.T₁ = T then pure () else clash
      pure ρ.pair
    | none => do clash; pure 0
/-- The second verifier. -/
def secondAt (k₂ : KeyName) (V₀ VP : B64) (ms : Levels P) (T : Side) : Step P (FinalPair P.F × Coins P) :=
  if k₂.HeldBy J then liftM (verifyTwo (open' held) k₂ (held (.salt k₂ V₀)) VP ms T) else do
    match (← get).2.prf VP with
    | some ρ => do
      if ρ.k₂ = k₂ ∧ ρ.V₀ = V₀ ∧ ρ.ms = ms ∧ ρ.T₂ = T then pure () else clash
      pure (ρ.pair, ρ.c)
    | none => do clash; pure 0
/-- **The ideal answers.** -/
def answer : (x : Core P) → Step P (Core.Reply P x)
  | .ro x => liftM (pub x)
  | .stream j V => if j = J then liftM (call (R := Base.Reply P) (.inr (.inl V))) else pure (held (.adder j V))
  | .issue x => if x.key.HeldBy J then pure (x.named held) else do
    let v ← liftM (cell (.mac x))
    modify fun g => ({ g.1 with issued := insert x g.1.issued }, g.2)
    pure v
  | .check x t => if x.key.HeldBy J then pure (t = x.named held) else do
    let v ← liftM (cell (.mac x))
    if x ∈ (← get).1.issued then pure (t = v) else do
      modify fun g => ({ g.1 with tests := (x, t) :: g.1.tests }, g.2)
      pure False
  | .seal i l V b => (b + ·) <$> padOf J held i l V b
  | .unseal i l V c => (c - ·) <$> padOf J held i l V 0
  | .etaMac j V η => if j ≠ J then pure (P.mac (held (.etaKey j V)) η) else do
    let t ← liftM (pt (P := P) (.tag V)); let _ ← liftM (cell (P := P) (.delta V))
    match (← get).1.etas V with
    | none => modify fun g => ({ g.1 with etas := update g.1.etas V (some η) }, g.2)
    | some η₀ => if η₀ = η then pure () else clash
    pure t
  | .etaCheck j V η t => if j ≠ J then pure (t = P.mac (held (.etaKey j V)) η) else do
    match (← get).1.etas V with
    | none => do clash; pure False
    | some η₀ => if η₀ = η then (t = ·) <$> liftM (pt (P := P) (.tag V)) else do
      modify fun g => ({ g.1 with etaTests := (V, η, t) :: g.1.etaTests }, g.2)
      pure False
  | .proveD k₁ k₂ V₀ VP T₁ T₂ => proveAt J held k₁ k₂ V₀ VP T₁ T₂
  | .proveE y V V₀ k₁ k₂ sh T₁ T₂ => do
    let VP ← viewOf J held y V V₀ k₂ sh
    (VP, ·) <$> proveAt J held k₁ k₂ V₀ VP T₁ T₂
  | .first k₁ VP c T => firstAt J held k₁ VP c T
  | .secondD k₂ V₀ VP ms T => secondAt J held k₂ V₀ VP ms T
  | .secondE y V V₀ k₂ sh ms T => do
    let VP ← viewOf J held y V V₀ k₂ sh
    (VP, ·) <$> secondAt J held k₂ V₀ VP ms T
end Ideal
variable (P) in
/-- The state of the ideal answers. -/
abbrev St := (Log P × Kept P) × Tabs P
/-- The ideal answers on their tables. -/
def ideal (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop) :
    (x : Core P) → St P → PMF (Core.Reply P x × St P) := under (base Cl) fun x g => (answer J held x).run g
/-- The first state. -/
def St.init : St P :=
  ((⟨∅, [], fun _ => none, [], fun _ => none⟩, ⟨False, fun _ => none, fun _ => none, fun _ => none⟩),
    ⟨fun _ => none, False, fun _ => none, fun _ => none⟩)
/-- A call of an oracle named the salt of a hidden view or chain. -/
def Hit (L : Log P) (T : Table P) (C : Tab (Cell.Reply P)) : Prop := ∃ s nm, C (.salt nm) = some s ∧
  ((∃ y V sh, T (.pub (.prover y V (some (s, sh)))) ≠ none ∧ L.names (.inl (y, V)) = some nm) ∨
   (∃ VP, T (.pub (.start s VP)) ≠ none ∧ L.names (.inr VP) = some nm) ∨
   (∃ h m VP i, T (.pub (.chain s h m)) ≠ none ∧ T (.hs VP i) = some h ∧ L.names (.inr VP) = some nm))
/-- A MAC that no honest party had given, or a MAC on other masks of `J`, would have passed its test. -/
def Passed (L : Log P) (T : Table P) (C : Tab (Cell.Reply P)) : Prop :=
  (∃ x ∈ L.tests, C (.mac x.1) = some x.2) ∨
  ∃ x ∈ L.etaTests, ∃ η₀ t₀ Δ, L.etas x.1 = some η₀ ∧ T (.tag x.1) = some t₀ ∧ C (.delta x.1) = some Δ ∧
    x.2.2 = P.mac (Δ, t₀ - P.mac (Δ, 0) η₀) x.2.1
/-- The events that both games share. -/
def St.Lost (σ : St P) : Prop := σ.2.bad ∨ Hit σ.1.1 σ.2.T σ.2.C ∨ Passed σ.1.1 σ.2.T σ.2.C
/-- The ideal answers may differ from the others. -/
def St.Dead (σ : St P) : Prop := σ.1.2.clash ∨ σ.Lost
end Stateless.Steps.Ops
