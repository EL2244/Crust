import DealtWrap.Protocol.Statement
/-! # The dealt wrap in both forms: the protocol as a game

One key serves sets of two forms: with whole responses, as in `DealtWrap.Protocol`, and with the low part first. The game reads
the protocol as `Protocol/Statement/Game` does (keys, seeds, corrupt members, names, marks, late dealing, the cap and refusals), and
takes its settings, shares, requests and steps from there. A flag of a set fixes the form of its attempts. These are the changes for a
set with the low part first.

* The set always loads the key, and also shares `-A r` modulo `q`. With the public part `t - A (D - 4)` this is a sharing of `s₂`.
* An attempt also shares `x` modulo `q` and a free key `κ`. The key under the lock is `κ_V`. It gives the pad and the digest of `V`, and the mask
  is the stream of the pair `(κ_V, κ)`. The store shows `dg_V` and the whole correction of `x`, of which the protocol stores 18 bits.
* Step 2 also gives the whole share of the low part `ψ'`, of which the protocol sends bits on request.
* Step 3 tests (a) alone. Step 4 tests the digest of `V` and runs the whole test, and then gives the share of `κ`. It may come again.

The dealer draws the further shares for all sets, and in the form with whole responses nobody reads them. In the code the key under the
lock is `κ` in both forms, and the free key is `κ'` or the second part of `More`. -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
set_option synthInstance.maxSize 512
variable (S : Setting)

/-- The kind of the attempts of a set. -/
def kind : Bool → Kind | true => .L | false => .V
/-- The further values of an attempt: `x`, which is stored, and `κ`, which is free. -/
abbrev More := Vec 6 Fq × K
/-- Test (a). -/
def Inside (psi : Vec 5 (ZMod M)) : Prop := ∀ i, 196 ≤ (psi i).val ∧ (psi i).val < M - 196
/-- Step 2, the share of the low part: `x - 16 c s₂`, where the share of `s₂` is minus the share `y` of `-A r`. -/
def lowShare (c : Fin 256 → ℤ) (y x : Vec 6 Fq) : Vec 6 Fq := x + 16 • scale c y

/-! ## Oracles and calls -/
/-- The uses of `G` of the first form, and three more: the pad and the digest of `V` under `κ_V`, and the stream of `(κ_V, κ)`. -/
inductive Oracle
  | padW (a : Slot S) (k : Bits) | padV (a : Slot S) (k : Bits)
  | digV (a : Slot S) (ctV : Text 1536 19) | dig (a : Slot S) (k : Bits) (ctW : Text 1536 4) (dgV : Dig)
  | stream (a : Slot S) (κ : K) | request (r : Request S) | tag (n : SetNo S) (κ : Nine)
  | padL (a : Slot S) (κ : K) | digL (a : Slot S) (κ : K) (ctV : Text 1536 19) | mask (a : Slot S) (κ κ' : K)
variable {S}
abbrev Oracle.Answer : Oracle S → Type
  | padW .. => Text 1536 4 | padV .. => Text 1536 19 | digV .. => Dig | dig .. => Dig | stream .. => Vec 5 ℤ
  | request _ => Dig | tag .. => Bits | padL .. => Text 1536 19 | digL .. => Dig | mask .. => Vec 5 ℤ
/-- All answers are uniform, those of the two streams on `[-288, 287]`. -/
def Oracle.law : (z : Oracle S) → PMF z.Answer
  | padW .. => unif _ | padV .. => unif _ | digV .. => unif _ | dig .. => unif _ | stream .. => boxInt 5 (-288) 575
  | request _ => unif _ | tag .. => unif _ | padL .. => unif _ | digL .. => unif _ | mask .. => boxInt 5 (-288) 575
variable (S)
/-- Two calls of the dealer, where `known` and `more` are the sums of the corrupt members' shares, three steps of loading, and the steps of
signing. `third` belongs to the first form, and `thirdLow` and `fourth` to the second. -/
inductive Call
  | oracle (z : Oracle S)
  | set (n : SetNo S) (members : Finset (Party S)) (holds lowFirst : Bool) (known : SetShare) (more : Vec 6 Fq)
  | store (a : Slot S) (known : TryShare) (more : More)
  | point (i : Party S) (n : SetNo S) | check (i : Party S) (n : SetNo S) (D : Vec 5 Fq) | ready (i : Party S) (n : SetNo S) (κ : Nine)
  | first (i : Party S) (r : Request S)
  | second (i : Party S) (a : Slot S) (k : Bits) (ctW : Text 1536 4) (dgV : Dig)
  | third (i : Party S) (a : Slot S) (psi : Vec 5 (ZMod M)) (ctV : Text 1536 19)
  | thirdLow (i : Party S) (a : Slot S) (psi : Vec 5 (ZMod M))
  | fourth (i : Party S) (a : Slot S) (κ : K) (ctV : Text 1536 19)
variable {S}
/-- In order: the corrections of a set with `dg_S` and the correction of `-A r`; the entry of an attempt, with `dg_V` and the correction of `x`
in the second form; and the messages. -/
abbrev Call.Reply : Call S → Type
  | oracle z => z.Answer
  | set .. => Option (SetStored × Bits × Vec 6 Fq) | store .. => Option ((Text 1536 4 × Text 1536 19 × Dig × K) × Option (Dig × Vec 6 Fq))
  | point .. => Option (Vec 5 Fq) | check .. => Option Nine | ready .. => Bool
  | first .. => Option Bits | second .. => Option (Vec 5 (ZMod M) × Vec 6 Fq) | third .. => Option K | thirdLow .. => Option K
  | fourth .. => Option K
def Call.isOracle : Call S → Bool | oracle _ => true | _ => false

/-! ## What the parties keep -/
variable (S)
/-- As in the first form, with the digest of `V` and `w₁`, which a party keeps from step 2 on. -/
structure Log where
  (vector : SetNo S → Party S → Option (Vec 5 Fq)) (ready : SetNo S → Finset (Party S))
  (records : Slot S → Party S → Option (Record S)) (started : Finset (Slot S)) (kept : Slot S → Party S → Dig × Vec 6 (ZMod 16))
variable {S}
def Log.empty : Log S := ⟨fun _ _ => none, fun _ => ∅, fun _ _ => none, ∅, fun _ _ => 0⟩
def Log.put (l : Log S) (a : Slot S) (i : Party S) (x : Record S) : Log S :=
  { l with
    records := update l.records a (update (l.records a) i (some x)), started := insert a l.started
    kept := match x.step with | .picked _ dgV w1 _ => update l.kept a (update (l.kept a) i (dgV, w1)) | _ => l.kept }
def Log.hold (l : Log S) (n : SetNo S) (i : Party S) (D : Vec 5 Fq) : Log S :=
  { l with vector := update l.vector n (update (l.vector n) i (some D)) }
def Log.finish (l : Log S) (n : SetNo S) (i : Party S) : Log S := { l with ready := update l.ready n (insert i (l.ready n)) }
/-- Step 2 of loading takes a vector with all values from 8 on, if the party has stored none or this one. -/
def Log.Takes (l : Log S) (n : SetNo S) (i : Party S) (D : Vec 5 Fq) : Prop :=
  (∀ j, 8 ≤ (D j).val) ∧ (l.vector n i = none ∨ l.vector n i = some D)
/-- Party `i` may start the attempt `a` if the set is ready there and it has not done so, within the cap on started attempts. -/
def Log.Starts (l : Log S) (holds : Bool) (a : Slot S) (i : Party S) : Prop :=
  (holds ∨ i ∈ l.ready a.1) ∧ l.records a i = none ∧ (a ∈ l.started ∨ #l.started < S.attempts)
/-- All of `honest` have taken step 1 on the attempt `a`, each on a request that meets `p`. -/
def Log.All (l : Log S) (honest : Finset (Party S)) (a : Slot S) (p : Request S → Prop) : Prop :=
  ∀ i ∈ honest, ∃ x ∈ l.records a i, p x.req

/-! ## The dealer and the honest parties -/
variable (S)
/-- A set: its members, the bit, the MAC keys, `dg_S` and the shares, with its form and the shares of `-A r`. -/
structure Signers where
  (members : Finset (Party S)) (holds : Bool) (keys : SetFree) (dg : Bits) (share : Party S → SetShare) (lowFirst : Bool)
  (lows : Party S → Vec 6 Fq)
/-- A stored attempt: the shares, and, for the verdict alone, `dg` with the dealer's draw. -/
structure Entry where (share : Party S → TryShare) (more : Party S → More) (dg : Dig) (m : Vec 5 ℤ) (d : Drawn)
structure State where (sets : SetNo S → Option (Signers S)) (entries : Slot S → Option (Entry S)) (log : Log S)
variable {S}
/-- Where the dealer reads the mask, the pad of `V` and its digest, in the two forms. -/
def readMask (a : Slot S) (κ κ' : K) : Bool → Prog (Oracle S) Oracle.Answer (Vec 5 ℤ)
  | true => call (Oracle.mask a κ κ') | false => call (Oracle.stream a κ)
def readPad (a : Slot S) (k : Bits) (κ : K) : Bool → Prog (Oracle S) Oracle.Answer (Text 1536 19)
  | true => call (Oracle.padL a κ) | false => call (Oracle.padV a k)
def readDigest (a : Slot S) (κ : K) (ctV : Text 1536 19) : Bool → Prog (Oracle S) Oracle.Answer Dig
  | true => call (Oracle.digL a κ ctV) | false => call (Oracle.digV a ctV)
variable (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair) (points : Party S → Vec 5 Fq)

def answer : (x : Call S) → State S → Prog (Oracle S) Oracle.Answer (x.Reply × State S)
  | .oracle z, σ => (·, σ) <$> call z
  | .set n members holds lowFirst known more, σ =>
    if σ.sets n = none ∧ #members = S.T ∧ (holds ∨ S.loads) ∧ ¬ (holds ∧ lowFirst) then do
      let share ← sample (unif (Party S → SetShare)); let sum := known + ∑ i ∈ honest members, share i
      let lows ← sample (unif (Party S → Vec 6 Fq))
      let dg ← if holds then pure 0 else call (Oracle.tag n sum.1.2.2.2.1)
      pure (some (setValues holds a₀.2 s sum.1 - sum.2, dg,
          if lowFirst then -a₀.2.app sum.1.2.2.1 - (more + ∑ i ∈ honest members, lows i) else 0),
        { σ with sets := update σ.sets n (some ⟨members, holds, sum.1, dg, share, lowFirst, lows⟩) })
    else pure (none, σ)
  | .store a known more, σ => match σ.sets a.1, σ.entries a with
    | some g, none => do
      let share ← sample (unif (Party S → TryShare)); let sum := known + ∑ i ∈ honest g.members, share i
      let share' ← sample (unif (Party S → More)); let sum' := more + ∑ i ∈ honest g.members, share' i
      let κ ← sample (unif K); let m' ← sample (boxInt 6 (-9) 17); let u ← sample (unif (Vec 6 (ZMod 16)))
      let m ← readMask a κ sum'.2 g.lowFirst
      let d := Drawn.of a₀.2 (Gyre.Online.maskSample a₀.2 (m, m')) sum.1.2 u
      let ctW := Text.of 4 (fun j => (d.w1 j).val) + (← call (Oracle.padW a sum.1.1))
      let ctV := Text.of 19 (fun j => (d.V j).val / 16) + (← readPad a sum.1.1 κ g.lowFirst)
      let dgV ← readDigest a κ ctV g.lowFirst
      let dg ← call (Oracle.dig a sum.1.1 ctW dgV)
      pure (some ((ctW, ctV, dg, κ + onVec g.keys.1 sum.1.2 + onDig g.keys.2.1 dg - sum.2),
          if g.lowFirst then some (dgV, d.x - sum'.1) else none),
        { σ with entries := update σ.entries a (some ⟨share, share', dg, m, d⟩) })
    | _, _ => pure (none, σ)
  | .point i n, σ => pure (((σ.sets n).filter fun g => i ∈ honest g.members ∧ ¬ g.holds).map fun g =>
      weight g.members i • points i + (g.share i).1.2.2.1, σ)
  | .check i n D, σ => pure <| match σ.sets n with
    | some g => if i ∈ honest g.members ∧ ¬ g.holds ∧ σ.log.Takes n i D then
        (some (check a₀.2 (image a₀.2 s) D (g.share i)), { σ with log := σ.log.hold n i D }) else (none, σ)
    | none => (none, σ)
  | .ready i n κ, σ => match σ.sets n with
    | some g => if σ.log.vector n i ≠ none then do
        pure (if (← call (Oracle.tag n κ)) = g.dg then (true, { σ with log := σ.log.finish n i }) else (false, σ))
      else pure (false, σ)
    | none => pure (false, σ)
  | .first i r, σ => match σ.sets r.slot.1, σ.entries r.slot with
    | some g, some e => if i ∈ honest g.members ∧ σ.log.Starts g.holds r.slot i then do
        let rq ← call (Oracle.request r)
        pure (some (e.share i).1.1, { σ with log := σ.log.put r.slot i ⟨r, rq, .opened⟩ })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .second i a k ctW dgV, σ => match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨r, rq, .opened⟩ => do
      if (← call (Oracle.dig a k ctW dgV)) = r.dg then
        let w := ctW - (← call (Oracle.padW a k)); let w1 : Vec 6 (ZMod 16) := fun j => w.vals j
        let c := cOf H (muOf H a₀ (image a₀.2 s) r.msg) w1
        pure (some (response (σ.log.vector a.1 i) c (g.share i) (e.share i),
            if g.lowFirst then lowShare c (g.lows i) (e.more i).1 else 0),
          { σ with log := σ.log.put a i ⟨r, rq, .picked k dgV w1 c⟩ })
      else pure (none, σ)
    | _, _, _ => pure (none, σ)
  | .third i a psi ctV, σ => match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨r, rq, .picked k dgV w1 c⟩ => do
      let d ← call (Oracle.digV a ctV); let p ← call (Oracle.padV a k)
      pure <| if d = dgV ∧ Test a₀.2 (image a₀.2 s) c w1 psi (ctV - p).vals ∧ ¬ g.lowFirst then
        (some (lock (σ.log.vector a.1 i) rq r.dg c psi (g.share i) (e.share i)),
          { σ with log := σ.log.put a i ⟨r, rq, .locked c psi⟩ })
      else (none, σ)
    | _, _, _ => pure (none, σ)
  | .thirdLow i a psi, σ => pure <| match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨r, rq, .picked _ _ _ c⟩ => if g.lowFirst ∧ Inside psi then
        (some (lock (σ.log.vector a.1 i) rq r.dg c psi (g.share i) (e.share i)),
          { σ with log := σ.log.put a i ⟨r, rq, .locked c psi⟩ })
      else (none, σ)
    | _, _, _ => (none, σ)
  | .fourth i a κ ctV, σ => match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨_, _, .locked c psi⟩ => do
      let d ← call (Oracle.digL a κ ctV); let p ← call (Oracle.padL a κ)
      pure (if d = (σ.log.kept a i).1 ∧ Test a₀.2 (image a₀.2 s) c (σ.log.kept a i).2 psi (ctV - p).vals ∧ g.lowFirst then
        some (e.more i).2 else none, σ)
    | _, _, _ => pure (none, σ)

/-! ## The game -/
/-- **A message counts as signed** once all honest members of a set have taken step 1 of one attempt, each on a request that holds it. -/
def State.Signed (σ : State S) (msg : Bytes) : Prop := ∃ a, ∃ g ∈ σ.sets a.1, σ.log.All (honest g.members) a (·.msg = msg)
/-- **A signature counts as given** once all honest members have taken step 1 of its attempt on one request with the true digest, if
the attempt passes the test on its true values. -/
def State.Given (σ : State S) (msg : Bytes) (sig : Sig) : Prop := ∃ a, ∃ g ∈ σ.sets a.1, ∃ e ∈ σ.entries a,
  let t := image a₀.2 s; let mu := muOf H a₀ t msg; let c := cOf H mu e.d.w1; let v := e.d.view (kind g.lowFirst) s c
  σ.log.All (honest g.members) a (· = ⟨msg, a, e.dg⟩) ∧ Passes (kind g.lowFirst) a₀.2 t c v ∧
    sig = signature a₀.2 t (ctOf H mu e.d.w1) c v e.m
variable (S)
/-- An adversary gets the seed, the matrix, all of `t` and the points of the corrupt parties. -/
abbrev Adversary := Gyre.Online.Key × (Party S → Option (Vec 5 Fq)) → Prog (Call S) Call.Reply (Bytes × Sig)
variable {S}
/-- **The forgery game.** The adversary wins with a signature that the stock verifier accepts, on a message that is not signed, or, in
the strong game, with a pair that was not given. -/
def chance (expandA : Rho → Mat) (strong : Bool) (B : Adversary S) : ℝ := (Env.random Oracle.law).Pr do
  let rho ← sample (unif Rho); let a₀ := (rho, expandA rho); let s ← sample Stock.key; let points ← sample (sharing S s)
  let t := image a₀.2 s
  let ((m, sig), σ) ← (B ((a₀, t), leaked points)).serve (answer H a₀ s points) ⟨fun _ => none, fun _ => none, .empty⟩
  pure ((← accepts (fun x => pure (H x)) 55 (.of a₀ t) m sig) ∧ if strong then ¬ σ.Given H a₀ s m sig else ¬ σ.Signed m)
end DealtWrap.LowFirst
