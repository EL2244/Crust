import DealtWrap.Protocol.Statement.Shares
/-! # The dealt wrap with whole responses: the protocol as a game

One dealer is honest. The adversary corrupts fewer than `T` parties at the start, and plays them, the network, the coordinator and
the store. It calls the dealer and the honest parties in any order, on many sets and attempts at once.

* **Keys** come from outside: a stock key, and a uniform sharing of `s₁` of degree `T - 1` over the field of `q` elements. The adversary
  gets `ρ`, all of `t` and the points of the corrupt parties. Each party holds the true `t` and the true description.
* **Seeds are ideal.** The share of an honest party is a fresh uniform value, and so is each draw of the dealer.
* **Corrupt members** of a set enter by the sum of their shares alone. The adversary names this sum when a set or an attempt is
  dealt, so their seeds may expand in any way.
* **Names.** A set has a number, and an attempt is named by its set and a number. Each use of `G` is an independent random oracle,
  and its input names the set or the attempt. `H` and ExpandA are fixed functions.
* **Marks and records.** In the protocol a rising counter keeps a party from starting an attempt twice. Here a party starts each
  attempt at most once, in any order. A request holds one pair of a number and a digest, and a longer list is a sequence of
  requests. Each request counts as approved. Records and stored vectors never move back. Restarts, drops and closed attempts only
  take steps away, which the adversary gets by not calling them.
* **Late dealing.** Parties answer on stored attempts alone. This loses nothing (no claim), since the dealer's draws do not depend on the
  time of dealing: an adversary that wants answers first asks for the entry and reads it later, at one more call.
* **Step 2** is sent whole, in the act that fixes `c`. A repeat and a request for bits give parts of the same message.
* **The cap** counts the attempts that some honest party starts, over all sets. No party keeps it, so it is a premise on the
  adversary: one that stays within it never meets this refusal.
* **Refusals.** A call out of order or with a failed test gets no answer and changes nothing. -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
set_option synthInstance.maxSize 512

/-- The numbers of parties, of names for sets and for attempts in a set, the threshold, the cap on started attempts, the number of
each party in the sharing of the key, the corrupt parties, and whether the dealer serves sets that load the key. -/
structure Setting where
  (parties sets names T attempts : ℕ) (number : Fin parties → Fq) (corrupt : Finset (Fin parties)) (loads : Bool)
variable (S : Setting)
/-- The numbers are distinct and not zero, and fewer than `T` parties are corrupt. -/
def Setting.Valid : Prop := Injective S.number ∧ (∀ i, S.number i ≠ 0) ∧ #S.corrupt < S.T
abbrev Party := Fin S.parties
abbrev SetNo := Fin S.sets
abbrev Slot := SetNo S × Fin S.names
/-- A request: the formatted message `M'`, the attempt and a digest. -/
structure Request where (msg : Bytes) (slot : Slot S) (dg : Dig)
/-- The points of a uniform sharing of `s₁` of degree `T - 1`. -/
def sharing (s : Pair) : PMF (Party S → Vec 5 Fq) :=
  (fun f i => modq s.1 + ∑ e : Fin (S.T - 1), S.number i ^ (e.val + 1) • f e) <$> unif (Fin (S.T - 1) → Vec 5 Fq)
variable {S}
/-- The Lagrange weight of `i` in a set, at 0. -/
def weight (members : Finset (Party S)) (i : Party S) : Fq := ∏ l ∈ members.erase i, S.number l * (S.number l - S.number i)⁻¹
variable (S)

/-! ## Oracles and calls -/
/-- The uses of `G`: the two pads under `k_w`, the digests `dg_V` and `dg`, the stream of a release key, the digest of a request, and
the digest `dg_S` of the key of a check. -/
inductive Oracle
  | padW (a : Slot S) (k : Bits) | padV (a : Slot S) (k : Bits)
  | digV (a : Slot S) (ctV : Text 1536 19) | dig (a : Slot S) (k : Bits) (ctW : Text 1536 4) (dgV : Dig)
  | stream (a : Slot S) (κ : K) | request (r : Request S) | tag (n : SetNo S) (κ : Nine)
variable {S}
abbrev Oracle.Answer : Oracle S → Type
  | padW .. => Text 1536 4 | padV .. => Text 1536 19 | digV .. => Dig | dig .. => Dig | stream .. => Vec 5 ℤ
  | request _ => Dig | tag .. => Bits
/-- All answers are uniform, those of the stream on `[-288, 287]`. -/
def Oracle.law : (z : Oracle S) → PMF z.Answer
  | padW .. => unif _ | padV .. => unif _ | digV .. => unif _ | dig .. => unif _ | stream .. => boxInt 5 (-288) 575
  | request _ => unif _ | tag .. => unif _
variable (S)
/-- Two calls of the dealer, where `known` is the sum of the corrupt members' shares, three steps of loading and three of signing. -/
inductive Call
  | oracle (z : Oracle S)
  | set (n : SetNo S) (members : Finset (Party S)) (holds : Bool) (known : SetShare) | store (a : Slot S) (known : TryShare)
  | point (i : Party S) (n : SetNo S) | check (i : Party S) (n : SetNo S) (D : Vec 5 Fq) | ready (i : Party S) (n : SetNo S) (κ : Nine)
  | first (i : Party S) (r : Request S)
  | second (i : Party S) (a : Slot S) (k : Bits) (ctW : Text 1536 4) (dgV : Dig)
  | third (i : Party S) (a : Slot S) (psi : Vec 5 (ZMod M)) (ctV : Text 1536 19)
variable {S}
/-- In order: the corrections of a set with `dg_S`; the entry of an attempt, which holds `ct_w`, `ct_V`, `dg` and the correction of `R`; and
the messages. -/
abbrev Call.Reply : Call S → Type
  | oracle z => z.Answer
  | set .. => Option (SetStored × Bits) | store .. => Option (Text 1536 4 × Text 1536 19 × Dig × K)
  | point .. => Option (Vec 5 Fq) | check .. => Option Nine | ready .. => Bool
  | first .. => Option Bits | second .. => Option (Vec 5 (ZMod M)) | third .. => Option K
def Call.isOracle : Call S → Bool | oracle _ => true | _ => false

/-! ## What the parties keep -/
/-- The last step that a party took on an attempt, with the fields that it wrote. -/
inductive Step
  | opened | picked (k : Bits) (dgV : Dig) (w1 : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ) | locked (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M))
variable (S)
structure Record where (req : Request S) (rq : Dig) (step : Step)
/-- The vector that a party has stored for a set, whether the set is ready there, the records, and the attempts that some party has
started. -/
structure Log where
  (vector : SetNo S → Party S → Option (Vec 5 Fq)) (ready : SetNo S → Finset (Party S))
  (records : Slot S → Party S → Option (Record S)) (started : Finset (Slot S))
variable {S}
def Log.empty : Log S := ⟨fun _ _ => none, fun _ => ∅, fun _ _ => none, ∅⟩
def Log.put (l : Log S) (a : Slot S) (i : Party S) (x : Record S) : Log S :=
  { l with records := update l.records a (update (l.records a) i (some x)), started := insert a l.started }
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
/-- A set: its members, the bit, the MAC keys, `dg_S` and the shares. -/
structure Signers where (members : Finset (Party S)) (holds : Bool) (keys : SetFree) (dg : Bits) (share : Party S → SetShare)
/-- A stored attempt: the shares, and, for the verdict alone, `dg` with the dealer's draw. -/
structure Entry where (share : Party S → TryShare) (dg : Dig) (m : Vec 5 ℤ) (d : Drawn)
structure State where (sets : SetNo S → Option (Signers S)) (entries : Slot S → Option (Entry S)) (log : Log S)
variable {S}
def honest (members : Finset (Party S)) : Finset (Party S) := members \ S.corrupt
variable (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair) (points : Party S → Vec 5 Fq)
/-- `μ`, `c~` and `c` as FIPS 204 forms them, under the fixed function `H`. -/
def muOf (t : Vec 6 Fq) (msg : Bytes) : Bytes := take 64 (H (take 64 (H (PK.of a₀ t).encode) ++ msg))
def ctOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode w1))
def cOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctOf H mu w1))

def answer : (x : Call S) → State S → Prog (Oracle S) Oracle.Answer (x.Reply × State S)
  | .oracle z, σ => (·, σ) <$> call z
  | .set n members holds known, σ => if σ.sets n = none ∧ #members = S.T ∧ (holds ∨ S.loads) then do
      let share ← sample (unif (Party S → SetShare)); let sum := known + ∑ i ∈ honest members, share i
      let dg ← if holds then pure 0 else call (Oracle.tag n sum.1.2.2.2.1)
      pure (some (setValues holds a₀.2 s sum.1 - sum.2, dg),
        { σ with sets := update σ.sets n (some ⟨members, holds, sum.1, dg, share⟩) })
    else pure (none, σ)
  | .store a known, σ => match σ.sets a.1, σ.entries a with
    | some g, none => do
      let share ← sample (unif (Party S → TryShare)); let sum := known + ∑ i ∈ honest g.members, share i
      let κ ← sample (unif K); let m' ← sample (boxInt 6 (-9) 17); let u ← sample (unif (Vec 6 (ZMod 16)))
      let m ← call (Oracle.stream a κ)
      let d := Drawn.of a₀.2 (Gyre.Online.maskSample a₀.2 (m, m')) sum.1.2 u
      let ctW := Text.of 4 (fun j => (d.w1 j).val) + (← call (Oracle.padW a sum.1.1))
      let ctV := Text.of 19 (fun j => (d.V j).val / 16) + (← call (Oracle.padV a sum.1.1))
      let dg ← call (Oracle.dig a sum.1.1 ctW (← call (Oracle.digV a ctV)))
      pure (some (ctW, ctV, dg, κ + onVec g.keys.1 sum.1.2 + onDig g.keys.2.1 dg - sum.2),
        { σ with entries := update σ.entries a (some ⟨share, dg, m, d⟩) })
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
        pure (some (response (σ.log.vector a.1 i) c (g.share i) (e.share i)),
          { σ with log := σ.log.put a i ⟨r, rq, .picked k dgV w1 c⟩ })
      else pure (none, σ)
    | _, _, _ => pure (none, σ)
  | .third i a psi ctV, σ => match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨r, rq, .picked k dgV w1 c⟩ => do
      let d ← call (Oracle.digV a ctV); let p ← call (Oracle.padV a k)
      pure <| if d = dgV ∧ Test a₀.2 (image a₀.2 s) c w1 psi (ctV - p).vals then
        (some (lock (σ.log.vector a.1 i) rq r.dg c psi (g.share i) (e.share i)),
          { σ with log := σ.log.put a i ⟨r, rq, .locked c psi⟩ })
      else (none, σ)
    | _, _, _ => pure (none, σ)

/-! ## The game -/
/-- **A message counts as signed** once all honest members of a set have taken step 1 of one attempt, each on a request that holds it. -/
def State.Signed (σ : State S) (msg : Bytes) : Prop := ∃ a, ∃ g ∈ σ.sets a.1, σ.log.All (honest g.members) a (·.msg = msg)
/-- **A signature counts as given** once all honest members have taken step 1 of its attempt on one request with the true digest, if
the attempt passes the test on its true values. -/
def State.Given (σ : State S) (msg : Bytes) (sig : Sig) : Prop := ∃ a, ∃ g ∈ σ.sets a.1, ∃ e ∈ σ.entries a,
  let t := image a₀.2 s; let mu := muOf H a₀ t msg; let c := cOf H mu e.d.w1; let v := e.d.view .V s c
  σ.log.All (honest g.members) a (· = ⟨msg, a, e.dg⟩) ∧ Passes .V a₀.2 t c v ∧ sig = signature a₀.2 t (ctOf H mu e.d.w1) c v e.m
variable (S)
/-- An adversary gets the seed, the matrix, all of `t` and the points of the corrupt parties. -/
abbrev Adversary := Gyre.Online.Key × (Party S → Option (Vec 5 Fq)) → Prog (Call S) Call.Reply (Bytes × Sig)
variable {S}
/-- The points of the corrupt parties. -/
def leaked (points : Party S → Vec 5 Fq) : Party S → Option (Vec 5 Fq) := fun i => if i ∈ S.corrupt then some (points i) else none
/-- **The forgery game.** The adversary wins with a signature that the stock verifier accepts, on a message that is not signed, or, in
the strong game, with a pair that was not given. -/
def chance (expandA : Rho → Mat) (strong : Bool) (B : Adversary S) : ℝ := (Env.random Oracle.law).Pr do
  let rho ← sample (unif Rho); let a₀ := (rho, expandA rho); let s ← sample Stock.key; let points ← sample (sharing S s)
  let t := image a₀.2 s
  let ((m, sig), σ) ← (B ((a₀, t), leaked points)).serve (answer H a₀ s points) ⟨fun _ => none, fun _ => none, .empty⟩
  pure ((← accepts (fun x => pure (H x)) 55 (.of a₀ t) m sig) ∧ if strong then ¬ σ.Given H a₀ s m sig else ¬ σ.Signed m)
end DealtWrap.Protocol
