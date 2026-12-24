import Block.Statement.Messages
/-! # The protocol seen from the true values

All messages are sums over the honest parties, and all but two are linear in the shares. So the protocol has a core with
one party, which holds the true values of each session. Each call names the replies of the coordinator, and its answer is
the message of that party. The caller adds what it knows: the named shares, and the parts of the other honest parties.

* A check names the sum of all other check shares before it shows the check value `δ`, and it passes if the two cancel. It
  may name a set `τ` of such sums. One is enough for static corruption.
* A coin is drawn on a kept key, within the cap on blocks.
* A batch names the coin of its session, the part `a` of each nonce that the party does not hold, and the public digits.
* The last round names the part of the party's response modulo `q` that the caller knows.

A call out of turn gets no answer. The caller wins with a signature on a message that no attempt was opened for. -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
variable [kit : Kit]

/-- `keying` starts a key generation, or a resharing of the shares that the session `old` wrote. -/
inductive Call
  | oracle (z : Oracle)
  | keying (sid : ℕ) (old : Option ℕ) | seed (sid : ℕ) (D : Auth) (sd : LateSeed) (τ : Finset F)
  | opened (sid : ℕ) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) (τ : Finset F)
  | coin (sid : ℕ) | batch (sid old : ℕ) (k : kit.Pub) (a : Slot → Vec 5 Fp × Vec 6 Fp) (pub : Slot → Digits)
  | loaded (sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp) (τ : Finset F)
  | commit (sid : ℕ) (a : Slot) (msg : Bytes) | test (sid : ℕ) (a : Slot) (W : Fin 768 → Fp)
  | mask (sid : ℕ) (a : Slot) (v : Fp) | respond (sid : ℕ) (a : Slot) (σ : F) (known : Vec 5 Fq)
/-- `keying` shows the first two messages. If its check passes, `seed` also shows the next message and the value at 0 of
the receivers' lists. -/
abbrev Call.Reply : Call → Type
  | oracle z => z.Answer
  | seed .. => Option (F × Option (Val × (Fin 21 → Fq)))
  | opened .. | loaded .. => Option F
  | coin _ => Option kit.Pub
  | _ => Option Val
def Call.isOracle : Call → Bool | oracle _ => true | _ => false

inductive KeyingStage | started | seeded (sd : LateSeed) | kept | ended
inductive BatchStage | started | ready (d : KeyVec) (dw : Slot → Fin 768 → Fp) | ended
inductive TryStage | fresh | opened (msg : Bytes) | tested (W : Fin 768 → Fp) (c : Poly) | masked (c : Poly) | done
/-- The public part of the state, which the simulator keeps too. `count` counts resharings and batches, and `coins` lists
the coins by session. -/
structure Public where
  (key : Option Key) (made : Bool) (count : ℕ × ℕ) (signed : List Bytes)
  (keying : ℕ → Option (Bool × KeyingStage)) (batch : ℕ → Option (ℕ × kit.Pub × (Slot → Digits) × BatchStage))
  (tries : ℕ → Slot → TryStage) (coins : List (ℕ × kit.Pub))
def Public.init : Public := ⟨none, false, 0, [], fun _ => none, fun _ => none, fun _ _ => .fresh, []⟩
namespace Public
variable (Q : Caps) (p : Public)
def Kept (o : ℕ) : Prop := ∃ g, p.keying o = some (g, .kept)
/-- A session may start under a new name and within its cap, and on shares that were kept. -/
def Starts (sid : ℕ) (old : Option ℕ) : Prop :=
  p.keying sid = none ∧ old.elim (p.made = false) fun o => p.Kept o ∧ p.count.1 < Q.resharings
def Tosses (sid : ℕ) : Prop := p.key.isSome ∧ p.coins.lookup sid = none ∧ p.coins.length < Q.blocks
def toss (sid : ℕ) (k : kit.Pub) : Public := { p with coins := p.coins ++ [(sid, k)] }
def Batches (sid old : ℕ) (k : kit.Pub) : Prop :=
  p.batch sid = none ∧ p.Kept old ∧ p.count.2 < Q.blocks ∧ p.coins.lookup sid = some k
def start (sid : ℕ) (old : Option ℕ) : Public :=
  { p with keying := update p.keying sid (some (old.isNone, .started)), made := true, count := p.count + (old.isSome.toNat, 0) }
def stage (sid : ℕ) (gen : Bool) (x : KeyingStage) : Public := { p with keying := update p.keying sid (gen, x) }
/-- The end of a key generation or resharing whose last check gave `ok`. -/
def finish (sid : ℕ) (gen : Bool) (ok : Prop) (sd : LateSeed) (b : F) (t : Vec 6 Fp) : Public :=
  if ok ∧ (gen → Accepted b t) then { p.stage sid gen .kept with key := if gen then keyOf sd t else p.key } else p.stage sid gen .ended
def setBatch (sid : ℕ) (x : ℕ × kit.Pub × (Slot → Digits) × BatchStage) : Public := { p with batch := update p.batch sid x }
def setTry (sid : ℕ) (a : Slot) (x : TryStage) : Public := { p with tries := update p.tries sid (update (p.tries sid) a x) }
end Public
/-- The check value `δ` cancels one of at most `Q.names` values. -/
def Cancels (Q : Caps) (τ : Finset F) (δ : F) : Prop := #τ ≤ Q.names ∧ ∃ x ∈ τ, x + δ = 0
/-- The pick on the returned `W`, for any way to call the oracles. -/
def pickOn {M : Type → Type 1} [Monad M] (ask : (z : Oracle) → M z.Answer) (key : Key) (msg : Bytes) (w : Digits) : M (Option Pick) := do
  let A ← ask (.expandA key.1)
  pick (ask <| .hash ·) A (← digest (ask <| .hash ·) ⟨key.1, A, key.2⟩ msg) w

/-! ## The core -/
/-- The key, and the true values of each session with the lifted nonces. -/
structure Secrets where (s : Pair) (keying : ℕ → Keying) (batch : ℕ → Batch) (y : ℕ → Slot → Vec 5 Fq × Vec 6 Fq)
variable (Q : Caps)
def answer : (x : Call) → Public × Secrets → Prog Oracle Oracle.Answer (x.Reply × Public × Secrets)
  | .oracle z, σ => (·, σ) <$> call z
  | .keying sid old, (p, u) => if p.Starts Q sid old then do
      let x ← sample (Keying.law (if old.isNone then authOf u.s <$> unif F else unif Auth))
      let sh := x.total u.s
      pure (some (sh.first old.isNone x.wide (old.elim 0 fun o => (u.keying o).M) + sh.seed), p.start sid old, { u with keying := update u.keying sid x })
    else pure (none, p, u)
  | .seed sid D sd τ, (p, u) => match p.keying sid with
    | some (gen, .started) => do
      let x := u.keying sid; let δ := (x.total u.s).seedCheck gen sd D
      if Cancels Q τ δ then
        let g ← call (Oracle.weights (label sid) sd)
        pure (some (δ, some ((x.total u.s).opened gen g (← call (Oracle.expandA sd.rho)),
          listing g (modq x.wide.1, fun l => x.wide.2 l))),
          p.stage sid gen (.seeded sd), u)
      else pure (some (δ, none), p.stage sid gen .ended, u)
    | _ => pure (none, p, u)
  | .opened sid X b t τ, (p, u) => match p.keying sid with
    | some (gen, .seeded sd) => do
      let δ := ((u.keying sid).total u.s).openedCheck gen (← call (Oracle.weights (label sid) sd)) (← call (Oracle.expandA sd.rho)) X b t
      pure (some δ, p.finish sid gen (Cancels Q τ δ) sd b t, u)
    | _ => pure (none, p, u)
  | .coin sid, (p, u) => if p.Tosses Q sid then (fun k => (some k, p.toss sid k, u)) <$> sample (unif kit.Pub) else pure (none, p, u)
  | .batch sid old k a pub, (p, u) => if p.Batches Q sid old k then do
      let x ← sample (Batch.law k); let A ← call (Oracle.expandA (p.key.getD default).1)
      let y (j : Slot) := (IdealSigner.Attempt.make kit.size (x.tries j).x 0 0 (a j) (x.tries j).e).y
      pure (some ((x.total row).first (u.keying old).M fun j => packed A (y j)),
        { p.setBatch sid (old, k, pub, .started) with count := p.count + (0, 1) },
        { u with batch := update u.batch sid x, y := update u.y sid y })
    else pure (none, p, u)
  | .loaded sid D dw τ, (p, u) => pure <| match p.batch sid with
    | some (old, k, pub, .started) => let δ := ((u.batch sid).total row).check D
      (some δ, p.setBatch sid (old, k, pub, if Cancels Q τ δ then .ready D.1 dw else .ended), u)
    | _ => (none, p, u)
  | .commit sid a msg, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready ..), .fresh => if p.signed.length < Q.attempts then
        (some (Field.W.of ((u.batch sid).tries a).mw), { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, u)
      else (none, p, u)
    | _, _ => (none, p, u)
  | .test sid a W, (p, u) => match p.batch sid, p.tries sid a with
    | some (_, _, pub, .ready d _), .opened msg => do
      match ← pickOn call (p.key.getD default) msg (unpack W + pub a) with
      | some c =>
        let x := ((u.batch sid).tries a).test row (u.batch sid).M.1
        pure (some (Field.v.of (∑ j, vCoef row c.c d j * x j)), p.setTry sid a (.tested W c.c), u)
      | none => pure (none, p.setTry sid a .done, u)
    | _, _ => pure (none, p, u)
  | .mask sid a v, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready d dw), .tested W c =>
      let x := (((u.batch sid).total row).2.2 a).1
      (some (Field.masked.of (x.masked (attemptClaims row d c (W - dw a) v))), p.setTry sid a (.masked c), u)
    | _, _ => (none, p, u)
  | .respond sid a σ known, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (old, _, _, .ready ..), .masked c =>
      let x := (((u.batch sid).total row).2.2 a).1
      (some (Field.z.of (embed ((u.y sid a).1 + scale c (modq (u.keying old).wide.1) + known) + x.cover σ)), p.setTry sid a .done, u)
    | _, _ => (none, p, u)
/-- The stock verifier accepts under the key, on a message that is not signed. -/
def wins (o : Bytes × Sig) (p : Public) : Prog Oracle Oracle.Answer Bool := p.key.elim (pure false) fun key => do
  let ok ← accepts (call <| Oracle.hash ·) 55 ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩ o.1 o.2
  pure (decide (ok ∧ o.1 ∉ p.signed))
instance : Inhabited Keying := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Inhabited Batch := ⟨⟨0, 0, fun _ => ⟨0, 0, 0, 0, 0, 0⟩⟩⟩
def game : Game Unit Call.Reply (Bytes × Sig) :=
  Game.on Oracle.law ((fun s => ((), .init, ⟨s, default, default, 0⟩)) <$> sample Stock.key) (answer Q) fun o σ => wins o σ.1
abbrev Adversary := Unit → Prog Call Call.Reply (Bytes × Sig)
end Block.Core
