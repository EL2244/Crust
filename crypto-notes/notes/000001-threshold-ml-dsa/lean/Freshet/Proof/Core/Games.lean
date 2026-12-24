import Freshet.Statement.Core
import Freshet.Proof.Tools.UntilBad
import ShortLived.Proof.Defer
/-! # Games between the core game and the reduction's game

The reduction's game is `ShortLived.game S (embed o₀ 𝒜)`: the adversary against the reductions' host, itself run by the
signer of `ShortLived`. The games here keep one state for both, `W`, and differ in when the signer's private values are
drawn: the answer of `H` at the input of a slot's digest and at its point (`hD` and `v`), and the answer at the first 48
bytes of `v`, from which the slot's challenge comes (`u`).

* Game B (`host` with `vNow` and `uNow` set and `uKeep` not) draws `hD` and `v` as private values when the slot is shown, reads `u` from `H` then, and reads
  it again when the slot is bound. This is the reduction's
  game with the ledger left out and with `H`'s answers at the slot's own points drawn privately.
* Game C (`host` with `vNow` alone set) reads `u` from `H` only when the slot is bound.
* Game D (`host` with none of the three flags set) also draws `v` only when the slot is bound.

The core game is close to game D: where the core signer reads `H` at the salted point `μ ‖ w₁`, game D draws `v` and
writes it there. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived Classical Finset Function

/-- A shown slot: its nonce and the nonce's rotation, the points of `H` that only the signer reads (the input of its digest
and its point), its digest `μ_D` and `H`'s answer `hD` at that input, `H`'s answer `v` at its point once drawn, the answer
`u` at the first 48 bytes of `v` once read, its binding with the salted point, and whether it has answered. -/
structure WSlot where
  (y : Pair) (g : ZMod 512) (inp pt : Bytes) (muD : Bytes) (hD : Out) (v : Option Out) (u : Option Out)
  (bound : Option (Bytes × Salt)) (salted : Option Bytes) (answered : Bool)
/-- The state: the share, the key vector and the share's rotation, the reductions' table of written values and their own
answers at hidden points, and the slots. -/
structure W where
  (s : Pair) (t : Option (Vec 6 Fq)) (r : ZMod 512) (table own : Bytes → Option Out) (slots : ℕ → Option WSlot)

namespace W
/-- A point that only the signer reads: the input of a shown slot's digest or its point. -/
def Hides (st : W) (x : Bytes) : Prop := ∃ k e, st.slots k = some e ∧ (x = e.inp ∨ x = e.pt)
/-- The signer's private answer at such a point. -/
def priv (st : W) (x : Bytes) : Option Out :=
  if h : ∃ k e, st.slots k = some e ∧ x = e.inp then some (Classical.choose (Classical.choose_spec h)).hD
  else if h' : ∃ k e, st.slots k = some e ∧ x = e.pt then (Classical.choose (Classical.choose_spec h')).v else none
/-- The signer's sessions: digest, challenge (0 until read), nonce and rotation. -/
def sessions (st : W) : ℕ → Option ShortLived.Session := fun k =>
  (st.slots k).map fun e => ⟨e.muD, (e.u.map sampleInBall).getD 0, e.y.1, e.g⟩
end W

variable {S : Signer}
/-- `H` as the adversary sees it: a written value, the reductions' own answer at a hidden point, or `H`. -/
def look (st : W) (x : Bytes) : Prg (Out × W) :=
  match st.table x with
  | some v => pure (v, st)
  | none => if st.Hides x then
      match st.own x with
      | some v => pure (v, st)
      | none => do
        let v ← sample (unif Out)
        pure (v, { st with own := update st.own x (some v) })
    else (·, st) <$> call x
/-- `H` as the signer sees it: its private answers first. -/
def lookPriv (st : W) (x : Bytes) : Prg Out := (st.priv x).elim (call x) pure
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived Classical Finset Function
variable (S : Signer)

/-- The value of slot `k` in a bank of values drawn ahead. -/
def bankAt (bank : Fin S.cap → Out) (k : ℕ) : Out := if h : k < S.cap then bank ⟨k, h⟩ else 0
/-- A fresh value for slot `k`: drawn now, or read from a bank drawn ahead. -/
def fresh (src : Option (Fin S.cap → Out)) (k : ℕ) : Prg Out := match src with
  | none => sample (unif Out)
  | some bank => pure (bankAt S bank k)

/-- The binding up to the slot's value: the salt, and `H` as the adversary sees it at the key and at the input of the
salted message's digest. -/
def bindPre (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (st : W) : Prg ((Salt × Out) × W) := do
  let salt ← sample (unif Salt)
  let (h0, st1) ← look st (PK.of a t).encode
  let (hX, st2) ← look st1 (take 64 h0 ++ formatted salt msg)
  pure ((salt, hX), st2)
/-- The binding from the slot's value on: `u` read if the flag `late` says so, and `v` written at the salted point. -/
def bindPost (late : Bool) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (e : WSlot) (c : (Salt × Out) × W) (v : Out) :
    Prg (Option Salt × W) := do
  let u ← if late then some <$> call (take 48 v) else pure e.u
  let pt := take 64 c.1.2 ++ w1Encode w1
  let e' := { e with v := some v, bound := some (msg, c.1.1), salted := some pt, u := u }
  pure (some c.1.1, { c.2 with table := update c.2.table pt (some v), slots := update c.2.slots k (some e') })

/-- The steps that all the games share: calls of `H`, the key, the binding and the answer. The binding draws the slot's
value `v` if it is not drawn yet, writes it at the salted point, and reads `u` from `H` if the flag `late` says so. -/
def common (a : Rho × Mat) (src : Option (Fin S.cap → Out)) (late : Bool) :
    (x : Move S.X S.Off) → W → Prg (x.Reply × W)
  | .hash x, st => look st x
  | .key r o, st => pure (match st.t with
    | none => (some (image a.2 (rotP r st.s) + o), { st with t := some (image a.2 (rotP r st.s) + o), r := r })
    | some _ => (none, st))
  | .show _ _, st => pure (none, st)
  | .bind k msg w1, st => match st.t, st.slots k with
    | some t, some e => match e.bound with
      | none => bindPre a t msg st >>= fun c =>
          (match e.v with | some v => pure v | none => fresh S src k) >>= fun v => bindPost late k msg w1 e c v
      | some _ => pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.slots k with
    | some e => if e.bound.isSome ∧ ∀ i ≤ k, (st.slots i).isSome then
        (some (rot e.g e.y.1 + scale ((e.u.map sampleInBall).getD 0) (rot st.r st.s.1)),
          { st with slots := update st.slots k (some { e with answered := true }) })
      else (none, st)
    | none => (none, st))

/-- The showing up to the slot's value: the dummy message's bytes, the nonce, `H` at the key, and the private answer at the
input of the slot's digest. -/
def showPre (a : Rho × Mat) (t : Vec 6 Fq) : Prg ((Fin 64 → Fin 256) × Pair × Out × Out) := do
  let d ← sample (unif (Fin 64 → Fin 256))
  let y ← sample S.nonce
  let h0 ← call (PK.of a t).encode
  let hD ← sample (unif Out)
  pure (d, y, h0, hD)
/-- The showing from the slot's value on. -/
def showPost (a : Rho × Mat) (o₀ : S.Off) (uNow uKeep : Bool) (k : ℕ) (g : ZMod 512) (st : W)
    (c : (Fin 64 → Fin 256) × Pair × Out × Out) (v : Option Out) : Prg (Option S.X × W) := do
  let u ← match uNow, v with
    | true, some v => (fun u => if uKeep then some u else none) <$> call (take 48 v)
    | _, _ => pure none
  let x := S.form (image a.2 (rotP g c.2.1))
  let inp := take 64 c.2.2.1 ++ ([1] ++ List.ofFn c.1)
  let pt := take 64 c.2.2.2 ++ w1Encode (S.point o₀ x)
  let e : WSlot := ⟨c.2.1, g, inp, pt, take 64 c.2.2.2, c.2.2.2, v, u, none, none, false⟩
  pure (some x, { st with slots := update st.slots k (some e) })
/-- The showing of a slot, with `v` drawn now or later, and `H` read at the first 48 bytes of `v` now (`uNow`), its
answer kept or not (`uKeep`). -/
def showing (a : Rho × Mat) (o₀ : S.Off) (src : Option (Fin S.cap → Out)) (vNow uNow uKeep : Bool) (k : ℕ)
    (g : ZMod 512) (st : W) : Prg (Option S.X × W) := match st.t, st.slots k with
  | some t, none => if k < S.cap then
      showPre S a t >>= fun c =>
        (if vNow then some <$> fresh S src k else pure none) >>= fun v => showPost S a o₀ uNow uKeep k g st c v
    else pure (none, st)
  | _, _ => pure (none, st)

/-- The host: `vNow` says when `v` is drawn, `uNow` and `uKeep` whether `H` is read at the first 48 bytes of `v` at the
showing and its answer kept, and `src` whether fresh values are drawn or read from a bank. A slot whose answer was not
kept reads it again at its binding. The games use `src = none`. -/
def host (a : Rho × Mat) (o₀ : S.Off) (vNow uNow uKeep : Bool) (src : Option (Fin S.cap → Out)) :
    (x : Move S.X S.Off) → W → Prg (x.Reply × W)
  | .show k g, st => showing S a o₀ src vNow uNow uKeep k g st
  | x, st => common S a src (!(uNow && uKeep)) x st

/-- The start: the share, no key, no slots. -/
def W.start (s : Pair) : W := ⟨s, none, 0, fun _ => none, fun _ => none, fun _ => none⟩

/-- No reused binding: no slot was bound to the output's message with its salt. -/
def consentW (st : W) (out : Bytes × Salt × Sig) : Prop :=
  ∀ k e, st.slots k = some e → ∀ b ∈ e.bound, ¬ (b.1 = out.1 ∧ b.2 = out.2.1)
/-- The end: the stock verifier tests the output with `H` as the adversary sees it, and no binding is reused. -/
def fin (a : Rho × Mat) (out : Bytes × Salt × Sig) (st : W) : Prg Prop := match st.t with
  | none => pure False
  | some t => (fun r => r.1 ∧ consentW st out) <$>
      (accepts call 55 (PK.of a t) (formatted out.2.1 out.1) out.2.2).serve (fun x s => look s x) st

/-- The game on the state `W`. -/
def game (o₀ : S.Off) (vNow uNow uKeep : Bool) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (host S a o₀ vNow uNow uKeep none) (W.start s)
  fin a r.1 r.2
end Freshet.Core.Games
