import Refine.GyreHelped.Statement.Signer
/-! # The coordinator

The model's coordinator is the adversary, so the honest one bears on completeness alone: it adds the messages and its own share,
reads each seed from its lock, removes `G`, and assembles `Gyre.Online.signature`. Its calls may come in any order. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) {P : Setting}

/-- One attempt at the coordinator: the attempt with its own share, `μ`, the digest so far, and the claims made. -/
structure Session (P : Setting) where
  (a : Attempt P) (mu chain : Bytes) (e : Option (Fin 308 → Fq)) (psi : Option (Vec 5 Fq × Vec 6 Fq))
structure IsSession (x : finish.Session) (y : Session P) : Prop where
  share : IsShare ⟨x.label, x.group, x.lane, x.signers, x.d_low, x.share⟩ y.a
  mu : bytes x.mu.val = y.mu
  chain : bytes x.chain.val = y.chain
  first : match y.e with
    | none => x.e.val = [] ∧ y.psi = none ∧ bytes x.c_tilde.val = List.replicate 64 0
    | some e => Fixed y.mu y.a.d e x.e.val x.w1.val x.c_tilde.val x.c_hat.val
  second : match y.psi with
    | none => x.psi.val = []
    | some v => Holds x.psi.val (ofFn v.1) ∧ Holds x.psi2.val (ofFn v.2)

/-- The attempt in a lane of a hand-off, on a formatted message, with the request of round 1. -/
def Handed.open (h : Handed P) (place lane : ℕ) (msg : Bytes) : Except Abort (Session P × Bytes) :=
  if ok : place < h.request.groups.length ∧ lane < P.k then
    if (h.lane ⟨_, ok.1⟩ ⟨_, ok.2⟩).1 then .error .Rule else
    let n : Name := (h.label, .ofNat _ h.request.groups[place].val, .ofNat _ lane)
    .ok (⟨⟨n, h.request.S P, (h.lane ⟨_, ok.1⟩ ⟨_, ok.2⟩).d, h.share ⟨_, ok.1⟩ ⟨_, ok.2⟩⟩, P.mu msg, firstLink O n msg, none, none⟩,
      request1 (n, msg))
  else .error .Rule
/-- The sum of `T` messages of `n` values each. -/
def Setting.sum (P : Setting) (n : ℕ) (replies : List Bytes) : Except Abort (ℕ → Fq) :=
  match replies.mapM (read fun v : Fin n → Fq => wire (ofFn v)) with
  | some l => if l.length = P.T then .ok fun c => (l.map fun v => (ofFn v).getD c 0).sum else .error .Malformed
  | none => .error .Malformed
variable (s : Session P)
/-- `Ē` from the messages of round 1. -/
def Session.sumOne (replies : List Bytes) : Except Abort (Fin 308 → Fq) := do
  let v ← P.sum 308 replies
  pure ((fun i : Fin 308 => v i) + s.a.share.2.2.1)
/-- The claim of `Ē*`, with the request of round 2. -/
def Session.claimOne (e : Fin 308 → Fq) : Bytes × Session P :=
  (request2 (s.a.id, e), { s with chain := nextLink O s.chain (ofFn e), e := some e })
/-- The challenge of a claim. -/
def Session.c (e : Fin 308 → Fq) : Fin 256 → ℤ := Wrapped.chal H s.mu (Layer.highOfPacked s.a.d e)
/-- `ψ` and `ψ'` from the messages of round 2. -/
def Session.sumTwo (replies : List Bytes) : Except Abort (Vec 5 Fq × Vec 6 Fq) :=
  match s.e with
  | none => .error .Step
  | some e => do
    let v ← P.sum 2816 replies
    pure ((fun i : Fin (5 * 256) => v i) + s.a.share.1,
      (fun i : Fin (6 * 256) => v (1280 + i)) + s.a.share.2.1 - 16 • scale (s.c e) P.t)
/-- The claim of `ψ*` and `ψ'*`, with the request of round 3 and the verdict of the test. -/
def Session.claimTwo (v : Vec 5 Fq × Vec 6 Fq) : Except Abort (Bytes × Bool) × Session P :=
  match s.e with
  | none => (.error .Step, s)
  | some e => (.ok (request3 (s.a.id, v), decide (Passes s.a.d P.t (s.c e) (Layer.highOfPacked s.a.d e, v))),
      { s with chain := nextLink O s.chain (ofFn v.1 ++ ofFn v.2), psi := some v })
def Session.roundTwo (replies : List Bytes) : Except Abort Bytes × Session P :=
  match s.sumOne replies with
  | .ok e => (.ok (s.claimOne O e).1, (s.claimOne O e).2)
  | .error x => (.error x, s)
def Session.roundThree (replies : List Bytes) : Except Abort Bytes × Session P :=
  match s.sumTwo replies with
  | .ok v => ((s.claimTwo O v).1 >>= fun x => if x.2 then .ok x.1 else .error .Failed, (s.claimTwo O v).2)
  | .error x => (.error x, s)
/-- The sum of the masked shares of the mask, and the sums of the locks. -/
def Session.locks (replies : List Bytes) : Except Abort (Third P.N) :=
  if s.psi = none then .error .Step else do
    let v ← P.sum (640 + 11 * P.T) replies
    pure (Third.of s.a.S v + s.a.share.2.2.2)
/-- The two values of the mask in each element, read after adding `292` to both. -/
def unpackMask (v : Fin 640 → Fq) : Vec 5 Fq := fun i =>
  let u := (v ⟨i / 2, by omega⟩ + (292 + 1024 * 292)).val
  ((if i.val % 2 = 0 then u % 1024 else u / 1024 : ℕ) : Fq) - 292
/-- The mask, once `G` at the value of each lock is removed. -/
def Session.unlock (replies : List Bytes) : Except Abort (Vec 5 Fq) := do
  let x ← s.locks replies
  pure (unpackMask (x.1 - ∑ i ∈ s.a.S.toFinset, unlocking O s.chain i (x.2 i)))
/-- A flat vector as rows. -/
def rows {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n := .ofFn fun i => .ofFn (Fips204.Ntt.elt v i)
/-- The signature of the opened values, as FIPS 204 encodes it, if `z` is in range, the hints reach `w₁` and at most 55 are set. -/
def Setting.signature (P : Setting) (ct : Bytes) (v : Gyre.Online.View) (m : Vec 5 Fq) : Except Abort Bytes :=
  let c := sampleInBall (H ct)
  let σ := Gyre.Online.signature P.a.2 P.t ct c v (centred m)
  let r := P.a.2.app σ.z - scale c (scaleUp (high P.t))
  if size (centred σ.z) < 524288 - 196 ∧ (∀ k, useHint (σ.h k) (r k) = v.1 k) ∧ weight σ.h ≤ 55
  then .ok (Fips204.sigEncode Fips204.ml65 ct (rows (centred σ.z)) (rows σ.h)) else .error .Signature
def Session.finish (replies : List Bytes) : Except Abort Bytes := do
  let m ← s.unlock O replies
  let w1 := Layer.highOfPacked s.a.d (s.e.getD 0)
  P.signature (take 48 (H (s.mu ++ w1Encode w1))) (w1, s.psi.getD 0) m

/-- **The signature from opened values**, on the key's matrix, a challenge `x` and any `t₁`, `c~`, `z` and `w₁`. The call reads `t₁`
modulo 1024 and sets the hint where `A z - x 2^13 t₁` has other high bits than `w₁`. It gives the encoding exactly if the lengths
are right, `z` is in range, the hints reach `w₁` and at most 55 are set. -/
def Assembles : Prop := ∀ (P : Setting) p (t1 : Slice (Array U32 256#usize)) (ct : Slice U8) (c : Array U32 256#usize)
    (z : Slice I32) (w1 : Slice U32) (x : Fin 256 → ℤ), IsPublic p P → Holds c.val (ofFn fun k => (x k : Fq)) →
  let z' : Vec 5 ℤ := fun i => z.val[i.val]!.val
  let r := P.a.2.app (modq z') - scale x (scaleUp fun i => .ofNat 1024 (t1.val[i.val / 256]!).val[i.val % 256]!.val)
  let h : Vec 6 Bool := fun k => (highBits r k).val ≠ w1.val[k.val]!.val
  public_test.signature p.stock.a t1 ct c z w1 ⦃ s => s.map (fun b => bytes b.val) =
    if 6 ≤ t1.val.length ∧ z.val.length = 1280 ∧ w1.val.length = 1536 ∧ 48 ≤ ct.val.length ∧ size z' < 524288 - 196 ∧
      (∀ k, (useHint (h k) (r k)).val = w1.val[k.val]!.val) ∧ weight h ≤ 55
    then some (Fips204.sigEncode Fips204.ml65 ((bytes ct.val).take 48) (rows z') (rows h)) else none ⦄
/-- **The coordinator.** Each call takes the step above, on any bytes from the signers. The two calls that claim take values
below `q` from their caller, and refuse other lengths. -/
def Leads : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p, Plays X O → IsPublic p P →
  (∀ x (h : Handed P) place lane (msg : Slice U8), IsHanded x h → Small msg.val → finish.Session.open p x place lane msg ⦃ r =>
    Gives (fun a b => IsSession a.1 b.1 ∧ Sent a.2 b.2) r (h.open O place.val lane.val (bytes msg.val)) ⦄) ∧
  ∀ x (s : Session P), IsSession x s →
    finish.Session.impl.chain x = ok x.chain ∧ finish.Session.impl.c_tilde x = ok x.c_tilde ∧
    (∀ (v : Slice U32) e, Holds v.val (ofFn e) → x.claim_one v ⦃ r x' =>
      Gives Sent r (.ok (s.claimOne O e).1) ∧ IsSession x' (s.claimOne O e).2 ⦄) ∧
    (∀ v : Slice U32, v.val.length ≠ 308 → x.claim_one v = ok (.Err .Malformed, x)) ∧
    (∀ (u v : Slice U32) w, Holds u.val (ofFn w.1) → Holds v.val (ofFn w.2) → x.claim_two p u v ⦃ r x' =>
      Gives (fun a b => Sent a.1 b.1 ∧ a.2 = b.2) r (s.claimTwo O w).1 ∧ IsSession x' (s.claimTwo O w).2 ⦄) ∧
    (∀ u v : Slice U32, u.val.length ≠ 1280 ∨ v.val.length ≠ 1536 → x.claim_two p u v = ok (.Err .Step, x)) ∧
    ∀ replies : Slice (alloc.vec.Vec U8), (∀ v ∈ replies.val, Small v.val) →
      let l := owned replies.val
      x.sum_one replies ⦃ r => Gives (fun v e => Holds v.val (ofFn e)) r (s.sumOne l) ⦄ ∧
      x.sum_two p replies ⦃ r => Gives (fun v w => Holds v.1.val (ofFn w.1) ∧ Holds v.2.val (ofFn w.2)) r (s.sumTwo l) ⦄ ∧
      x.round_two replies ⦃ r x' => Gives Sent r (s.roundTwo O l).1 ∧ IsSession x' (s.roundTwo O l).2 ⦄ ∧
      x.round_three p replies ⦃ r x' => Gives Sent r (s.roundThree O l).1 ∧ IsSession x' (s.roundThree O l).2 ⦄ ∧
      x.locks replies ⦃ r => Gives (fun v w => Holds v.1.val (ofFn w.1) ∧ HoldsF v.2.val (s.a.S.map w.2)) r (s.locks l) ⦄ ∧
      x.unlock replies ⦃ r => Gives (fun v m => Holds v.val (ofFn m)) r (s.unlock O l) ⦄ ∧
      x.finish p replies ⦃ r => Gives Sent r (s.finish O l) ⦄
end Refine.GyreHelped
