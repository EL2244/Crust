import Refine.GyreHelped.Statement.Coordinator
/-! # Honest runs

What the steps give when all parties follow them: a hand-off leaves additive shares of the values that `Layer.parties` hands
off, the three rounds end as the model's attempt ends, and each signature of the coordinator verifies. The steps are those that
the calls take (`Sends`, `Collects`, `Signs`, `Leads`). -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The value at `x` of the polynomial with the coefficients `c` in a module. -/
def evalAt {M : Type} [AddCommGroup M] [Module Fq M] {n : ℕ} (c : Fin n → M) (x : Fq) : M := ∑ i : Fin n, x ^ i.val • c i
/-- The values that the model's hand-off shares for an attempt with `ξ`, `x`, `E` and `m`, under the keys `K`. -/
def total {N : ℕ} (K : Fin N → Fin 284 → F11) (xi : Vec 5 Fq) (x e : Vec 6 Fq) (m : Vec 5 Fq) : Share N :=
  (xi, x, Layer.packE e, packMask m, fun i => Layer.dot lock (K i) (pack (Layer.packE e, xi, x)))

/-- **The key columns.** The call gives, slot by slot, the packed values of `(0, 8 s₁, 16 A s₁)`. A key `K` times these is the
model's `σ` in the form that a holder keeps, and every key share of the model has that form. -/
def Columns : Prop := ∀ (P : Setting) (s : Pair),
  let col : Fin 256 → F11 := fun a => pack (0, 8 • modq s.1, 16 • P.a.2.app (modq s.1)) ⟨28 + a, by omega⟩
  (∀ p (v : Slice U32), IsPublic p P → Holds v.val (ofFn (modq s.1)) → key.sigma p v ⦃ r => HoldsF r.val (ofFn col) ⦄) ∧
  (∀ (K : Fin 284 → F11) (k : Fin 256), ∑ a : Fin 256, Fips204.Ntt.root a ^ (k : ℕ) • (K ⟨28 + a, by omega⟩ * col a) =
    Layer.sigma lock P.a.2 s K k) ∧
  ∀ (y : HolderKey P) (x : Layer.KeyShare lock P.N), ∃ σ, HolderKey.share { y with s1 := x.1, sigma := σ } = x

/-- A hand-off: the request, the batch's `rid`, the parties, the keys `Kᵢ` with the coefficients of their levels, and for each
group the coefficients of `(ξ, x, E)` and of `m` and the public part of each lane. -/
structure Batch (P : Setting) where
  (r : Request) (rid : Bytes) (sender : Fin P.m → Sender P) (signer : Fin P.N → Signer P) (K : Fin P.N → Fin 284 → F11)
  (cK : Fin P.N → Fin (P.h + P.level) → Fin 284 → F11) (c : Fq → Fin (P.h + P.k) → Vec 5 Fq × Vec 6 Fq × Vec 6 Fq)
  (cm : Fq → Fin (2 * (P.h + P.k - 1) + 1) → Vec 5 Fq) (lane : Fq → Fin P.k → Bool × Vec 6 Fq)
section Batch
variable {P : Setting} (B : Batch P)
/-- The values of group `n` at the point `x`. -/
def Batch.group (n x : Fq) : Ready P.k :=
  ⟨(evalAt (B.c n) x).1, (evalAt (B.c n) x).2.1, (evalAt (B.c n) x).2.2, evalAt (B.cm n) x, B.lane n⟩
/-- The public part of the named groups. -/
def Batch.shown : Bytes := B.r.groups.flatMap fun n => (B.group n 0).shown
/-- Each sender holds its points of polynomials: of degree at most `d = h + k - 1` for `ξ`, `x` and `E`, at most `2d` for `m`, and
below `h + level` for each `Kᵢ`, with the value `Kᵢ` at the lanes. Pair keys agree, and each signer's nonce is live. -/
structure Batch.Honest : Prop where
  fits : B.r.Fits
  rules : B.r.Rules P
  rid : B.rid.length = 64
  levels : ∀ i s, evalAt (B.cK i) (P.points.lane s) = B.K i
  senders : ∀ a ∈ B.r.A P, (B.sender a).key.me = a ∧ (B.sender a).rid = B.rid ∧
    (∀ i, (B.sender a).key.K i = evalAt (B.cK i) (P.points.helper a)) ∧
    (∀ n ∈ B.r.groups, (B.sender a).groups[n.val]? = some (B.group n (P.points.helper a), false)) ∧
    ∀ j ∈ B.r.S P, (B.sender a).key.holder j = (B.signer j).key.helper a
  signers : ∀ j ∈ B.r.S P, (B.signer j).key.me = j ∧ B.r.nonces.getD ((B.r.S P).idxOf j) [] ∈ (B.signer j).nonces
  kid : ∀ a ∈ B.r.A P, (B.sender a).kid = P.kid
/-- The senders reply, the coordinator keeps `h`, and each signer `j` takes the attempts `got j`. -/
def Batch.Ran (O : Oracles) (replies : List Bytes) (h : Handed P) (got : Fin P.N → List (Attempt P)) : Prop :=
  (B.r.A P).mapM (fun a => ((B.sender a).handOff O B.r.bytes).1) = .ok replies ∧
    collect O P B.rid B.shown B.r.bytes replies = .ok h ∧ h.request = B.r ∧
    ∀ j ∈ B.r.S P, (accept O (B.signer j).key (B.signer j).nonces (h.takes.getD ((B.r.S P).idxOf j) [])).1 = .ok (got j)
end Batch

/-- **A hand-off shares the lanes' values.** In an honest hand-off the coordinator and all signers accept, a lane is void as the
circuit left it, and for each lane that is not void their shares add up to the values of the lane. -/
def HandsOff : Prop := ∀ (O : Oracles) (P : Setting) (B : Batch P), B.Honest → ∃ replies h got, B.Ran O replies h got ∧ ∀ p s,
  let g := B.group h.request.groups[p] (P.points.lane s)
  (h.lane p s).1 = (g.lane s).1 ∧ ((h.lane p s).1 = false → ∃ a : Fin P.N → Attempt P,
    (∀ j ∈ B.r.S P, a j ∈ got j ∧ (a j).id = (h.label, .ofNat _ h.request.groups[p].val, .ofNat _ s.val) ∧ (a j).S = B.r.S P ∧
      (a j).d = (h.lane p s).d ∧ ∀ k, ((a j).d k).val = ((g.lane s).2 k).val % 1024) ∧
    Share.flat (B.r.S P) (h.share p s + ∑ j ∈ (B.r.S P).toFinset, (a j).share) = Share.flat (B.r.S P) (total B.K g.xi g.x g.e g.m))

/-- **It is the model's hand-off, value by value.** For value `c` of a group, let `v a` be the point of helper `a`, and `ρ a j` the
stream of helper `a` and the `j`-th signer. Each sender sends `Handoff.message v ρ`, the coordinator keeps `Handoff.coordShare` of
these messages, and the `j`-th signer takes `Handoff.signerShare ρ j` for each lane that is not void. -/
def IsHandoff : Prop := ∀ (O : Oracles) (P : Setting) (B : Batch P) replies h got, B.Honest → B.Ran O replies h got →
  ∀ (p : Fin h.request.groups.length) c, c < P.width →
  let S := B.r.S P
  let n := h.request.groups[p]
  let v (a : Fin P.m) : Fq := (((B.group n (P.points.helper a)).outputs (B.sender a).key.K).flat S).getD c 0
  let ρ (a : Fin P.m) (j : Fin S.length) : Fq := masks O ((B.signer S[j]).key.helper a) a S[j] h.label n c
  (∀ a ∈ B.r.A P, ∃ values macs, ((B.sender a).handOff O B.r.bytes).1 = .ok (wire values ++ macs) ∧
    values.length = B.r.groups.length * P.width ∧ values.getD (p * P.width + c) 0 = Handoff.message v ρ a) ∧
  ∀ s, ((h.share p s).flat S).getD c 0 = Handoff.coordShare P.points (B.r.H' P) (Handoff.message v ρ) s ∧
    ((h.lane p s).1 = false → ∀ j : Fin S.length, ∃ x ∈ got S[j], x.id = (h.label, .ofNat _ n.val, .ofNat _ s.val) ∧
      (x.share.flat S).getD c 0 = Handoff.signerShare P.points (B.r.H' P) ρ j s)

/-- One round at all signers, in the order of `S`: their replies and their new states. -/
def allOf {P : Setting} (S : List (Fin P.N)) (f : Signer P → Except Abort Bytes × Signer P) (s : Fin P.N → Signer P) :
    Except Abort (List Bytes) × (Fin P.N → Signer P) := (S.mapM fun j => (f (s j)).1, fun j => (f (s j)).2)
/-- The three rounds between a session with its first request and the signers. -/
def run (O : Oracles) {P : Setting} (x : Session P) (msg : Bytes) (s : Fin P.N → Signer P) : Except Abort Bytes := do
  let one := allOf x.a.S (·.round1 O msg (request1 (x.a.id, msg))) s
  let x2 := x.roundTwo O (← one.1)
  let two := allOf x.a.S (·.round2 O (← x2.1)) one.2
  let x3 := x2.2.roundThree O (← two.1)
  let three := allOf x.a.S (·.round3 O (← x3.1)) two.2
  x3.2.finish O (← three.1)

/-- **An honest run ends as the model's attempt.** Let the holders keep the model's shares of the key, let pair keys agree, and
let the signers and the coordinator hold shares of the values of an attempt with `ξ`, `u`, the masks `e` and the opened `D`. If the
test passes on the attempt's view, the run gives the attempt's signature. If not, it ends with `Failed`. -/
def Completes : Prop := ∀ (O : Oracles) (P : Setting) (s e : Pair) (K : Fin P.N → Fin 284 → F11)
    (c1 : Fin (P.T - 1) → Vec 5 Fq) (cσ : Fin P.N → Fin (P.T - 1) → Fin 256 → F11) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16))
    (D : Vec 6 Fq) (msg : Bytes) (x : Session P) (signer : Fin P.N → Signer P) (a : Fin P.N → Attempt P),
  let A := P.a.2
  let y := scaled A xi (image A e) u
  let w1 := rounded D y u
  let ct := take 48 (H (P.mu msg ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let v : Gyre.Online.View := (w1, xi + 8 • scale c (modq s.1), y - 16 • scale c (modq s.2))
  let σ := Gyre.Online.signature A P.t ct c v e.1
  P.t = image A s → size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ i, -292 ≤ e.1 i ∧ e.1 i ≤ 283) → (∀ k, -8 ≤ e.2 k ∧ e.2 k ≤ 9) →
  Small (request1 (x.a.id, msg)) → x.a.Formed → (∀ k, (x.a.d k).val = (D k).val % 1024) →
  x.mu = P.mu msg → x.chain = firstLink O x.a.id msg → x.e = none → x.psi = none →
  (∀ j ∈ x.a.S, (signer j).key.me = j ∧ (signer j).key.K = K j ∧
    (signer j).key.share = (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock A s (K i)) (cσ i) j) ∧
    (∀ i ∈ x.a.S, (signer j).key.holder i = (signer i).key.holder j ∨ i = j) ∧
    (signer j).held[(signer j).place x.a.id]? = some (a j, .held) ∧ (a j).S = x.a.S ∧ (a j).d = x.a.d) →
  Share.flat x.a.S (x.a.share + ∑ j ∈ x.a.S.toFinset, (a j).share) = Share.flat x.a.S (total K xi y (digits D w1) (modq e.1)) →
  run O x msg signer = if Passes D P.t c v then .ok (Fips204.sigEncode Fips204.ml65 ct (rows (centred σ.z)) (rows σ.h))
    else .error .Failed

/-- The translated call `f` at the signers `S` in turn: the first refusal or all replies, and the new states. -/
def allOfCode {N : ℕ} (f : sign.Signer → Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer)) :
    List (Fin N) → (Fin N → sign.Signer) → Result (core.result.Result (List (alloc.vec.Vec U8)) Abort × (Fin N → sign.Signer))
  | [], x => ok (.Ok [], x)
  | j :: S, x => do
    let (r, y) ← f (x j)
    match r with
    | .Err e => ok (.Err e, x)
    | .Ok v => do
      let (r', x') ← allOfCode f S (Function.update x j y)
      match r' with
      | .Err e => ok (.Err e, x')
      | .Ok l => ok (.Ok (v :: l), x')
/-- The next step on a reply, or the refusal. -/
def orStop {α β : Type} : core.result.Result α Abort → (α → Result (core.result.Result β Abort)) → Result (core.result.Result β Abort)
  | .Ok a, k => k a
  | .Err e, _ => ok (.Err e)
/-- A list as a slice. -/
def sliceOf {α : Type} (l : List α) : Result (Slice α) := if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic
/-- The three rounds as one program of translated calls, from the first request on. -/
def runCode [Ext] {N : ℕ} (p : key.Public) (x : finish.Session) (S : List (Fin N)) (msg first : Slice U8) (f : Fin N → sign.Signer) :
    Result (core.result.Result (alloc.vec.Vec U8) Abort) := do
  let (one, f) ← allOfCode (·.round1 p msg first) S f
  orStop one fun one => do
  let one ← sliceOf one
  let (second, x) ← x.round_two one
  orStop second fun second => do
  let (two, f) ← allOfCode (·.round2 p second.deref) S f
  orStop two fun two => do
  let two ← sliceOf two
  let (third, x) ← x.round_three p two
  orStop third fun third => do
  let (three, _) ← allOfCode (·.round3 p third.deref) S f
  orStop three fun three => do
  let three ← sliceOf three
  x.finish p three
/-- **The translated calls in sequence give what `run` gives**, in any states. -/
def RunsOnCode : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p x (s : Session P) f (g : Fin P.N → Signer P) (msg first : Slice U8),
  Plays X O → IsPublic p P → IsSession x s → (∀ j ∈ s.a.S, IsSigner O (f j) (g j)) → Small first.val →
  bytes first.val = request1 (s.a.id, bytes msg.val) →
  runCode p x s.a.S msg first f ⦃ r => Gives Sent r (run O s (bytes msg.val) g) ⦄

/-- **Each signature of the coordinator verifies**, whatever the signers sent: the model's verifier accepts it, and so does the
translated stock verifier where SampleInBall ends within its bound. -/
def Verifies : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p x (s : Session P) (msg : Slice U8) replies sig,
  Plays X O → IsPublic p P → IsSession x s → s.mu = P.mu (bytes msg.val) → (∀ v ∈ replies.val, Small v.val) →
  finish.Session.finish x p replies = ok (.Ok sig) →
  ∃ σ : Sig, bytes sig.val = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 P.pk (bytes msg.val) σ = pure True ∧
    ((Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome →
      mldsa.verify.verify_internal .MlDsa65 p.pk.deref msg sig.deref = ok true)
end Refine.GyreHelped
