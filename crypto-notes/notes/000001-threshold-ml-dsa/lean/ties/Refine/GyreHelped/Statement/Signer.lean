import Refine.GyreHelped.Statement.HandOff
/-! # The signer

`send1`, `send2` and `send3` are the messages of an honest signer in `Layer.parties`, as functions of its pad, its seed and the
value of `G` (`Statement.Game` plays that game with the translated calls). The crate draws the pad from pair keys, and the seed from
a private key. That no name is held twice is `Once` (`Statement.Once`), with the caller's duties on the count. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## The three messages -/
section Messages
variable {N : ℕ} (S : Finset (Fin N)) (j : Fin N) (sh : Share N) (key : Layer.KeyShare lock N)
/-- Round 1: the share of `Ē`. -/
def send1 (p : Fin 308 → Fq) : Fin 308 → Fq := sh.2.2.1 + p
/-- Round 2: the shares of `ψ(c)` and of `ψ'(c) + 16 c t`. -/
def send2 (A : Mat) (c : Fin 256 → ℤ) (p : Vec 5 Fq × Vec 6 Fq) : Vec 5 Fq × Vec 6 Fq :=
  let w := Layer.weight S j • key.1
  (sh.1 + 8 • scale c w, sh.2.1 + 16 • A.app (scale c w)) + p
/-- Round 3: the share of the mask under the value `G`, and the locks for the seed `g` and the claimed values `v`. -/
def send3 (K : Fin 284 → F11) (g : F11) (G : Fin 640 → Fq) (c : Fin 256 → ℤ) (t : Vec 6 Fq) (v : Fin 284 → F11)
    (p : Third N) : Third N :=
  (sh.2.2.2.1 + G, Layer.lockOf lock S j sh key K g c t v) + p
end Messages

/-! ## The state and its steps -/
variable (O : Oracles) {P : Setting}

/-- The key share of the model. The crate holds `σᵢ` by slot: `σᵢₖ = ∑ₚ ζₚᵏ σ̂ᵢₚ` for the root `ζₚ` of slot `p`. -/
def HolderKey.share (y : HolderKey P) : Layer.KeyShare lock P.N :=
  (y.s1, fun i k => ∑ p : Fin 256, Fips204.Ntt.root p ^ (k : ℕ) • y.sigma i p)
/-- The pad under the digest `d`: the streams of the pairs with the other signers, added toward higher numbers and subtracted
toward lower ones. -/
def HolderKey.pad (y : HolderKey P) (S : List (Fin P.N)) (d : Bytes) : ℕ → Fq := fun c => ∑ i ∈ S.toFinset.erase y.me,
  (if y.me < i then 1 else -1) * O.values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] c
/-- The seed of the lock under the digest `d₃`. -/
def HolderKey.seed (y : HolderKey P) (d : Bytes) : F11 := elem fun b => O.values (label "draw") [y.holder y.me, d, le 4 y.me] b

/-- Where an attempt stands: handed off, round 1 answered on a message, or round 2 answered on a reply `Ē*`. -/
inductive Stage | held | first (msg : Bytes) | second (msg : Bytes) (e : Fin 308 → Fq)
/-- A signer: its key, its live nonces, its attempts, and the count of nonces that it gave out. -/
structure Signer (P : Setting) where
  (key : HolderKey P) (nonces : List Bytes) (held : List (Attempt P × Stage)) (issued : ℕ)
/-- The value `x` holds an attempt of the holder `me`, with what its rounds have fixed. -/
structure IsAttempt (me : Fin P.N) (x : sign.Attempt) (y : Attempt P × Stage) : Prop where
  share : IsShare x.share y.1
  mine : me ∈ y.1.S
  stage : match y.2 with
    | .held => x.stage = .Held
    | .first msg => x.stage = .First ∧ bytes x.mu.val = P.mu msg ∧ bytes x.chain.val = firstLink O y.1.id msg
    | .second msg e => x.stage = .Second ∧ bytes x.mu.val = P.mu msg ∧
        bytes x.chain.val = nextLink O (firstLink O y.1.id msg) (ofFn e) ∧
        Fixed (P.mu msg) y.1.d e x.e.val x.w1.val x.c_tilde.val x.c_hat.val
structure IsSigner (x : sign.Signer) (y : Signer P) : Prop where
  key : IsHolderKey x.key y.key
  nonces : Strings x.nonces.val y.nonces
  held : List.Forall₂ (IsAttempt O y.key.me) x.attempts.val y.held
  issued : x.issued.val = y.issued

/-- The place of the first attempt with this name. -/
def Signer.place (s : Signer P) (n : Name) : ℕ := s.held.findIdx (·.1.id = n)
/-- A nonce from the private seed, the holder's number, a fresh seed and the count. -/
def Signer.nonce (s : Signer P) (seed : Bytes) : Bytes × Signer P :=
  let x := ofFn (O.digest (label "signer-nonce") [s.key.holder s.key.me, le 4 s.key.me, seed, le 8 s.issued])
  (x, { s with nonces := s.nonces ++ [x], issued := s.issued + 1 })
/-- The call that gives out a nonce. At the count `2^64 - 1` it refuses, with no change. -/
def Signer.issue (s : Signer P) (seed : Bytes) : Except Abort Bytes × Signer P :=
  if s.issued + 1 < 2 ^ 64 then (.ok (s.nonce O seed).1, (s.nonce O seed).2) else (.error .Rule, s)
/-- A hand-off gives attempts, which the signer lists in the opposite order, and their number. -/
def Signer.take (s : Signer P) (b : Bytes) : Except Abort ℕ × Signer P :=
  match accept O s.key s.nonces b with
  | (.ok l, live) => (.ok l.length, { s with nonces := live, held := s.held ++ l.reverse.map (·, .held) })
  | (.error e, live) => (.error e, { s with nonces := live })
/-- **Round 1**, on the message `msg` that the caller approved. -/
def Signer.round1 (s : Signer P) (msg b : Bytes) : Except Abort Bytes × Signer P :=
  match read request1 b with
  | none => (.error .Malformed, s)
  | some (n, named) => if named ≠ msg then (.error .Message, s) else
    match s.held[s.place n]? with
    | some (a, .held) =>
      (.ok (wire (ofFn (send1 a.share fun c => s.key.pad O a.S (firstLink O n msg) c))),
        { s with held := s.held.set (s.place n) (a, .first msg) })
    | _ => (.error .Step, s)
/-- **Round 2.** -/
def Signer.round2 (s : Signer P) (b : Bytes) : Except Abort Bytes × Signer P :=
  match read request2 b with
  | none => (.error .Malformed, s)
  | some (n, e) =>
    match s.held[s.place n]? with
    | some (a, .first msg) =>
      let c := Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)
      let pad := s.key.pad O a.S (nextLink O (firstLink O n msg) (ofFn e))
      let out := send2 a.S.toFinset s.key.me a.share s.key.share P.a.2 c (fun i => pad i, fun i => pad (1280 + i))
      (.ok (wire (ofFn out.1 ++ ofFn out.2)), { s with held := s.held.set (s.place n) (a, .second msg e) })
    | _ => (.error .Step, s)
/-- **Round 3.** The attempt ends, and the signer sends only if the public test passes on the claims. -/
def Signer.round3 (s : Signer P) (b : Bytes) : Except Abort Bytes × Signer P :=
  match read request3 b with
  | none => (.error .Malformed, s)
  | some (n, psi, psi') =>
    match s.held[s.place n]? with
    | some (a, .second msg e) =>
      let w1 := Layer.highOfPacked a.d e
      let c := Wrapped.chal H (P.mu msg) w1
      let d := nextLink O (nextLink O (firstLink O n msg) (ofFn e)) (ofFn psi ++ ofFn psi')
      let g := s.key.seed O d
      (if Passes a.d P.t c (w1, psi, psi') then .ok (wire (Third.flat a.S (send3 a.S.toFinset s.key.me a.share s.key.share s.key.K g
          (unlocking O d s.key.me g) c P.t (pack (e, psi, psi')) (.of a.S (s.key.pad O a.S d)))))
        else .error .Failed,
        { s with held := s.held.eraseIdx (s.place n) })
    | _ => (.error .Step, s)

/-! ## Claims -/

/-- **The setting.** The call accepts exactly the values that are a setting and whose matrix ExpandA gives within its bound. -/
def MakesPublic : Prop := ∀ rho (t : Slice U32) kid shape, key.Public.new rho t kid shape ⦃ r => match r with
  | some p => ∃ P, IsPublic p P ∧ p.rho = rho ∧ p.t.val = t.val ∧ p.kid = kid ∧
      shape.val = [p.holders, p.threshold, p.helpers, p.corrupt, p.lanes, p.level]
  | none => ¬ ∃ P : Setting, bytes rho.val = ofFn P.a.1 ∧ Holds t.val (ofFn P.t) ∧
      nats shape.val = [P.N, P.T, P.m, P.h, P.k, P.level] ∧
      (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn P.a.1)).isSome ⦄
/-- **The formatted message** of FIPS 204 for pure signing. -/
def Formats : Prop := ∀ ctx m : Slice U8, Small m.val → sign.formatted ctx m ⦃ r =>
  r.map (fun v => bytes v.val) = if ctx.val.length ≤ 255 then some (0 :: le 1 ctx.val.length ++ bytes ctx.val ++ bytes m.val) else none ⦄
/-- The four clauses of `Passes`, on any values `e` in place of `c t₀`. -/
def Clauses (d : Vec 6 Fq) (e : Vec 6 ℤ) (view : Gyre.Online.View) : Prop :=
  let v (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261888
  (∀ k, offset (d k) + 16 * 196 ≤ ((view.2.2 k).val : ℤ) ∧ ((view.2.2 k).val : ℤ) < offset (d k) + q - 16 * 196) ∧
  (∀ k, -261683 ≤ v k ∧ v k ≤ 261682) ∧ #{k | 261888 < v k + 9 + e k ∨ v k - 8 + e k ≤ -261888} ≤ 55 ∧
  (∀ i, 8 * 196 ≤ (view.2.1 i).val ∧ (view.2.1 i).val < q - 8 * 196)
/-- **The public test** decides `Passes` on the values of an attempt. On any input it passes exactly if the lengths and ranges
are right and the four clauses hold. -/
def Tests : Prop := ∀ (dLow w1 psi psi' : Slice U32) (ct0 : Slice I32),
  (∀ (d : Vec 6 Fq) (v : Gyre.Online.View) (t : Vec 6 Fq) (o : Out), Holds dLow.val (ofFn d) → (∀ k, (d k).val < 1024) →
    nats w1.val = ofFn (fun k => (v.1 k).val) → Holds psi.val (ofFn v.2.1) → Holds psi'.val (ofFn v.2.2) →
    IntsAre ct0.val (scale (sampleInBall o) (low t)) →
    public_test.test dLow w1 psi psi' ct0 ⦃ b => b = decide (Passes d t (sampleInBall o) v) ⦄) ∧
  public_test.test dLow w1 psi psi' ct0 ⦃ b => b = true ↔ ∃ (d : Vec 6 Fq) (v : Gyre.Online.View) (e : Vec 6 ℤ),
    Holds dLow.val (ofFn d) ∧ (∀ k, (d k).val < 1024) ∧ nats w1.val = ofFn (fun k => (v.1 k).val) ∧ Holds psi.val (ofFn v.2.1) ∧
    Holds psi'.val (ofFn v.2.2) ∧ IntsAre ct0.val e ∧ (∀ k, |e k| < 261888) ∧ Clauses d e v ⦄
/-- **Reading keys.** `μ` is that of the formatted message, a copy is the key, and each getter gives its field. -/
def Getters : Prop :=
  (∀ (P : Setting) p (ctx m : Slice U8), IsPublic p P → p.mu ctx m ⦃ r => r.map (fun v => bytes v.val) =
    if ctx.val.length ≤ 255 then some (P.mu (0 :: le 1 ctx.val.length ++ bytes ctx.val ++ bytes m.val)) else none ⦄) ∧
  (∀ p : key.Public, key.Public.impl.rho p = ok p.rho ∧ key.Public.impl.t p = ok p.t.deref ∧ key.Public.impl.t1 p = ok p.t1 ∧
    key.Public.impl.pk p = ok p.pk ∧ key.Public.impl.stock p = ok p.stock ∧ key.Public.impl.kid p = ok p.kid ∧
    key.Public.impl.holders p = ok p.holders ∧ key.Public.impl.threshold p = ok p.threshold ∧ key.Public.impl.helpers p = ok p.helpers ∧
    key.Public.impl.corrupt p = ok p.corrupt ∧ key.Public.impl.lanes p = ok p.lanes ∧ key.Public.impl.level p = ok p.level ∧
    p.shape = ok (pinOf p).shape) ∧
  (∀ x : key.HolderKey, key.HolderKey.impl.me x = ok x.me ∧ key.HolderKey.impl.s1 x = ok x.s1.deref ∧
    key.HolderKey.impl.sigma x = ok x.sigma.deref ∧ key.HolderKey.impl.k x = ok x.k.deref ∧
    key.HolderKey.impl.holders x = ok x.holders.deref ∧ key.HolderKey.impl.helpers x = ok x.helpers.deref) ∧
  ∀ x : key.HelperKey, x.copy = ok x ∧ key.HelperKey.impl.me x = ok x.me ∧ key.HelperKey.impl.k x = ok x.k.deref ∧
    key.HelperKey.impl.holders x = ok x.holders.deref ∧ key.HelperKey.impl.peers x = ok x.peers.deref
/-- **Keys pin their public data.** The call `serves` decides `Pinned`. Under a public value that the key does not serve, or with another `kid`
than the sender's own, each call refuses and changes nothing. Two public values that one key serves hold one setting. Key generation makes keys under its
own public value (`Generates` in the tie of the batches), and a load under the value in its string. -/
def Pins : Prop := (∀ [Ext] (p : key.Public),
  (∀ k : key.HolderKey, k.serves p = ok (decide (Pinned k.kid k.pin p))) ∧
  (∀ k : key.HelperKey, k.serves p = ok (decide (Pinned k.kid k.pin p))) ∧
  (∀ (x : sign.Signer) msg b, ¬ Pinned x.key.kid x.key.pin p → x.take p b = ok (.Err .Rule, x) ∧ x.round1 p msg b = ok (.Err .Rule, x) ∧
    x.round2 p b = ok (.Err .Rule, x) ∧ x.round3 p b = ok (.Err .Rule, x)) ∧
  (∀ k nonces b, ¬ Pinned k.kid k.pin p → hand_off.accept p k nonces b = ok (.Err .Rule, nonces)) ∧
  (∀ k kid rid shape groups, ¬ Pinned k.kid k.pin p → hand_off.Sender.new p k kid rid shape groups ⦃ r => r = none ⦄) ∧
  ∀ (x : hand_off.Sender) b, p.kid ≠ x.kid ∨ ¬ Pinned x.key.kid x.key.pin p → x.hand_off p b = ok (.Err .Rule, x)) ∧
  ∀ kid x p p' P P', IsPublic p P → IsPublic p' P' → Pinned kid x p → Pinned kid x p' → P = P'
/-- **Dropping state.** A signer drops the first attempt with a name, or the first copy of a nonce, from its list, and says whether it
held one. `names` lists the names of its attempts, in order. That no dropped name or nonce comes back is `Gone` (`Statement.Once`). The claim speaks of lists alone and shows no erasure of memory. `close` drops
an attempt at any stage, so it is not the close on which the design's reuse of prepared attempts rests. -/
def Drops : Prop := ∀ (O : Oracles) (P : Setting) x (s : Signer P), IsSigner O x s →
  (∀ l (g t : U32) (n : Name), bytes l.val = ofFn n.1 → g.val = n.2.1 → t.val = n.2.2 → x.close l g t ⦃ b x' =>
    (b = true ↔ ∃ a ∈ s.held, a.1.id = n) ∧ IsSigner O x' { s with held := s.held.eraseIdx (s.place n) } ⦄) ∧
  (∀ v, x.forget_nonce v ⦃ b x' => (b = true ↔ bytes v.val ∈ s.nonces) ∧ IsSigner O x' { s with nonces := s.nonces.erase (bytes v.val) } ⦄) ∧
  x.names ⦃ l => List.Forall₂ (fun (a : Array U8 64#usize × U32 × U32) (n : Name) =>
    bytes a.1.val = ofFn n.1 ∧ a.2.1.val = n.2.1 ∧ a.2.2.val = n.2.2) l.val (s.held.map (·.1.id)) ⦄
/-- **The signer.** It starts with its key and a count alone, and each call takes the step above on any bytes. -/
def Signs : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p, Plays X O → IsPublic p P →
  (∀ key (y : HolderKey P), IsHolderKey key y → sign.Signer.new key ⦃ x => IsSigner O x ⟨y, [], [], 0⟩ ⦄ ∧
    ∀ n, sign.Signer.resume key n ⦃ x => IsSigner O x ⟨y, [], [], n.val⟩ ⦄) ∧
  ∀ x (s : Signer P), IsSigner O x s →
    x.me ⦃ i => i.val = s.key.me ⦄ ∧ (x.held ⦃ n => n.val = s.held.length ⦄ ∧ sign.Signer.impl.issued x ⦃ n => n.val = s.issued ⦄) ∧
    (∀ seed, Small s.nonces → x.nonce seed ⦃ r x' =>
      Gives (bytes ·.val = ·) r (s.issue O (bytes seed.val)).1 ∧ IsSigner O x' (s.issue O (bytes seed.val)).2 ⦄) ∧
    ∀ b : Slice U8, Small b.val →
      (Small s.held → x.take p b ⦃ r x' =>
        Gives (·.val = ·) r (s.take O (bytes b.val)).1 ∧ IsSigner O x' (s.take O (bytes b.val)).2 ⦄) ∧
      (∀ msg : Slice U8, x.round1 p msg b ⦃ r x' => Gives Sent r (s.round1 O (bytes msg.val) (bytes b.val)).1 ∧
        IsSigner O x' (s.round1 O (bytes msg.val) (bytes b.val)).2 ⦄) ∧
      x.round2 p b ⦃ r x' => Gives Sent r (s.round2 O (bytes b.val)).1 ∧ IsSigner O x' (s.round2 O (bytes b.val)).2 ⦄ ∧
      x.round3 p b ⦃ r x' => Gives Sent r (s.round3 O (bytes b.val)).1 ∧ IsSigner O x' (s.round3 O (bytes b.val)).2 ⦄
end Refine.GyreHelped
